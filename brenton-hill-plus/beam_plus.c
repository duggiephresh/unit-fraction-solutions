// beam_p9.c -- residue-only beam descent for BBBG Problem 9:
// find a pairwise-coprime Giuga sequence S of value 1 (sum 1/x - 1/prod x = 1) containing n >= 2.
//   cc -O3 -Wall -Wextra -I/opt/homebrew/include -L/opt/homebrew/lib -o beam_p9 beam_p9.c -lgmp -lpthread -lm
//   ./beam_p9 N W THREADS MAXLEVELS out_file
//
// State: P0 = {n} union {primes p <= p_max not dividing n while M(P0) > A(P0)}, Dev = M(P) - A(P), E = M(P).
// Since n divides E_0 and E_j = M(P_j), requiring gcd(D', E_j) = 1 automatically forces every step
// element s = (E_j + D')/D_j to be coprime to P_j (in particular coprime to n) and > 1.
// Finish: any state with D_j = 1 or (E_j == 1 mod D_j and E_j > 2 * D_j) closes immediately with
// s_final = (E_j - 1) / D_j >= 2, giving sum_{x in S} 1/x - 1/prod S = 1.
#include <stdio.h>
#include <gmp.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NL 48            // limbs stored per deviation (3072 bits)
#define MAXLEV 4000
#define MAXSP 512

typedef struct { mpz_t r; } State;
typedef struct { double val; uint32_t i; uint32_t k; } Item;
typedef struct { uint32_t i, k; int ok; mpz_t D, r; } Cand;

static size_t W;
static int NT;
static mpz_t E0;
static unsigned long sp[MAXSP];
static int nsp = 0;      // distinct primes in seed (q | n and seed primes)
static unsigned long P0[MAXSP];
static int nP0 = 0;
static mp_limb_t *LD[MAXLEV];
static uint32_t *LP[MAXLEV];
static State *cur;
static size_t ncur;
static int lev;
static uint16_t *dm, *rm;
static double *lx, *uu;
static Cand *cand;
static size_t ncand, cand_done;
static long rejA, rejB, rejO, ndup;

static void die(const char *m) { fprintf(stderr, "FATAL: %s\n", m); exit(1); }

static void store_limbs(mp_limb_t *dst, const mpz_t x) {
  size_t n = mpz_size(x);
  if (n > NL) die("deviation too large for NL limbs");
  for (size_t i = 0; i < NL; i++) dst[i] = i < n ? mpz_getlimbn(x, i) : 0;
}

static void view(mpz_t v, const mp_limb_t *p) {
  mp_size_t n = NL;
  while (n > 0 && p[n - 1] == 0) n--;
  mpz_roinit_n(v, p, n);
}

static Item *heap;
static size_t hn;
static void hpush(Item it) {
  size_t c = hn++;
  while (c) {
    size_t p = (c - 1) / 2;
    if (heap[p].val <= it.val) break;
    heap[c] = heap[p];
    c = p;
  }
  heap[c] = it;
}
static Item hpop(void) {
  Item top = heap[0], last = heap[--hn];
  size_t c = 0;
  for (;;) {
    size_t l = 2 * c + 1;
    if (l >= hn) break;
    if (l + 1 < hn && heap[l + 1].val < heap[l].val) l++;
    if (heap[l].val >= last.val) break;
    heap[c] = heap[l];
    c = l;
  }
  heap[c] = last;
  return top;
}

static uint32_t next_k(uint32_t i, uint32_t k) {
  const uint16_t *d = dm + (size_t)i * nsp;
  const uint16_t *r = rm + (size_t)i * nsp;
  for (;; k++) {
    int ok = 1;
    for (int j = 0; j < nsp; j++) {
      unsigned long l = sp[j];
      if ((r[j] + (unsigned long)(k % l) * d[j]) % l == 0) { ok = 0; break; }
    }
    if (ok) return k;
  }
}

typedef unsigned __int128 u128;
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t)((u128)a * b % m); }
static uint64_t gcd64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
static int inv64(uint64_t a, uint64_t m, uint64_t *out) {
  __int128 t = 0, nt = 1, r = m, nr = a % m;
  while (nr) {
    __int128 q = r / nr, x = t - q * nt;
    t = nt; nt = x; x = r - q * nr; r = nr; nr = x;
  }
  if (r != 1) return 0;
  if (t < 0) t += m;
  *out = (uint64_t)t;
  return 1;
}

static int robust_small(mpz_t *hist, int n, uint64_t w, uint64_t *out) {
  uint64_t *g = malloc(sizeof(uint64_t) * (size_t)(n + 1));
  u128 R = w;
  mpz_t x;
  mpz_init(x);
  for (int j = 0; j < n; j++) {
    uint64_t gj = 1, c = gcd64(mpz_fdiv_ui(hist[j], w), w);
    if (c > 1) {
      mpz_set(x, hist[j]);
      while (c > 1) {
        mpz_divexact_ui(x, x, c);
        gj *= c;
        R *= c;
        if (R >> 62) { free(g); mpz_clear(x); return 0; }
        c = gcd64(mpz_fdiv_ui(x, w), w);
      }
    }
    g[j] = gj;
  }
  uint64_t Rc = (uint64_t)R, N = mpz_fdiv_ui(E0, Rc), dl = 1 % Rc;
  for (int j = 0; j < n; j++) {
    uint64_t dj1 = mpz_fdiv_ui(hist[j + 1], Rc);
    uint64_t t = (uint64_t)(((u128)dj1 * dl + N) % Rc);
    uint64_t dj;
    if (g[j] > 1) {
      if (t % g[j]) die("robust pass: inexact division");
      t /= g[j];
      Rc /= g[j];
      N %= Rc;
      dl %= Rc;
      t %= Rc;
      mpz_divexact_ui(x, hist[j], g[j]);
      dj = mpz_fdiv_ui(x, Rc);
    } else {
      dj = mpz_fdiv_ui(hist[j], Rc);
    }
    N = mulmod(N, t, Rc);
    dl = mulmod(mulmod(dl, dl, Rc), dj, Rc);
  }
  free(g);
  mpz_clear(x);
  uint64_t iv;
  if (!inv64(dl % w, w, &iv)) die("robust pass: denominator not invertible");
  *out = mulmod(N % w, iv, w);
  return 1;
}

static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void *worker(void *arg) {
  (void)arg;
  int n = lev - 1;
  mpz_t *hist = malloc(sizeof(mpz_t) * (size_t)(n + 2));
  mpz_t Dn, D2, N, dl, t, t2, c, e1, u, wz, tmp;
  mpz_inits(Dn, D2, N, dl, t, t2, c, e1, u, wz, tmp, NULL);
  long la = 0, lb = 0, lo = 0;
  for (;;) {
    pthread_mutex_lock(&mu);
    size_t a = cand_done;
    if (a >= ncand) { pthread_mutex_unlock(&mu); break; }
    size_t b = a + 1;
    while (b < ncand && cand[b].i == cand[a].i) b++;
    while (b < ncand && b - a < 64) {
      size_t e = b + 1;
      while (e < ncand && cand[e].i == cand[b].i) e++;
      b = e;
    }
    cand_done = b;
    pthread_mutex_unlock(&mu);
    uint32_t pi = UINT32_MAX;
    mpz_srcptr D = NULL;
    State *st = NULL;
    for (size_t ci = a; ci < b; ci++) {
      Cand *cd = &cand[ci];
      if (cd->i != pi) {
        pi = cd->i;
        st = &cur[pi];
        uint32_t idx = pi;
        for (int j = n; j >= 0; j--) {
          view(hist[j], LD[j] + (size_t)idx * NL);
          idx = LP[j][idx];
        }
        D = hist[n];
      }
      cd->ok = 0;
      mpz_mul_ui(Dn, D, cd->k);
      mpz_add(Dn, Dn, st->r);
      if (mpz_cmp_ui(Dn, 0) <= 0 || mpz_size(Dn) > NL) { lo++; continue; }
      if (mpz_cmp_ui(Dn, 1) > 0) {
        mpz_set(D2, Dn);
        mpz_mod(N, E0, D2);
        mpz_set_ui(dl, 1);
        for (int j = 0; j < n; j++) {
          mpz_mul(t, hist[j + 1], dl);
          mpz_add(t, t, N);
          mpz_mul(t, t, N);
          mpz_mod(N, t, D2);
          mpz_mul(t2, dl, dl);
          mpz_mul(t2, t2, hist[j]);
          mpz_mod(dl, t2, D2);
        }
        mpz_mul(t, dl, dl);
        mpz_mul(t, t, D);
        mpz_mod(t, t, D2);
        mpz_gcd(c, t, D2);
        if (mpz_cmp_ui(c, 1) == 0) {
          mpz_gcd(c, N, D2);
          if (mpz_cmp_ui(c, 1) != 0) { la++; continue; }
          mpz_invert(t, t, D2);
          mpz_mul(e1, N, N);
          mpz_mul(e1, e1, t);
          mpz_mod(e1, e1, D2);
        } else {
          mpz_set(u, D2);
          mpz_set_ui(wz, 1);
          while (mpz_cmp_ui(c, 1) > 0) {
            mpz_divexact(u, u, c);
            mpz_mul(wz, wz, c);
            mpz_gcd(c, u, wz);
          }
          if (mpz_sizeinbase(wz, 2) > 40) { lb++; continue; }
          uint64_t w = mpz_get_ui(wz), Ew, iv;
          if (!robust_small(hist, n, w, &Ew)) { lb++; continue; }
          if (gcd64(Ew, w) != 1) { la++; continue; }
          if (!inv64(mpz_fdiv_ui(D, w), w, &iv)) die("D not invertible mod shared part");
          uint64_t e1w = mulmod(mulmod(Ew, Ew, w), iv, w);
          if (mpz_cmp_ui(u, 1) > 0) {
            mpz_mod(tmp, N, u);
            mpz_gcd(c, tmp, u);
            if (mpz_cmp_ui(c, 1) != 0) { la++; continue; }
            mpz_mod(t, t, u);
            if (!mpz_invert(t, t, u)) die("inverse mod u");
            mpz_mul(e1, tmp, tmp);
            mpz_mul(e1, e1, t);
            mpz_mod(e1, e1, u);
            mpz_set_ui(tmp, w);
            if (!mpz_invert(t2, u, tmp)) die("crt uw");
            mpz_ui_sub(t, e1w, e1);
            mpz_mul(t, t, t2);
            mpz_mod_ui(t, t, w);
            mpz_mul(t, t, u);
            mpz_add(e1, e1, t);
          } else {
            mpz_set_ui(e1, e1w);
          }
        }
        mpz_neg(cd->r, e1);
        mpz_mod(cd->r, cd->r, Dn);
      } else {
        mpz_set_ui(cd->r, 0);
      }
      mpz_set(cd->D, Dn);
      cd->ok = 1;
    }
  }
  pthread_mutex_lock(&mu);
  rejA += la;
  rejB += lb;
  rejO += lo;
  pthread_mutex_unlock(&mu);
  mpz_clears(Dn, D2, N, dl, t, t2, c, e1, u, wz, tmp, NULL);
  free(hist);
  return NULL;
}

static void *residues(void *arg) {
  size_t tid = (size_t)arg;
  mpz_t D;
  for (size_t i = tid; i < ncur; i += (size_t)NT) {
    view(D, LD[lev - 1] + i * NL);
    for (int j = 0; j < nsp; j++) {
      dm[i * (size_t)nsp + (size_t)j] = (uint16_t)mpz_fdiv_ui(D, sp[j]);
      rm[i * (size_t)nsp + (size_t)j] = (uint16_t)mpz_fdiv_ui(cur[i].r, sp[j]);
    }
    long e1, e2;
    double a = mpz_get_d_2exp(&e1, D), b = mpz_get_d_2exp(&e2, cur[i].r);
    lx[i] = log(a) + (double)e1 * M_LN2;
    uu[i] = (b / a) * pow(2.0, (double)(e2 - e1));
  }
  return NULL;
}

static int cmp_cand_parent(const void *a, const void *b) {
  const Cand *x = a, *y = b;
  return x->i < y->i ? -1 : x->i > y->i ? 1 : (x->k < y->k ? -1 : x->k > y->k);
}
static Cand **ord;
static int cmp_ord(const void *a, const void *b) {
  return mpz_cmp((*(Cand *const *)a)->D, (*(Cand *const *)b)->D);
}

static int check_s_final_gt_one(uint32_t idx, int last, const mpz_t Dv) {
  // Exact capped lower bound on E_last up to 4*Dv to guarantee (E_last - 1)/Dv >= 2.
  uint32_t *path = malloc(sizeof(uint32_t) * (size_t)(last + 1));
  for (int j = last; j >= 0; j--) { path[j] = idx; idx = LP[j][idx]; }
  mpz_t lb, cap, dj, dj1, t;
  mpz_inits(lb, cap, dj, dj1, t, NULL);
  mpz_set(lb, E0);
  mpz_mul_ui(cap, Dv, 4);
  mpz_add_ui(cap, cap, 16);
  for (int j = 0; j < last; j++) {
    if (mpz_cmp(lb, cap) >= 0) break;
    view(dj, LD[j] + (size_t)path[j] * NL);
    view(dj1, LD[j + 1] + (size_t)path[j + 1] * NL);
    mpz_add(t, lb, dj1);
    mpz_fdiv_q(t, t, dj);
    mpz_mul(lb, lb, t);
  }
  mpz_mul_ui(t, Dv, 2);
  int ok = (mpz_cmp(lb, t) > 0);
  mpz_clears(lb, cap, dj, dj1, t, NULL);
  free(path);
  return ok;
}

static void write_chain(const char *fn, uint32_t idx, int last) {
  FILE *f = fopen(fn, "w");
  if (!f) die("cannot open output file");
  fprintf(f, "Q 1\nP0");
  for (int j = 0; j < nP0; j++) fprintf(f, " %lu", P0[j]);
  fprintf(f, "\n");
  uint32_t *path = malloc(sizeof(uint32_t) * (size_t)(last + 1));
  for (int j = last; j >= 0; j--) { path[j] = idx; idx = LP[j][idx]; }
  mpz_t v;
  for (int j = 0; j <= last; j++) {
    view(v, LD[j] + (size_t)path[j] * NL);
    gmp_fprintf(f, "%Zd\n", v);
  }
  fprintf(f, "-1\n");
  free(path);
  fclose(f);
}

static int try_finish(int cur_lev, size_t m, const char *out_fn) {
  mpz_t Dv;
  mpz_init(Dv);
  for (size_t j = 0; j < m; j++) {
    view(Dv, LD[cur_lev] + j * NL);
    if (mpz_cmp_ui(Dv, 1) == 0) {
      write_chain(out_fn, (uint32_t)j, cur_lev);
      printf("PLUS FINISH (D=1) at level %d; written to %s\n", cur_lev, out_fn);
      mpz_clear(Dv);
      return 1;
    }
  }
  mpz_clear(Dv);
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 6) die("usage: beam_seed s1,s2,... W THREADS MAXLEVELS out_file");
  // S1 modification: argv[1] is a comma-separated seed list of pairwise-coprime integers > 1.
  unsigned long seedv[64]; int nseed = 0;
  { char *buf = strdup(argv[1]); for (char *tok = strtok(buf, ","); tok; tok = strtok(0, ",")) seedv[nseed++] = strtoul(tok, 0, 10); }
  unsigned long target_n = seedv[0];
  W = strtoul(argv[2], 0, 10);
  NT = atoi(argv[3]);
  int maxlev = atoi(argv[4]);
  if (maxlev >= MAXLEV) maxlev = MAXLEV - 1;
  const char *out_fn = argv[5];
  mpz_t M, A, D0, M2, A2, t;
  mpz_inits(M, A, D0, M2, A2, t, E0, NULL);
  mpz_set_ui(M, 1); mpz_set_ui(A, 0);
  for (int i = 0; i < nseed; i++) {
    unsigned long x = seedv[i];
    if (x < 2) die("seed element < 2");
    mpz_mul_ui(A, A, x); mpz_add(A, A, M); mpz_mul_ui(M, M, x);
    P0[nP0++] = x;
    unsigned long tmpn = x;
    for (unsigned long q = 2; q * q <= tmpn; q++) if (tmpn % q == 0) { sp[nsp++] = q; while (tmpn % q == 0) tmpn /= q; }
    if (tmpn > 1) sp[nsp++] = tmpn;
  }
  { mpz_t g; mpz_init(g); for (int i = 0; i < nseed; i++) for (int j = i + 1; j < nseed; j++) { mpz_set_ui(g, seedv[i]); mpz_gcd_ui(g, g, seedv[j]); if (mpz_cmp_ui(g, 1)) die("seed not pairwise coprime"); } mpz_clear(g); }
  for (int p = 2; p < 10000; p++) {
    int pr = 1;
    for (int d = 2; d * d <= p; d++) if (p % d == 0) { pr = 0; break; }
    if (!pr) continue;
    if (mpz_divisible_ui_p(M, (unsigned long)p)) continue;
    mpz_mul_ui(M2, M, (unsigned long)p);
    mpz_mul_ui(A2, A, (unsigned long)p);
    mpz_add(A2, A2, M);
    if (mpz_cmp(M2, A2) > 0) {
      mpz_set(M, M2);
      mpz_set(A, A2);
      if (nP0 >= MAXSP || nsp >= MAXSP) die("MAXSP exceeded");
      P0[nP0++] = (unsigned long)p;
      sp[nsp++] = (unsigned long)p;
    } else {
      break;
    }
  }
  mpz_sub(D0, M, A);
  mpz_set(E0, M);
  gmp_printf("seed n=%lu: |P0|=%d (up to %lu), D0 has %zu digits, E0 has %zu digits\n",
             target_n, nP0, P0[nP0 - 1], mpz_sizeinbase(D0, 10), mpz_sizeinbase(E0, 10));

  size_t CM = W + W / 2 + 1024;
  cur = calloc(W, sizeof(State));
  for (size_t i = 0; i < W; i++) mpz_init(cur[i].r);
  cand = calloc(CM, sizeof(Cand));
  for (size_t i = 0; i < CM; i++) mpz_inits(cand[i].D, cand[i].r, NULL);
  ord = malloc(sizeof(Cand *) * CM);
  heap = malloc(sizeof(Item) * (W + 16));
  dm = malloc(sizeof(uint16_t) * W * (size_t)nsp);
  rm = malloc(sizeof(uint16_t) * W * (size_t)nsp);
  lx = malloc(sizeof(double) * W);
  uu = malloc(sizeof(double) * W);

  LD[0] = calloc(NL, sizeof(mp_limb_t));
  LP[0] = calloc(1, sizeof(uint32_t));
  store_limbs(LD[0], D0);
  mpz_neg(cur[0].r, E0);
  mpz_mod(cur[0].r, cur[0].r, D0);
  ncur = 1;

  if (try_finish(0, 1, out_fn)) return 0;

  pthread_t *th = malloc(sizeof(pthread_t) * (size_t)NT);
  time_t t0 = time(NULL);
  for (lev = 1; lev <= maxlev; lev++) {
    time_t tl = time(NULL);
    for (size_t k = 0; k < (size_t)NT; k++) pthread_create(&th[k], 0, residues, (void *)k);
    for (int k = 0; k < NT; k++) pthread_join(th[k], 0);
    hn = 0;
    for (size_t i = 0; i < ncur; i++) {
      uint32_t k = next_k((uint32_t)i, 0);
      Item it = {lx[i] + log((double)k + uu[i]), (uint32_t)i, k};
      hpush(it);
    }
    size_t nacc = 0, used = 0;
    rejA = rejB = rejO = 0;
    while (nacc < W) {
      size_t want = (W - nacc) + (W - nacc) / 8 + 64;
      if (used + want > CM) want = CM - used;
      if (want == 0) break;
      size_t base = used;
      for (size_t j = 0; j < want; j++) {
        Item it = hpop();
        cand[used].i = it.i;
        cand[used].k = it.k;
        cand[used].ok = 0;
        used++;
        it.k = next_k(it.i, it.k + 1);
        it.val = lx[it.i] + log((double)it.k + uu[it.i]);
        hpush(it);
      }
      Cand *save = cand;
      size_t savn = ncand;
      cand = save + base;
      ncand = used - base;
      cand_done = 0;
      qsort(cand, ncand, sizeof(Cand), cmp_cand_parent);
      for (int k = 0; k < NT; k++) pthread_create(&th[k], 0, worker, 0);
      for (int k = 0; k < NT; k++) pthread_join(th[k], 0);
      for (size_t j = 0; j < ncand; j++) if (cand[j].ok) nacc++;
      cand = save;
      ncand = savn;
    }
    size_t m = 0;
    for (size_t j = 0; j < used; j++) if (cand[j].ok) ord[m++] = &cand[j];
    qsort(ord, m, sizeof(Cand *), cmp_ord);
    {
      size_t w = 0;
      for (size_t j = 0; j < m; j++) {
        if (w && mpz_cmp(ord[j]->D, ord[w - 1]->D) == 0 && mpz_cmp(ord[j]->r, ord[w - 1]->r) == 0) continue;
        ord[w++] = ord[j];
      }
      ndup = (long)(m - w);
      m = w;
    }
    if (m == 0) die("beam collapsed to 0 states");
    if (m > W) m = W;
    LD[lev] = malloc(sizeof(mp_limb_t) * NL * m);
    LP[lev] = malloc(sizeof(uint32_t) * m);
    if (!LD[lev] || !LP[lev]) die("out of memory");
    for (size_t j = 0; j < m; j++) {
      Cand *cd = ord[j];
      store_limbs(LD[lev] + j * NL, cd->D);
      LP[lev][j] = cd->i;
    }
    static State *nxt = NULL;
    if (!nxt) {
      nxt = calloc(W, sizeof(State));
      for (size_t i = 0; i < W; i++) mpz_init(nxt[i].r);
    }
    for (size_t j = 0; j < m; j++) {
      Cand *cd = ord[j];
      mpz_swap(nxt[j].r, cd->r);
    }
    State *sw = cur;
    cur = nxt;
    nxt = sw;
    ncur = m;
    double b = (double)mpz_sizeinbase(ord[0]->D, 2) * 0.30103;
    double md = (double)mpz_sizeinbase(ord[m / 2]->D, 2) * 0.30103;
    double wr = (double)mpz_sizeinbase(ord[m - 1]->D, 2) * 0.30103;
    printf("level %d: best ~10^%.1f, median ~10^%.1f, worst ~10^%.1f, states %zu, dup %ld, rej (%ld/%ld/%ld), %lds (tot %lds)\n",
           lev, b, md, wr, m, ndup, rejA, rejB, rejO, (long)(time(NULL) - tl), (long)(time(NULL) - t0));
    fflush(stdout);
    if (try_finish(lev, m, out_fn)) return 0;
  }
  printf("stopped at level limit\n");
  return 2;
}
