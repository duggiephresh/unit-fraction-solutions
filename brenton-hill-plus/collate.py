import sys, glob, json, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import vplus
free = {int(k): v for k, v in json.load(open(here + '/free.json')).items()}
for n, (path, info) in free.items():   # re-verify every chain taken from an earlier Giuga chain
    r = vplus.verify(os.path.join(here, path))
    assert r and r['n'] == n and r['terms'] == info['terms'], path
new = {}
for f in glob.glob(here + '/chains/plus_*.txt'):
    r = vplus.verify(f)       # raises on any failure
    assert r and r['n'] == int(os.path.basename(f)[5:-4]), f
    new[r['n']] = r
rows = []
cov = {}
for n in range(2, 201):
    if n in free:
        cov[n] = 'free'
    if n in new:
        cov[n] = cov.get(n, '') + ('+new' if n in free else 'new')
miss = [n for n in range(2, 201) if n not in cov]
contig = 1
while contig + 1 in cov or contig + 1 == 1:
    contig += 1
ok_new = len(new)
print("free", len(free), "new verified", ok_new, "total covered", len(cov))
print("missing:", miss)
print("contiguous from 2 up to", contig)
tl = {n: (free[n][1]['terms'] if n in free else new[n]['terms']) for n in cov}
print("terms min/max", min(tl.values()), max(tl.values()))
json.dump({'free': sorted(free), 'new': sorted(new), 'missing': miss, 'terms': tl},
          open(here + '/summary.json', 'w'))
