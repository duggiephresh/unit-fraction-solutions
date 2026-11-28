import sys, ast, math
from fractions import Fraction as F
def pf(n):
    r=[];p=2
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: r.append(n)
    return r
def isprime(p): return p>1 and all(p%d for d in range(2,int(p**.5)+1))
def d0digits(seed):
    M=math.prod(seed); A=sum(M//x for x in seed)
    for p in range(2,10000):
        if not isprime(p) or M%p==0: continue
        if M*p>A*p+M: A=A*p+M; M*=p
        else: break
    return len(str(M-A))
rows=[]
for fn in sys.argv[2:]:
    for line in open(fn):
        if line.startswith('k '): continue
        rest=line.split(' ',3)[3]
        A,B=ast.literal_eval('['+rest.rsplit(' ',1)[0].replace(') (','),(')+']')
        rows.append((A,B,set(p for x in A+B for p in pf(x))))
first=[tuple(ast.literal_eval(t)) for t in sys.argv[1].split(';')]  # list of blocks already chosen, each "A|B" style
used=set(); seed=[]
for A in first:
    seed+=list(A); used|=set(p for x in A for p in pf(x))
print("first seed",seed,"used",sorted(used))
res=[]
for A,B,ps in rows:
    if ps&used: continue
    res.append((d0digits(seed+list(A)),A,B))
res.sort()
for r in res[:15]: print(r)
