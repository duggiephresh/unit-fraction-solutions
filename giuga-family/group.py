import sys, ast, math
from fractions import Fraction as F
from collections import defaultdict
def pf(n):
    r=[];p=2
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: r.append(n)
    return r
cls=defaultdict(set)
for fn in sys.argv[1:]:
    for line in open(fn):
        if line.startswith('k '): continue
        rest=line.split(' ',3)[3]
        A,B=ast.literal_eval('['+rest.rsplit(' ',1)[0].replace(') (','),(')+']')
        key=(math.prod(A),sum(F(1,x) for x in A))
        cls[key].add(A); cls[key].add(B)
big=[(k,v) for k,v in cls.items() if len(v)>=3]
print("classes",len(cls),"with>=3:",len(big))
for k,v in sorted(big,key=lambda kv:kv[0][0])[:20]: print(k[0],float(k[1]),sorted(v))
# disjoint pairs of classes (prime supports)
items=sorted(cls.items(),key=lambda kv:max(max(t) for t in kv[1]))
sup=[(frozenset(p for t in v for x in t for p in pf(x)),k,v) for k,v in items]
best=None
for i in range(len(sup)):
    for j in range(i+1,len(sup)):
        if sup[i][0]&sup[j][0]: continue
        m=max(max(max(t) for t in sup[i][2]),max(max(t) for t in sup[j][2]))
        s=float(sup[i][1][1]+sup[j][1][1])
        if best is None or m<best[0]: best=(m,s,sorted(sup[i][2]),sorted(sup[j][2]),sorted(sup[i][0]|sup[j][0]))
print("best disjoint pair",best)
# triples
cnt=0
for i in range(len(sup)):
    for j in range(i+1,len(sup)):
        if sup[i][0]&sup[j][0]: continue
        for l in range(j+1,len(sup)):
            if (sup[i][0]|sup[j][0])&sup[l][0]: continue
            cnt+=1
            if cnt<=5: print("triple",[sorted(sup[t][2]) for t in (i,j,l)], float(sup[i][1][1]+sup[j][1][1]+sup[l][1][1]))
print("triples",cnt)
