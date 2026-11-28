import sys, ast, itertools, math
def primefactors(n):
    r=[];p=2
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: r.append(n)
    return r
rows=[]
for fn in sys.argv[1:]:
    for line in open(fn):
        if line.startswith('k '): continue
        parts=line.split(' ',3)
        rest=parts[3]
        a,b=rest.rsplit(') ',1)[0]+')', None
        t=ast.literal_eval('['+rest.rsplit(' ',1)[0].replace(') (','),(')+']')
        A,B=t
        ps=frozenset(p for x in A+B for p in primefactors(x))
        rows.append((max(A+B),A,B,ps))
rows=sorted(set(rows),key=lambda r:r[0])
print(len(rows))
# greedy + small exhaustive on first 60 rows: max r, then minimal max atom
best={}
R=rows[:80]
def rec(i,chosen,used):
    r=len(chosen)
    key=max(c[0] for c in chosen) if chosen else 0
    if r not in best or key<best[r][0]: best[r]=(key,list(chosen))
    if r>=6: return
    for j in range(i,len(R)):
        if R[j][3]&used: continue
        if any(R[j][0]>=best.get(r+1,(1e18,))[0] for _ in [0]): continue
        chosen.append(R[j]); rec(j+1,chosen,used|R[j][3]); chosen.pop()
rec(0,[],frozenset())
for r,(k,ch) in sorted(best.items()):
    print(r,k,[(c[1],c[2],sorted(c[3])) for c in ch])
