import sys, ast, math
exec(open('pick.py').read().split("rows=[]")[0])
rows=[]
for fn in sys.argv[2:]:
    for line in open(fn):
        if line.startswith('k '): continue
        rest=line.split(' ',3)[3]
        A,B=ast.literal_eval('['+rest.rsplit(' ',1)[0].replace(') (','),(')+']')
        rows.append((A,B,frozenset(p for x in A+B for p in pf(x))))
rows=list({(r[0],r[1]):r for r in rows}.values())
base=list(ast.literal_eval(sys.argv[1])); used=set(p for x in base for p in pf(x))|{3,5,11,19}
cand=[r for r in rows if not (r[2]&used)]
cand.sort(key=lambda r:max(r[0]+r[1]))
cand=cand[:60]
res=[]
for i in range(len(cand)):
    for j in range(i+1,len(cand)):
        if cand[i][2]&cand[j][2]: continue
        res.append((d0digits(base+list(cand[i][0])+list(cand[j][0])),cand[i][:2],cand[j][:2]))
res.sort()
print(len(res))
for r in res[:10]: print(r)
