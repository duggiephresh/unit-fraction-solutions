import sys
exec(open('pick3.py').read().split("res=[]")[0])
res=[]
for i in range(len(cand)):
    for j in range(i+1,len(cand)):
        if cand[i][2]&cand[j][2]: continue
        for l in range(j+1,len(cand)):
            if (cand[i][2]|cand[j][2])&cand[l][2]: continue
            res.append((d0digits(base+list(cand[i][0])+list(cand[j][0])+list(cand[l][0])),cand[i][:2],cand[j][:2],cand[l][:2]))
res.sort(); print(len(res))
for r in res[:5]: print(r)
