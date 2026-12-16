"""Synthesize at a target p/q. No elapsed time or accumulated online cost."""
from functools import cache
from fractions import Fraction
import json
from time import perf_counter

def moves(a,b,c):
    n=min(a+b,c)
    for y in range(max(0,n-a),min(n,b)+1):
        yield y,a-n+2*y,b-y

def prove(a,b,p,q):
    m=a+b
    @cache
    def step(F,c):
        d={}
        for i,j,h in F:
            for _,r,s in moves(i,j,c):
                v=h+i+j
                if (r,s) not in d or d[r,s]>v:
                    d[r,s]=v
        z=min(d.values())
        return z,tuple(sorted((r,s,v-z) for (r,s),v in d.items()))

    # The maximizer and minimizer both retain a pure witness.
    decisions={}
    @cache
    def value(i,j,F):
        if not i+j:
            return -p*min(h+r+3*s for r,s,h in F)
        rows=[]
        for c in range(1,m+1):
            z,G=step(F,c)
            v,y=min((value(r,s,G),y) for y,r,s in moves(i,j,c))
            rows.append((q*(i+j)-p*z+v,y))
        best=max(v for v,y in rows)
        decisions[i,j,F]=([y for v,y in rows],[c for c,(v,y) in enumerate(rows,1) if v==best])
        return best

    root=(a,b,((a,b,0),))
    gap=value(*root)
    assert gap==0,gap
    upper=[]
    @cache
    def policy(i,j,F):
        if not i+j:
            return -1
        idx=len(upper)
        row=[]
        upper.append(row)
        for c,y in enumerate(decisions[i,j,F][0],1):
            n=min(c,i+j)
            row.append([y,policy(i-n+2*y,j-y,step(F,c)[1])])
        return idx

    def force(i,j,F):
        if not i+j:
            return None
        c=decisions[i,j,F][1][0]
        return [c,[force(r,s,step(F,c)[1]) for y,r,s in moves(i,j,c)]]

    policy(*root)
    c=decisions[root][1][0]
    z,G=step(root[2],c)
    print('opening',c,'(long starts, gap)',[(y,q*m-p*z+value(r,s,G))
                                              for y,r,s in moves(a,b,c)])
    print(a,b,Fraction(p,q),len(decisions),len(upper),decisions[root][1],flush=True)
    return dict(jobs=[a,b],ratio=[p,q],policy=upper,lower=force(*root))

if __name__=='__main__':
    start=perf_counter()
    cases=[(1,2,8,7),(2,2,9,8),(3,3,23,20),(4,4,19,16),
           (5,5,17,14),(6,6,31,25),(7,7,88,71)]
    with open('proofs.json','w') as f:
        json.dump([prove(*args) for args in cases],f,separators=(',',':'))
    print('seconds',perf_counter()-start)
