"""Verify the two strategies without the synthesizer or an offline frontier."""
import json
from functools import cache
from itertools import combinations

@cache
def actions(jobs,c):
    # Enumerate subsets of individual jobs, quotient only after execution.
    if c>=len(jobs):
        return [(1,)*jobs.count(2)]
    outcomes=set()
    for run in combinations(range(len(jobs)),c):
        r=list(jobs)
        for i in run:
            r[i]-=1
        outcomes.add(tuple(sorted(x for x in r if x)))
    return sorted(outcomes,key=lambda s:-s.count(2))

def check(d):
    a,b=d['jobs']
    m=a+b
    p,q=d['ratio']
    start=(1,)*a+(2,)*b
    U=d['policy']

    @cache
    def upper(node,on,off):
        if not on:
            assert node==-1
            return -p*sum(x*(x+1)//2 for x in off)
        assert 0<=node<len(U) and len(U[node])==m
        worst=[]
        for c,(y,nxt) in enumerate(U[node],1):
            after,=[s for s in actions(on,c) if on.count(2)-s.count(2)==y]
            worst.extend(upper(nxt,after,t) for t in actions(off,c))
        return q*len(on)-p*len(off)+max(worst)

    @cache
    def offline(jobs,caps,t):
        if not jobs:
            return 0
        c=caps[0] if caps else m
        return min(t*(len(jobs)-len(s))+offline(s,caps[1:],t+1)
                   for s in actions(jobs,c))

    def lower(tree,on,caps,cost):
        if not on:
            assert tree is None
            opt=offline(start,caps,1)
            return q*cost-p*opt,caps,cost,opt
        c,children=tree
        assert 1<=c<=m
        return min(lower(sub,s,caps+(c,),cost+(len(caps)+1)*(len(on)-len(s)))
                   for sub,s in zip(children,actions(on,c),strict=True))
    assert upper(0,start,start)==0
    tight=lower(d['lower'],start,(),0)
    assert tight[0]==0
    print(a,b,p,q,tight,flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for case in json.load(open('proofs.json')):
        check(case)
