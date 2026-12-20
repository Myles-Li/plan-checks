"""CPU-only comparisons on graph simulations, including negative controls."""
from collections import Counter
from itertools import combinations
from math import comb
from statistics import median
from time import perf_counter
import random
from plans import (Lab, first, layers, legal, fixed, distance, insert, peel, pfast, pradet,
                   checks, validate, witness, closure)
from metadata import tasks,cloud


def compare(name, data, policies=('full','cap','cap2')):
    print(name,'count n h',len(data),sum(map(len,data)),sum(len(layers(p)) for p in data))
    methods = dict(middle=fixed, both=lambda x:fixed(x,'ends'), distance=distance,
                   peel=peel, insert=insert, pfast=pfast, native=pfast, pradet=pradet)
    for policy in policies:
        print(policy,'method exact levels Q waves actions depth complete')
        for label,method in methods.items():
            acc = Counter()
            for p in data:
                cap = 10**8 if policy=='full' else comb(len(p),2)
                waves = 2 if policy=='cap2' else 10**8
                b = Lab(p,cap,waves,label=='native')
                rows = b.solve(method)
                h = len(layers(p))
                assert legal(p,rows)
                if policy=='full' and label not in ('middle','both'):
                    assert len(rows)==h
                acc.update(dict(exact=int(len(rows)==h), levels=len(rows), Q=b.q,waves=b.rounds,
                                actions=b.work,depth=b.depth, complete=int(tuple(b.upper)==closure(p))))
            print(label,*acc.values())


def lanes(seed=734):
    rng = random.Random(seed)
    for _ in range(100):
        labels = list(range(4))*6
        rng.shuffle(labels)
        last,p = {},[]
        for j,t in enumerate(labels):
            p.append(1<<last[t] if t in last else 0)
            last[t] = j
        # Known outdegree-one method. The first failure on deletion
        # already identifies the only possible direct successor.
        v = tuple(range(len(p)))
        g = [0]*len(p)
        b = Lab(p,failure=True)
        perms = [v[:i]+v[i+1:]+(i,) for i in v[:-1]]
        for i,(order,j) in enumerate(zip(perms,b.positions(perms))):
            if j<len(p):
                g[order[j]] |= 1<<i
        assert tuple(g)==tuple(p) and b.q==23
        yield tuple(p)


def replay():
    for n,e,ids,p,A in cloud():
        for tau in (1/3,.5):
            guess = tuple(sum(1<<i for i in range(len(ids)) if i!=j and A[i][j]>=tau)
                          for j in range(len(ids)))
            rows = layers(guess)
            demo = sum(layers(p),())
            # Use that demonstration as the tie breaker, without revealing edges.
            idx = {x:i for i,x in enumerate(demo)}
            relabeled = tuple(tuple(idx[x] for x in row) for row in rows)
            orders = checks(len(p),relabeled,tuple(idx[x] for x in witness(guess,rows)))
            bits = [first(p,tuple(demo[i] for i in o))==len(p) for o in orders]
            bad = [(ids[i],ids[j]) for row in rows for j in row for i in row if p[j]>>i&1]
            print(n,e,round(tau,3),len(layers(p)),len(rows),bits[0],validate(bits,len(rows)),bad)
            assert bits[0]==legal(p,rows)
            if validate(bits,len(rows)):
                assert len(rows)==len(layers(p))


def timing(data):
    # Local serial process time including Python and allocation, no real services.
    for tag,method in [('middle',fixed),('distance',distance),('insert',insert),('peel',peel),
                       ('native',pfast),('PRADET-wave',pradet),('known',None)]:
        elapsed = []
        for _ in range(5):
            t = perf_counter()
            for p in data:
                if method is None:
                    layers(p)
                else:
                    Lab(p,failure=tag=='native').solve(method)
            elapsed.append((perf_counter()-t)*1e6/len(data))
        print('us/task',tag,*[round(x,2) for x in (min(elapsed),median(elapsed),max(elapsed))])


if __name__=='__main__':
    data = [p for _,_,_,p in tasks()]
    compare('mixed',data)
    timing(data)
    compare('lanes',list(lanes()),('full','cap2'))
    replay()

