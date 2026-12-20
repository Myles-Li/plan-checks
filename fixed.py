"""Try to defeat the adaptive solver on small graphs with a learned fixed suite.
This stronger control has access to training graphs only."""
from collections import Counter
from itertools import permutations,combinations
from math import comb
from functools import lru_cache
from plans import Lab,fill,first,legal,layers
from metadata import tasks


@lru_cache(None)
def value(p):
    return len(layers(p)),sum(t.bit_count() for t in p)


def fit(n,train):
    base = tuple(range(n))
    # All permutations through n=6. For larger n, stable subset queries.
    if n<=6:
        pool = list(permutations(base))
    else:
        pool = sorted({fill(base,tuple(i for i in base if mask>>i&1)) for mask in range(1<<n)})
    pool.remove(base)
    ok = {o:[p for p in train if first(p,o)==n] for o in pool}
    inv = {o:tuple(sum(1<<j for j in base if j<i and o.index(j)<o.index(i))
                   for i in base) for o in pool}
    state = {p:tuple((1<<i)-1 for i in base) for p in train}
    suite = []
    def after(o,p):
        return tuple(x&y for x,y in zip(state[p],inv[o]))
    def gain(o):
        h = edges = 0
        for p in ok[o]:
            a,b = value(state[p])
            c,d = value(after(o,p))
            h += (a-c)*train[p]
            edges += (b-d)*train[p]
        return h,edges
    for _ in range(comb(n,2)):
        trial = max(pool,key=gain)
        for p in ok[trial]:
            state[p] = after(trial,p)
        pool.remove(trial)
        suite.append(trial)
    return suite


if __name__=='__main__':
    data = list(tasks())
    totals = Counter()
    for ds in sorted({row[0] for row in data}):
        for n in range(3,9):
            train = Counter(p for d,_,_,p in data if d!=ds and len(p)==n)
            test = [p for d,_,_,p in data if d==ds and len(p)==n]
            if not test:
                continue
            suite = fit(n,train)
            for p in test:
                box = Lab(p)
                box.ask(suite)
                rows = layers(box.upper)
                assert legal(p,rows)
                totals.update(dict(count=1,exact=int(len(rows)==len(layers(p))),levels=len(rows),
                                   q=box.q,work=box.work))
        print(ds,'cumulative',dict(totals))

