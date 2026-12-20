"""Arbitrary monotone prerequisites on completed sets, one bit per complete trial."""
from itertools import product


def schedule(ready):
    n = len(ready)
    rows,seen = (),0
    while seen!=(1<<n)-1:
        row = tuple(i for i in range(n) if not seen>>i&1 and seen in ready[i])
        if not row:
            raise ValueError("blocked")
        rows += (row,)
        seen |= sum(1<<x for x in row)
    return rows


def trial(ready,order):
    assert sorted(order)==list(range(len(ready)))
    seen = 0
    for i in order:
        if seen not in ready[i]:
            return False
        seen |= 1<<i
    return True


def probes(n,rows):
    if not rows or not all(rows) or sorted(sum(rows,()))!=list(range(n)):
        raise ValueError("partition")
    w = max(map(len,rows))
    tests = [(sum((row[j%len(row):]+row[:j%len(row)] for row in rows),()),True)
             for j in range(w)]
    for i in range(1,len(rows)):
        for x in rows[i]:
            tests.append((sum(rows[:i-1],())+(x,)+tuple(y for y in sum(rows[i-1:],()) if y!=x),False))
    return tests


def menus(i,n):
    domain = [x for x in range(1<<n) if not x>>i&1]
    for b in range(1<<len(domain)):
        ok = {x for j,x in enumerate(domain) if b>>j&1}
        if ((1<<i)-1 in ok and all(x|1<<j in ok for x in ok for j in range(n) if j!=i)):
            yield ok


if __name__=='__main__':
    for n in range(1,5):
        plans = []
        for h in range(1,n+1):
            for lab in product(range(h),repeat=n):
                if len(set(lab))==h:
                    rows = tuple(tuple(x for x in range(n) if lab[x]==i) for i in range(h))
                    plans.append((rows,probes(n,rows)))
        count = 0
        for ready in product(*(list(menus(i,n)) for i in range(n))):
            truth = schedule(ready)
            for rows,tests in plans:
                assert all(trial(ready,o)==answer for o,answer in tests)==(truth==rows)
                count += 1
        print('earliest-plan decisions',n,count)

