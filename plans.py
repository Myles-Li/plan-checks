"""Reference solvers. An oracle call only receives complete permutations.
An instance is indexed in successful demonstration order unless noted."""
from itertools import combinations, product
from math import comb


def closure(p):
    q = list(p)
    for i in range(len(q)):
        for j in range(len(q)):
            if q[j] >> i & 1:
                q[j] |= q[i]
    return tuple(q)


def layers(p):
    done, rows = 0, []
    while done.bit_count() < len(p):
        row = tuple(i for i,v in enumerate(p) if not done >> i & 1 and not v & ~done)
        if not row:
            raise ValueError("cycle")
        done |= sum(1 << x for x in row)
        rows.append(row)
    return tuple(rows)


def legal(p, rows):
    seen = 0
    for row in rows:
        if not row or any(p[i] & ~seen for i in row):
            return False
        seen |= sum(1 << x for x in row)
    return seen.bit_count() == len(p) == sum(map(len,rows))


def first(p, order):
    seen = 0
    for i,x in enumerate(order):
        if p[x] & ~seen:
            return i
        seen |= 1 << x
    return len(order)


def witness(p, rows):
    c = [rows[-1][0]]
    for row in reversed(rows[:-1]):
        c.insert(0,next(i for i in row if p[c[0]] >> i & 1))
    return tuple(c)


def checks(n, rows, chain):
    if (not rows or len(rows)!=len(chain) or sorted(sum(rows,()))!=list(range(n))
        or any(x not in row for x,row in zip(chain,rows))):
        raise ValueError("malformed certificate")
    orders = [sum((tuple(sorted(row,reverse=True)) for row in rows),())]
    for i,(x,y) in enumerate(zip(chain,chain[1:])):
        orders.append(sum(rows[:i],()) + tuple(a for a in rows[i] if a!=x)
                      + (y,x) + tuple(a for a in rows[i+1] if a!=y) + sum(rows[i+2:],()))
    return orders


def validate(bits, h):
    """Check exactly h Boolean answers. Never treat a failure index as a bit."""
    return (h > 0 and len(bits)==h and bits[0] is True
            and all(bit is False for bit in bits[1:]))


def fill(base, part):
    return tuple(part)+tuple(x for x in base if x not in part)


class Stop(Exception):
    pass


class Lab:
    """Memoized black box. A truncated batch contributes its successes to fallback."""
    def __init__(self, p, cap=10**9, waves=10**9, failure=False):
        self.n = len(p)
        self.base = tuple(range(self.n))
        assert first(p,self.base)==self.n
        self._oracle = lambda order:first(p,order)
        self.cap, self.waves, self.failure = cap,waves,failure
        self.cache = {self.base:self.n}
        self.upper = [(1<<i)-1 for i in self.base]
        self.q = self.rounds = self.work = self.depth = 0

    def positions(self, batch):
        """Zero-based index of the first failed action, or n for success."""
        if not self.failure:
            raise ValueError("first-failure feedback is disabled")
        batch = tuple(batch)
        self.ask(batch)
        return [self.cache[o] for o in batch]

    def ask(self, batch):
        """One Boolean per order, including when positions are available."""
        batch = tuple(batch)
        todo = [o for o in dict.fromkeys(batch) if o not in self.cache]
        if todo and self.rounds>=self.waves:
            raise Stop
        todo = todo[:self.cap-self.q]
        self.rounds += int(bool(todo))
        self.q += len(todo)
        depth = 0
        for o in todo:
            assert tuple(sorted(o))==self.base
            t = self._oracle(o)
            cost = min(t+1,self.n)
            self.work += cost
            depth = max(depth,cost)
            self.cache[o] = t if self.failure or t==self.n else -1
            seen = 0
            for x in o[:max(0,self.cache[o])]:
                self.upper[x] &= seen
                seen |= 1 << x
        self.depth += depth
        if any(o not in self.cache for o in batch):
            raise Stop
        return [self.cache[o]==self.n for o in batch]

    def solve(self, method):
        try:
            out = method(self)
        except Stop:
            out = None
        common = layers(self.upper)
        return common if out is None or len(common)<len(out) else out


def distance(box, m=0):
    if not isinstance(m,int) or m < 0:
        raise ValueError('m must be a nonnegative integer')
    v,n = box.base,box.n
    known = [0]*n
    D = 0
    while D < n-1:
        new = min(2*D+1+m,n-1)
        batch, pairs = [], []
        for i,j in combinations(v,2):
            if D < j-i <= new:
                middle = v[i+1:j]
                free = [x for x in middle if i+D<x<j-D]
                fixed = [x for x in middle if (x<=i+D and not known[x]>>i&1)
                         or (x>i+D and j<=x+D and known[j]>>x&1)]
                for mask in range(1<<len(free)):
                    front = fixed+[x for t,x in enumerate(free) if mask>>t&1]
                    batch.append(fill(v,v[:i]+tuple(sorted(front))+(j,)))
                    pairs.append((i,j))
        out = box.ask(batch)
        good = {a for a,b in zip(pairs,out) if b}
        for i,j in pairs:
            if (i,j) not in good:
                known[j] |= 1<<i
        D = new
    assert tuple(box.upper)==tuple(known)
    return layers(known)


def fixed(box, kind='middle'):
    v = box.base
    orders = []
    for i,j in combinations(v,2):
        d = j-i-1
        cuts = {'middle':[d//2],'ends':[0,d],'postpone':[d],'advance':[0]}[kind]
        for k in cuts:
            orders.append(fill(v,v[:i]+v[i+1:i+1+k]+(j,)))
    box.ask(orders)


def peel(box, promise=None):
    left,right,v = (),(),box.base
    while len(v)>1 and (promise is None or len(left)<promise):
        orders = []
        for x in v:
            rest = tuple(y for y in v if y!=x)
            for z in ((x,)+rest,rest+(x,)):
                orders.append(sum(left,())+z+sum(right,()))
        flags = box.ask(orders)
        low = tuple(x for x,b in zip(v,flags[::2]) if b)
        high = tuple(x for x,b in zip(v,flags[1::2]) if b and x not in low)
        v = tuple(x for x in v if x not in low+high)
        left += (low,)
        if high:
            right = (high,)+right
    return left+((v,) if v else ())+right


def insert(box):
    rows = []
    for x in box.base:
        lo,hi = 0,len(rows)
        while lo<hi:
            j = (lo+hi)//2
            passed, = box.ask([fill(box.base,sum(rows[:j],())+(x,))])
            if passed:
                hi = j
            else:
                lo = j+1
        if lo==len(rows):
            rows.append(())
        rows[lo] += (x,)
    return tuple(rows)


def pfast(box):
    # In the binary model, ask all completed prefixes in the same wave.
    v = box.base
    branches = [v[:i]+v[i+1:] for i in v[:-1]]
    while branches:
        if box.failure:
            pos = box.positions([fill(v,b) for b in branches])
        else:
            out = iter(box.ask([fill(v,b[:k]) for b in branches for k in range(1,len(b)+1)]))
            pos = []
            for b in branches:
                flags = [next(out) for _ in b]
                pos.append(flags.index(False) if False in flags else len(b))
        branches = [b[:j]+b[j+1:] for b,j in zip(branches,pos) if j<len(b) and len(b)>1]


def pradet(box):
    v = box.base
    active = set(combinations(v,2))
    used = set()
    while True:
        todo = [(i,j) for i,j in sorted(active-used)
                if not any((i,k) in active and (k,j) in active for k in range(i+1,j))]
        if not todo:
            return
        batch = []
        for i,j in todo:
            # Every pair still in active other than (i,j) is preserved.
            part = tuple(k for k in v[i+1:j] if (i,k) not in active)
            batch.append(fill(v,v[:i]+part+(j,)))
        flags = box.ask(batch)
        used.update(todo)
        active.difference_update(t for t,b in zip(todo,flags) if b)
        assert active=={(x,y) for x,y in combinations(v,2) if box.upper[y]>>x&1}


def plan_only(box, rows, adaptive=False):
    # Return optimality of an untrusted plan. rows is a partition.
    if sorted(sum(rows,()))!=list(box.base) or not all(rows):
        return False
    reach = rows[0]
    tests = [sum((tuple(sorted(row,reverse=True)) for row in rows),())]
    if adaptive and not all(box.ask(tests)):
        return False
    pairs = []
    for i,row in enumerate(rows[1:]):
        if adaptive:
            front = tuple(x for x in rows[i] if x not in reach)
            flags = box.ask([fill(sum(rows,()),sum(rows[:i],())+front+(y,)) for y in row])
            reach = tuple(y for y,b in zip(row,flags) if not b)
            if not reach:
                return False
        else:
            for x,y in product(rows[i],row):
                pairs.append((x,y))
                tests.append(fill(sum(rows,()),sum(rows[:i],())+
                                  tuple(z for z in rows[i] if z!=x)+(y,)))
    if adaptive:
        return True
    flags = box.ask(tests)
    if not flags[0]:
        return False
    edges = {e for e,b in zip(pairs,flags[1:]) if not b}
    for row in rows[1:]:
        reach = tuple(y for y in row if any((x,y) in edges for x in reach))
    return bool(reach)


if __name__=='__main__':
    p = (0,0,1,6)
    box = Lab(p)
    rows = box.solve(distance)
    chain = witness(box.upper,rows)
    assert validate(Lab(p).ask(checks(len(p),rows,chain)),len(rows))
    print(rows,chain,box.q,box.rounds)


def promised(box,r,k):
    """If H<=2r+2, return at most H+k-1 levels for k>=2.
    If H=2r+2 is known, return at most H+k-2. Co-schedule the
    two independent adaptive strategies in each wave."""
    n = box.n
    assert 2<=k<=n and r>=1
    blocks = [box.base[i*n//k:(i+1)*n//k] for i in range(k)]
    B = (1<<r)-1
    m = max(0,(max(map(len,blocks))-2)//B)
    known = [0]*n
    left,right,v = (),(),box.base
    D = 0
    for _ in range(r):
        new = 2*D+1+m
        batch,pairs = [],[]
        for block in blocks:
            for i,j in combinations(block,2):
                if not D<j-i<=new:
                    continue
                free = [z for z in range(i+1,j) if i+D<z<j-D]
                for mask in range(1<<len(free)):
                    head = []
                    for z in range(i+1,j):
                        if z<=i+D:
                            take = not (known[z]>>i&1)
                        elif j<=z+D:
                            take = known[j]>>z&1
                        else:
                            take = mask>>free.index(z)&1
                        if take:
                            head.append(z)
                    batch.append(fill(box.base,box.base[:i]+tuple(head)+(j,)))
                    pairs.append((i,j))
        for x in v:
            rest = tuple(y for y in v if y!=x)
            for z in ((x,)+rest,rest+(x,)):
                batch.append(sum(left,())+z+sum(right,()))
        replies = box.ask(batch)
        good = {a for a,b in zip(pairs,replies) if b}
        for i,j in pairs:
            if (i,j) not in good:
                known[j] |= 1<<i
        flags = replies[len(pairs):]
        low = tuple(x for x,b in zip(v,flags[::2]) if b)
        high = tuple(x for x,b in zip(v,flags[1::2]) if b and x not in low)
        v = tuple(x for x in v if x not in low+high)
        if low:
            left += (low,)
        if high:
            right = (high,)+right
        D = new
    if not v:
        return left+right
    middle = [[] for _ in blocks]
    for i in v:
        j = next(t for t,B in enumerate(blocks) if i in B)
        if any(known[x]>>i&1 for x in v):
            j = 0
        if any(known[i]>>x&1 for x in v):
            j = k-1
        middle[j].append(i)
    return left+tuple(tuple(row) for row in middle if row)+right

