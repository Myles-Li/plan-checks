"""Exhaustive formula checks, small adversarial instances and controls."""
from itertools import permutations,product,combinations
from math import comb
import random
from plans import (Lab, checks, validate, first, legal, closure, layers, witness, distance,
                   peel, insert, pfast, pradet, plan_only)


def truth(p):
    # Build ancestor sets in reverse by direct graph search. No DP or Warshall.
    def ancestors(i):
        stack,seen = [i],set()
        while stack:
            x = stack.pop()
            for j in range(len(p)):
                if p[x]>>j&1 and j not in seen:
                    stack.append(j)
                    seen.add(j)
        return sum(1<<j for j in seen)
    return tuple(ancestors(x) for x in range(len(p)))


def longest(p):
    def length(i):
        return 1+max((length(j) for j in range(len(p)) if p[i]>>j&1),default=0)
    return max(length(i) for i in range(len(p)))


def exhaust():
    for n in range(1,7):
        seen = set()
        tc = 0
        for p in product(*(range(1<<i) for i in range(n))):
            g = truth(p)
            if g in seen:
                continue
            seen.add(g)
            h = longest(p)
            for method in [distance,peel,insert,pfast,pradet,lambda x:distance(x,1),lambda x:distance(x,2)]:
                box = Lab(p)
                out = box.solve(method)
                assert legal(p,out) and len(out)==h,(p,method,out)
                if method not in [peel,insert]:
                    assert tuple(box.upper)==g,(p,method,box.upper,g)
                if method==distance:
                    assert box.q<=comb(n,2) and box.rounds<=(n-1).bit_length()
            for cap in range(h//2,h//2+2):
                b = Lab(p)
                result = peel(b,cap)
                assert b.q<=2*n*cap and b.rounds<=cap and legal(p,result) and len(result)==h
            for method in [distance,peel,insert,pradet]:
                result = Lab(p,failure=True).solve(method)
                assert legal(p,result) and len(result)==h,(method,p,result)
            b = Lab(p,failure=True)
            b.solve(pfast)
            assert tuple(b.upper)==g
            rows = layers(p)
            assert validate(Lab(p).ask(checks(n,rows,witness(p,rows))),len(rows))
            if n<=5:
                for k in range(1,n+1):
                    for v in product(range(k),repeat=n):
                        if len(set(v))<k:
                            continue
                        rows = tuple(tuple(i for i in range(n) if v[i]==j) for j in range(k))
                        good = legal(p,rows)
                        for adaptive in (True,False):
                            for feedback in (False,True):
                                assert plan_only(Lab(p,failure=feedback),rows,adaptive)==(good and k==h)
                        for chain in product(*rows):
                            tests = checks(n,rows,chain)
                            bits = [first(p,o)==n for o in tests]
                            ok = all(g[y]>>x&1 for x,y in zip(chain,chain[1:]))
                            assert validate(bits,k)==(good and ok)
                            tc += 1
        print('posets, certificates',n,len(seen),tc)


def dense(a,m,seq,b,tails=True):
    # The same m bits are reused across gaps of each refinement.
    r = len(seq)
    blocks = [[i] for i in range(a+1)]
    edges = {(i,i+1) for i in range(a)} if b else set()
    count = a+1
    for mask in seq:
        newer = []
        for i in range(len(blocks)-1):
            fresh = list(range(count,count+m))
            count += m
            for j,z in enumerate(fresh):
                if mask>>j&1:
                    edges.update((z,y) for row in blocks[i+1:] for y in row)
                else:
                    edges.update((x,z) for row in blocks[:i+1] for x in row)
            newer += [blocks[i],fresh]
        blocks = newer+[blocks[-1]]
    left = list(range(count,count+r)) if tails else []
    right = list(range(count+r,count+2*r)) if tails else []
    if tails:
        edges.update(zip(left,left[1:]+[0]))
        edges.update(zip([a]+right,right))
    order = left+sum(blocks,[])+right
    idx = {x:i for i,x in enumerate(order)}
    p = [0]*len(order)
    for x,y in edges:
        assert idx[x]<idx[y]
        p[idx[y]] |= 1<<idx[x]
    return tuple(p),[[idx[x] for x in row] for row in blocks]


def guards():
    for r,a,m in [(1,1,3),(2,1,2),(3,1,2),(2,3,2),(3,5,1),(4,1,1)]:
        heights = set()
        for seq in product(range(1<<m),repeat=r):
            for b in [False,True]:
                p,_ = dense(a,m,seq,b)
                assert len(p)==2*r+a+1+a*(2**r-1)*m
                h = len(layers(p))
                assert h==2*r+a+1 if b else h<=2*r+1
                if not b:
                    heights.add(h)
        print('height',r,a,m,len(p),sorted(heights))
    for r,a,m in [(1,1,4),(2,1,1),(2,1,2),(3,1,1),(1,2,2)]:
        worlds = []
        for seq in product(range(1<<m),repeat=r):
            for b in (False,True):
                p,B = dense(a,m,seq,b,False)
                sim = list(p)
                for i,row in enumerate(B):
                    if i%2==0:
                        for y in row:
                            sim[y] |= sum(1<<x for earlier in B[:i:2] for x in earlier)
                worlds.append((seq[-1],p,sim))
        n = len(p)
        perms = permutations(range(n)) if n<=8 else (random.Random(seed).sample(range(n),n) for seed in range(2000))
        hits = 0
        for order in perms:
            values = {f for f,g,h in worlds if first(g,order)!=first(h,order)}
            assert len(values)<=1
            hits += bool(values)
        print('fresh-symbol check',r,a,m,n,hits)
    p,B = dense(1,3,(5,),False,False)
    q,_ = dense(1,3,(5,),True,False)
    v = B[-1][0]
    o = (v,)+tuple(range(v))
    assert first(p,o)==first(q,o)==0 and p[v]!=q[v]
    print('first position same, missing sets differ',p[v],q[v])


def sparse(r,m,seq,b):
    # m is a power of two. Each potential private edge has two spines.
    assert m>0 and not m&(m-1)
    count = 2
    public = []
    private = [(0,1,b)]
    tip = {}
    def new():
        nonlocal count
        count += 1
        return count-1
    def tree(i,end,out):
        root = new()
        def link(x,y):
            public.append((x,y) if out else (y,x))
        link(tip.get((i,out),end),root)
        tip[i,out] = root
        nodes = [new()]
        link(root,nodes[0])
        while len(nodes)<m:
            nxt = []
            for x in nodes:
                for _ in range(2):
                    nxt.append(new())
                    link(x,nxt[-1])
            nodes = nxt
        return nodes
    for mask in seq:
        for i,(x,y,_) in enumerate(private.copy()):
            left,right = tree(i,x,True),tree(i,y,False)
            for j,(l,u) in enumerate(zip(left,right)):
                z = new()
                private.extend(((l,z,not (mask>>j&1)),(z,u,bool(mask>>j&1))))
    L = r*((m.bit_length()-1)+3)
    x,y = 0,1
    for _ in range(L):
        s,t = new(),new()
        public.extend(((s,x),(y,t)))
        x,y = s,t
    edges = public+[(x,y) for x,y,e in private if e]
    degree = [0]*count
    p = [0]*count
    potential = [0]*count
    for x,y in edges:
        degree[x]+=1
        degree[y]+=1
        p[y] |= 1<<x
    for x,y in public+[(x,y) for x,y,e in private]:
        potential[y] |= 1<<x
    order = sum(layers(potential),())
    assert first(p,order)==count and max(degree)<=3
    height = len(layers(p))
    assert height==2*L+2 if b else height<=2*L+1
    assert count==2+2*L+5*((1+2*m)**r-1)//2
    return count,height


def variations():
    for r,m in [(1,1),(2,2),(3,2),(2,4),(3,4)]:
        rng = random.Random(735)
        for _ in range(8):
            seq = [rng.randrange(1<<m) for _ in range(r)]
            lo = sparse(r,m,seq,False)
            hi = sparse(r,m,seq,True)
        print('degree three',r,m,lo,hi)
    for w in (1,2,3):
        # All middle pairs mandatory except possibly one. Outer links
        # are incident only with that pair. All demos identical.
        n = 2*w+2
        worlds = []
        for x,y in product(range(1,w+1),range(w+1,n-1)):
            p = [0]*n
            p[x] = 1
            p[-1] = 1<<y
            for j in range(w+1,n-1):
                p[j] = (1<<(w+1))-2
            q = p.copy()
            q[y] -= 1<<x
            assert longest(p)==4 and longest(q)==(2 if w==1 else 3)
            worlds.append((p,q))
        for order in permutations(range(n)):
            assert sum(first(p,order)!=first(q,order) for p,q in worlds)<=1
        print('plan-only',w,len(worlds))
    # OR precondition, any nonempty prefix enables z.
    def ok(o):
        return o.index('z')>0
    assert ok('azb') and ok('bza') and not ok('zab')
    # A true optimal plan, a false witness and an invalid plan of equal height.
    p = (0,0,1)
    assert not validate(Lab(p).ask(checks(3,((0,1),(2,)),(1,2))),2)
    assert not legal(p,((0,2),(1,)))
    # A failed order at index one used to be consumed as a true bit.
    b = Lab((0,1,0), failure=True)
    bad = ((0,1,2),)
    trial = checks(3,bad,(0,))
    assert b.positions(trial)==[1]
    assert b.ask(trial)==[False] and b.q==1 and b.rounds==1
    assert not plan_only(b,bad) and not validate(b.positions(trial),1)
    assert not validate([True],2) and not validate([True,0],2)
    assert not validate([],1) and not validate([True,False,False],2)
    assert validate([True,False],2)
    print('negative controls OK')


if __name__=='__main__':
    guards()
    variations()
    exhaust()

