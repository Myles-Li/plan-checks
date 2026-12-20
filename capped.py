"""Finite threshold for a promised or revealed height, and stress tests."""
from fractions import Fraction
from itertools import product
from functools import lru_cache
from plans import layers, closure, legal
import random


def max_sum(k,s,d):
    """Maximum total over words of length <= k, entries <= d, adjacent sums <= s."""
    assert s>=2 and 1<=d<=s and k>=1
    if k==1:
        return d
    c = min(s,2*d)
    return k//2*c+k%2*min(d,s-1)


def threshold(s,alpha=1,e=0,r=1,given=False):
    """Largest number of intervals that can safely be combined."""
    assert s>=2 and alpha>=1 and e>=0
    alpha = Fraction(alpha)
    k = 1
    while all(2*r+max_sum(k+1,s,d)<=alpha*(2*r+(s if given else d))+e for d in range(1,s+1)):
        k += 1
    return k


def local(p,blocks,s):
    """Merge within-interval orders on the residual. p is the residual closure."""
    n = len(p)
    g = [sum(1<<i for i in range(j) if blocks[i]==blocks[j] and p[j]>>i&1) for j in range(n)]
    before,after = [1]*n,[1]*n
    for j in range(n):
        for i in range(j):
            if g[j]>>i&1:
                before[j] = max(before[j],1+before[i])
    for j in reversed(range(n)):
        for i in range(j):
            if g[j]>>i&1:
                after[i] = max(after[i],1+after[j])
    for j in range(n):
        g[j] |= sum(1<<i for i in range(j) if blocks[i]<blocks[j] and before[i]+after[j]<=s)
    return layers(g)


def pattern(words,r,m,seq,variant):
    # Three copies of the original chains inside each block. One common
    # set of new vertices. variant is None or a triple of parity bits.
    blocks,eds,groups = [],[],[]
    uid = 0
    for w in words:
        row = []
        for _ in range(3):
            chain = list(range(uid,uid+w))
            uid += w
            row.append(chain)
            eds += list(zip(chain,chain[1:]))
        blocks.append(sum(row,[]))
        groups.append(row)
    orig = sum(blocks,[])
    if variant is not None:
        for i in range(len(words)-1):
            for lane,bit in enumerate(variant):
                if i%2==bit:
                    eds.append((groups[i][lane][-1],groups[i+1][lane][0]))
    for mask in seq:
        newer = []
        for i in range(len(blocks)-1):
            fresh = list(range(uid,uid+m))
            uid += m
            for j,z in enumerate(fresh):
                if mask>>j&1:
                    eds += [(z,y) for y in sum(blocks[i+1:],[])]
                else:
                    eds += [(x,z) for x in sum(blocks[:i+1],[])]
            newer += [blocks[i],fresh]
        blocks = newer+[blocks[-1]]
    front = list(range(uid,uid+r))
    back = list(range(uid+r,uid+2*r))
    eds += list(zip(front,front[1:]))+list(zip(back,back[1:]))
    for x in orig:
        eds.extend([(front[-1],x),(x,back[0])])
    v = front+sum(blocks,[])+back
    idx = {x:i for i,x in enumerate(v)}
    p = [0]*len(v)
    for a,b in eds:
        assert idx[a]<idx[b]
        p[idx[b]] |= 1<<idx[a]
    return tuple(p)


def check():
    rng = random.Random(201923)
    tests = 0
    for s in range(2,7):
        for k in range(1,7):
            for d in range(1,s+1):
                best = max(sum(w) for w in product(range(1,d+1),repeat=k)
                           if all(x+y<=s for x,y in zip(w,w[1:])))
                assert best==max_sum(k,s,d)
        for e in range(4):
            assert threshold(s,e=e)==1+(2*e+1)//s
            for given in (False,True):
                for alpha in (1,Fraction(3,2),2):
                    k = threshold(s,alpha,e,1,given)
                    for _ in range(100):
                        n = rng.randrange(1,20)
                        h = [rng.randrange(s) for i in range(n)]
                        p = closure([sum(1<<i for i in range(j) if h[i]<h[j] and rng.randrange(2))
                                     for j in range(n)])
                        rows = local(p,[i*k//n for i in range(n)],s)
                        true = len(layers(p))
                        assert legal(p,rows) and len(rows)+2<=alpha*(2+(s if given else true))+e
                        tests += 1
    print('interval merge checks',tests)
    total = 0
    for word in ((1,1),(1,2,1),(2,3,2,3),(4,1,4,1,4)):
        for seq in product(range(4),repeat=2):
            null = pattern(word,2,2,seq,None)
            parity = [pattern(word,2,2,seq,(b,b,b)) for b in range(2)]
            assert len(layers(null))==4+max(word)
            assert len(layers([x|y for x,y in zip(*parity)]))==4+sum(word)
            for v in product(range(2),repeat=3):
                p = pattern(word,2,2,seq,v)
                assert len(p)==4+3*sum(word)+6*(len(word)-1)
                assert len(layers(p))<=4+max(x+y for x,y in zip(word,word[1:]))
                total += 1
    print('paired lower-family checks',total)


if __name__=='__main__':
    check()

