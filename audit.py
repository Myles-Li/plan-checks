"""A separate small-instance audit using full matrix comparisons."""
from itertools import product,combinations,permutations
from plans import Lab,promised,first,closure,legal,layers


def build(r,a,s,symbols,m,kind,bit):
    # Work in final coordinates throughout, without inserting vertices.
    step = 1<<r
    slots = [(b,j) for b in range(a*step+1) for j in range(s if b%step==0 else m)]
    N = len(slots)+2*r
    p = [0]*N
    for i in range(r):
        p[i]=(1<<i)-1
        p[N-r+i]=((1<<i)-1)<<(N-r)
    for i,(b,x) in enumerate(slots,r):
        if b%step==0:
            p[i] |= (1<<r)-1
            for j in range(N-r,N):
                p[j] |= 1<<i
        for j,(c,y) in enumerate(slots,r):
            if i>=j:
                continue
            if not b%step and not c%step:
                on = (b==c or (bit if kind=='gap' else (b//step+bit)%2<(c//step+bit)%2))
            elif b==c or (b and (b&-b)==(c&-c)):
                on = False
            elif (b & -b if b else step) < (c & -c):
                on = symbols[(b&-b).bit_length()-1]>>x&1
            else:
                on = not symbols[(c&-c).bit_length()-1]>>y&1
            if on:
                p[j] |= 1<<i
    return p


def audit():
    count = 0
    for n in range(2,7):
        seen = set()
        for p in product(*(range(1<<i) for i in range(n))):
            q = closure(p)
            if q in seen:
                continue
            seen.add(q)
            h = max(k for k in range(1,n+1) if any(
                all(q[y]>>x&1 for x,y in combinations(c,2)) for c in combinations(range(n),k)))
            for r in (1,2):
                if h>2*r+2:
                    continue
                for k in range(2,min(n,4)+1):
                    box = Lab(p)
                    rows = promised(box,r,k)
                    assert legal(p,rows) and box.rounds<=r
                    assert len(rows)<=h+max(0,k-(2 if h==2*r+2 else 1))
                    count += 1
    print('promised audits',count)
    count = 0
    for r,m in [(1,3),(2,2),(3,1),(4,1)]:
        for a in (2,3,4):
            for symbols in product(range(1<<m),repeat=r):
                for s in (1,2,5):
                    for b in (0,1):
                        p = build(r,a,s,symbols,m,'gap',b)
                        h = 2*r+(1+a*b)*s
                        assert len(p)==2*r+(a+1)*s+a*(2**r-1)*m and len(layers(p))==h,(r,a,s,symbols,m,b,len(layers(p)),h)
                        count += 1
                x,y = (build(r,a,1,symbols,m,'parity',b) for b in (0,1))
                assert len(layers(x))==len(layers(y))==2*r+2
                assert len(layers([i|j for i,j in zip(x,y)]))==2*r+a+1
    print('stretch checks',count)
    # A two-level witness needs one positive trial in addition to
    # the failed swap. Demo y', x, y, x'. Only x<y is true.
    v = range(4)
    demo = tuple(v)
    base = (0,0,2,0)
    rivals = [(0,0,0,0),(0,0,2,2),(0,0,3,0),(0,0,2,1)]
    def separates(o):
        return {i for i,p in enumerate(rivals) if (first(base,o)==4)!=(first(p,o)==4)}
    masks = list(map(separates, permutations(v)))
    assert not separates(demo)
    assert min(j for j in range(1,5) if any(len(set().union(*c))==4 for c in combinations(masks,j)))==2
    print('h witness lower bound at h=2 OK')


if __name__=='__main__':
    audit()

