"""Check the effect of the tie rule when reporting ONE missing prerequisite."""
from itertools import product,permutations
from test import dense
from plans import closure


def reply(p,order,last=True):
    done = 0
    for j in order:
        missing = p[j]&~done
        if missing:
            return j,(missing if last else missing&-missing).bit_length()-1
        done |= 1<<j
    return None


def earliest(p):
    v = tuple(range(len(p)))
    q = [0]*len(v)
    for j in v:
        for i in range(j):
            order = v[:i]+(j,)+v[i:j]+v[j+1:]
            if reply(p,order,False)==(j,i):
                q[j] |= 1<<i
    return tuple(q)


def named():
    ncases = 0
    for n in range(2,7):
        for p in product(*(range(1<<j) for j in range(n))):
            assert earliest(p)==p
            ncases += 1
    print('earliest-name DAGs',ncases)
    for r,a,m in [(1,1,4),(2,1,1),(2,1,2),(1,2,2)]:
        worlds = []
        for seq in product(range(1<<m),repeat=r):
            for b in (False,True):
                p,B = dense(a,m,seq,b,False)
                sim = list(p)
                for i in range(0,len(B),2):
                    for y in B[i]:
                        sim[y] |= sum(1<<x for col in B[:i:2] for x in col)
                worlds.append((seq[-1],p,closure(p),sim))
        hits,earlymax = 0,0
        for order in permutations(range(len(p))):
            fail,early = set(),set()
            for word,p,g,sim in worlds:
                answer = reply(p,order)
                assert reply(g,order)==answer
                if answer!=reply(sim,order):
                    fail.add(word)
                if reply(p,order,False)!=reply(sim,order,False):
                    early.add(word)
            assert len(fail)<=1
            earlymax = max(earlymax,len(early))
            hits += bool(fail)
        print('latest hits, max exceptional words with earliest',r,a,m,hits,earlymax)


if __name__=='__main__':
    named()

