"""A controlled local latency experiment. Each attempted job sleeps 1 ms.
Eight worker threads share a pool. Resets allocate new Python state only."""
from concurrent.futures import ThreadPoolExecutor
from time import perf_counter,sleep
from statistics import median
import random
from plans import Lab, first, layers, legal, distance, peel, insert, fixed
from metadata import tasks


class Timed(Lab):
    def trial(self,o):
        seen = 0
        for i,x in enumerate(o):
            sleep(.001)
            if self.p[x] & ~seen:
                return i
            seen |= 1<<x
        return len(o)

    def ask(self,batch):
        todo = [o for o in dict.fromkeys(batch) if o not in self.cache]
        results = dict(zip(todo,pool.map(self.trial,todo)))
        self._oracle = results.__getitem__
        return super().ask(batch)


def deploy(p,rows):
    done = 0
    for row in rows:
        assert all(not p[x] & ~done for x in row)
        jobs = [pool.submit(sleep,.001) for x in row]
        for job in jobs:
            job.result()
        done |= sum(1<<x for x in row)


if __name__=='__main__':
    data = [p for _,_,_,p in tasks()]
    rng = random.Random(83)
    data = rng.sample(data,40)
    methods = dict(demo=None,known=layers,middle=fixed,distance=distance,peel=peel,insert=insert)
    with ThreadPoolExecutor(8) as pool:
        list(pool.map(sleep,[.001]*8))
        result = {name:[] for name in methods}
        for _ in range(3):
            rng.shuffle(data)
            for p in data:
                for name in rng.sample(list(methods),len(methods)):
                    start = perf_counter()
                    if name=='demo':
                        rows = tuple((i,) for i in range(len(p)))
                    elif name=='known':
                        rows = layers(p)
                    else:
                        b = Timed(p)
                        b.p = p
                        rows = b.solve(methods[name])
                    mid = perf_counter()
                    deploy(p,rows)
                    end = perf_counter()
                    result[name].append(((mid-start)*1000,(end-mid)*1000))
        for name,records in result.items():
            setup,once = (sum(col)/len(col) for col in zip(*records))
            print(name,'setup, deploy, total x1, x10 estimated (mean ms)',
                  *(round(x,3) for x in (setup,once,setup+once,setup+10*once)))

