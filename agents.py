"""A small supervised selector. Arms are plans with one designated chain.
Cross-domain diagnostic on mixed tasks. No execution outside the simulator."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from time import perf_counter
import os,re,random,hashlib
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from sklearn.feature_extraction import DictVectorizer
from sklearn.ensemble import ExtraTreesRegressor
from metadata import tasks
from plans import Lab,checks,validate,layers,legal,distance,first,fixed


@lru_cache(None)
def menu(n):
    # Enumerate interval partitions with two choices of witness.
    # Also isolate each action, preserving the order of the other n-1.
    v = tuple(range(n))
    pool = {}
    def include(rows):
        for side in (0,-1):
            pool[(rows,tuple(row[side] for row in rows))] = None
    include(tuple((x,) for x in v))
    include((v,))
    for x in v:
        rest = tuple((y,) for y in v if y!=x)
        for i in range(n-1):
            include(rest[:i]+(tuple(sorted((rest[i][0],x))),)+rest[i+1:])
    for mask in range(1,2**(n-1)-1):
        ends = [0]+[i+1 for i in range(n-1) if mask>>i&1]+[n]
        include(tuple(v[i:j] for i,j in zip(ends,ends[1:])))
    pool = list(pool)
    rng = random.Random(117+n)
    rng.shuffle(pool)
    return tuple(pool[:32])


def inputs(names):
    feats = {'n':len(names)}
    for j,x in enumerate(names):
        for word in re.findall('[A-Z]?[a-z]+|[A-Z]+(?=[A-Z]|$)|[0-9]+',x.replace('_',' ')):
            feats[str(j)+'/'+word.lower()] = 1
        feats[str(j)+'='+x] = 1
    return feats


def nameshift(names):
    return tuple('zzopaque'+str(i) for i in range(len(names)))


@lru_cache(None)
def label(p):
    # The same full batches are paid in the two feedback arms.
    # The feasibility-only selector masks out all swap answers.
    # Only the third (reference) selector accesses height labels.
    n = len(p)
    b = Lab(p)
    tests = [checks(n,*a) for a in menu(n)]
    b.ask(sum(tests,[]))
    feasible,cert,teacher = [],[],[]
    for (rows,c),orders in zip(menu(n),tests):
        bits = b.ask(orders)
        ok = bits[0]
        feasible.append(ok*(1+(n-len(rows))/n))
        cert.append(int(validate(bits,len(rows))))
        teacher.append(int(ok and len(rows)==len(layers(p))))
    short = [int(s>0 and s==max(feasible)) for s in feasible]
    return [feasible,cert,teacher,short],(b.q,b.work)


def shape(p):
    # Demo order is retained. Distinct names are discarded.
    from plans import closure
    return closure(p)


@lru_cache(None)
def evaluate(p,arm):
    n = len(p)
    rows,c = menu(n)[arm]
    h = len(layers(p))
    b = Lab(p)
    orders = checks(n,rows,c)
    out = b.ask(orders)
    ok = legal(p,rows)
    cert = validate(out,len(rows))
    assert ok==out[0] and (not cert or ok and h==len(rows))
    equal_bad = int(h==len(rows) and not ok)
    # A safe fallback may use all successes in the certificate batch.
    safe = rows if ok else layers(b.upper)
    assert legal(p,safe)
    q = b.q
    middle = Lab(p,cap=q)
    mid = middle.solve(fixed)
    bad_witness = None
    if cert:
        for j,row in enumerate(rows):
            for u in row:
                alt = c[:j]+(u,)+c[j+1:]
                if alt!=c and not validate(Lab(p).ask(checks(n,rows,alt)),len(rows)):
                    bad_witness = alt
                    break
            if bad_witness:
                break
    # Correct by full discovery only after the certificate is rejected.
    if not cert:
        ans = b.solve(distance)
        assert legal(p,ans) and len(ans)==h
    return Counter(total=1,hit=int(ok and h==len(rows)),unsafe=int(not ok),
        equal_bad=equal_bad,accepted=int(cert),changed_rejected=int(bad_witness is not None),
        q=q,safe_hit=int(len(safe)==h),safe_levels=len(safe),matched_middle=int(len(mid)==h),
        repair_q=b.q,repair_waves=b.rounds)


def experiment(data,folds,seed):
    totals = defaultdict(Counter)
    for fold in sorted(set(folds)):
        for n in sorted({len(p) for _,_,_,p in data}):
            train = [j for j,t in enumerate(folds) if t!=fold and len(data[j][3])==n]
            test = [j for j,t in enumerate(folds) if t==fold and len(data[j][3])==n]
            if not test:
                continue
            if not train:
                print('no training stratum',n,fold,len(test))
                continue
            tr = [data[j] for j in train]
            te = [data[j] for j in test]
            labels,cost = zip(*(label(p) for _,_,_,p in tr))
            v = DictVectorizer(sparse=False)
            X = v.fit_transform([inputs(names) for _,_,names,_ in tr])
            seen = {shape(p) for _,_,_,p in tr}
            if seed==17:
                totals['training'].update(dict(rows=len(tr),q=sum(x for x,y in cost),
                    actions=sum(y for x,y in cost),test=len(te),has_cert=sum(max(label(p)[0][1]) for _,_,_,p in te),
                    has_plan=sum(max(label(p)[0][2]) for _,_,_,p in te)))
            for i,name in enumerate(('feasible','certificate','reference','shortest-feasible')):
                y = np.array(labels)[:,i,:]
                model = ExtraTreesRegressor(n_estimators=32,min_samples_leaf=2,
                                             random_state=seed,n_jobs=1).fit(X,y)
                for mode in ['named','opaque','prior']:
                    start = perf_counter()
                    if mode=='prior':
                        chosen = np.repeat(y.mean(axis=0).argmax(),len(te))
                    else:
                        Z = v.transform([inputs(names if mode=='named' else nameshift(names)) for _,_,names,_ in te])
                        chosen = model.predict(Z).argmax(axis=1)
                    ms = (perf_counter()-start)*1000
                    totals[name,mode]['ms'] += round(ms,3)
                    for (ds,key,names,p),arm in zip(te,chosen):
                        out = evaluate(p,arm)
                        totals[name,mode].update(out)
                        if mode=='named':
                            totals[name,fold].update(out)
                            if shape(p) not in seen:
                                totals[name,'novel'].update(out)
                            if seed==17 and name=='certificate' and out['equal_bad'] and not totals['example']:
                                print('equal-height failure',ds,key,p,menu(n)[arm])
                                totals['example']['n']+=1
    for k,val in totals.items():
        if k=='example' or (seed!=17 and (k[1]!='named')):
            continue
        print(seed,k,dict(val))


if __name__=='__main__':
    data = list(tasks())
    # Make sure a named workflow graph cannot appear in two domain folds.
    owners = defaultdict(set)
    for ds,key,v,p in data:
        owners[tuple(sorted(v))].add(ds)
    data = [item for item in data if len(owners[tuple(sorted(item[2]))])==1]
    print('rows with domain-exclusive tool sets',len(data))
    print('domain folds')
    for seed in (17,83,241):
        experiment(data,[d for d,*_ in data],seed)
    print('grouped tool set folds')
    folds = [int(hashlib.sha256(repr(sorted(v)).encode()).hexdigest(),16)%3 for _,_,v,p in data]
    experiment(data,folds,17)

