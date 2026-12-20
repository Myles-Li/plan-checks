"""Read only pinned graph metadata. Never import or call third-party tools."""
import hashlib, json, random, requests
from collections import Counter
from pathlib import PurePosixPath

TB = 'd12764a8fa650f49f50507a02c3e707c71c67621'
BP = 'f87e137dfa9d5ec936413328de3252ab7d4901f4'

def tasks():
    for ds in ('dailylifeapis','multimedia','huggingface'):
        url = f'https://huggingface.co/datasets/microsoft/Taskbench/resolve/{TB}/data_{ds}/data.json'
        counts = Counter()
        sha = hashlib.sha256()
        with requests.get(url, timeout=50, stream=True) as resp:
            resp.raise_for_status()
            for line in resp.iter_lines(chunk_size=65536):
                if not line:
                    continue
                sha.update(line+b'\n')
                counts['total'] += 1
                row = json.loads(line)
                names = [v['task'] for v in row['task_nodes']]
                if len(set(names)) != len(names) or len(names) < 2:
                    continue
                edges = {(e['source'],e['target']) for e in row['task_links']}
                if any(x not in names or y not in names for x,y in edges):
                    continue
                order = []
                rng = random.Random('task-'+str(row['id']))
                while len(order) < len(names):
                    ready = [v for v in names if v not in order and all(x in order for x,y in edges if y==v)]
                    if not ready:
                        break
                    order.append(rng.choice(ready))
                if len(order) != len(names):
                    continue
                counts['valid'] += 1
                p = tuple(sum(1<<order.index(x) for x,y in edges if y==v) for v in order)
                if not edges or all(p[i]>>(i-1)&1 for i in range(1,len(p))):
                    continue
                counts['mixed'] += 1
                yield ds, str(row['id']), tuple(order), p
        print(ds, dict(counts), sha.hexdigest())

def cloud():
    root = f'https://raw.githubusercontent.com/hollyli-dq/po_inference_agent/{BP}/'
    def read(path):
        r = requests.get(root+path, timeout=30)
        r.raise_for_status()
        return r.json()
    for name,entry in read('simulation_workspace/best_posets.json').items():
        exp = PurePosixPath(entry['exp_dir']).name
        assert exp.startswith('exp_') and name.replace('_','').isalnum()
        edges = read(f'data/cloud_iac_dataset/ground_truth/{name}.json')['edges']
        a = read(f'simulation_workspace/HPO_scenarios/{exp}/summary.json')
        ids = a['scenario']['task_ids']
        if name != a['scenario_name'] or set(ids) != {z for pair in edges for z in pair}:
            print('EXCLUDED',name,exp,a['scenario_name'])
            continue
        p = tuple(sum(1<<ids.index(x) for x,y in edges if y==v) for v in ids)
        yield name, exp, ids, p, a['posterior']['avg_H']

if __name__=='__main__':
    data = list(tasks())
    print(Counter(len(p) for _,_,_,p in data))
    print('templates',len(set((tuple(sorted(v)),tuple(sorted((v[x],v[y]) for y,t in enumerate(p) for x in range(y) if t>>x&1))) for d,i,v,p in data)))
    for n,e,v,p,a in cloud():
        print(n,e,len(v))

