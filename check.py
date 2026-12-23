"""Launch checked subprocesses from the directory containing this file."""
import argparse
import ast
import hashlib
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
    raise SystemExit('Enable Python assertions before running the checks.')


def call(script,expect=()):
    print('Running',script,flush=True)
    lines = subprocess.check_output([sys.executable,'-B','-X','utf8',script+'.py'],
                                    encoding='utf8').splitlines()
    for wanted in expect:
        assert wanted in lines,(script,wanted,lines[-5:])
    print('\n'.join(lines),flush=True)
    return lines


def metadata():
    rows = call('bench',[
        'mixed count n h 1547 5784 4035','middle 1498 4088 8576 1547 20763 5784 1129',
        'distance 1547 4035 8576 3283 24297 10834 1547','insert 1547 4035 5452 5452 13674 13674 1013',
        'distance 1546 4036 8070 3094 22376 10128 1471','lanes count n h 100 2400 600'])
    matches = [x for x in rows if ' exp_' in x and not x.startswith('EXCLUDED')]
    assert len(matches)==10 and sum(x.startswith('EXCLUDED') for x in rows)==1
    assert [sum(' True True ' in x for x in matches if ' '+v+' ' in x) for v in ('0.333','0.5')]==[4,2]
    assert any('exp_101' in x and '0.333 5 5 False False' in x for x in matches)
    c = call('fixed')
    assert ast.literal_eval(c[-1].split('cumulative ')[1])==dict(count=1547,exact=1520,levels=4065,q=8576,work=21886)
    a = call('agents')
    def results(tag):
        return [ast.literal_eval(x.split(tag+' ')[1]) for x in a if x.startswith(tag+' ')]
    for label,expected in [('feasible',394),('shortest-feasible',459),('certificate',470),('reference',523)]:
        assert results(f"17 ('{label}', 'named')")[0]['hit']==expected
    u,v = results("17 ('certificate', 'named')")
    assert (u['total'],u['unsafe'],u['accepted'],u['q'],u['safe_hit'],u['repair_q'])==(1547,985,403,4185,1271,8326)
    assert v['hit']==852
    assert results("17 ('certificate', 'prior')")[0]['hit']==514
    assert results("17 ('certificate', 'opaque')")[0]['hit']==418
    assert results("17 training")[0]['q']==26170
    assert not any(x.startswith('no training') for x in a)


def paper():
    import re
    import shutil
    import tempfile
    from pypdf import PdfReader
    from check_pdf import inspect

    tex = Path('paper.tex').read_text(encoding='utf-8')
    urls = set(re.findall(r'\\href\{(https://[^}]+)\}',tex))
    assert len(urls)==23 and tex.count(r'\bibitem[')==18
    assert tex.count(r'\section{')==20 and tex.count(r'\label{thm:')==9

    def contents(path):
        pdf = PdfReader(path)
        assert len(pdf.pages)==20 and not pdf.metadata.author
        assert pdf.metadata.title=='Learning shortest parallel plans from batched serial trials'
        pages = [page.extract_text() for page in pdf.pages]
        text = ' '.join(pages)
        assert 'Anonymous' not in text and '??' not in text
        assert not any(0x4e00<=ord(x)<=0x9fff for x in text)
        assert all(x in text for x in ('87,382','4,185','8,326','ICST','Hoeffding','Codex'))
        seen = set()
        targets = set()
        dest = pdf.named_destinations
        for page in pdf.pages:
            for item in page.get('/Annots',[]):
                action = item.get_object()['/A']
                if action['/S']=='/URI':
                    seen.add(action['/URI'])
                else:
                    assert action['/S']=='/GoTo'
                    key = action['/D']
                    targets.add(key)
                    assert 0<=pdf.get_destination_page_number(dest[key])<len(pages)
        assert seen==urls
        assert {k for k in targets if k.startswith('cite.')}=={'cite.'+k for k in re.findall(r'\\bibitem\[.*?\]\{([^}]+)\}',tex)}
        assert all('theorem.'+str(i) in dest for i in range(1,10))
        print(len(pages),'pages,',len(seen),'external URLs,',len(targets),'internal destinations linked')
        return pages

    original = contents(root/'paper.pdf')
    with tempfile.TemporaryDirectory(prefix='plan-checks-') as work:
        folder = Path(work)
        for name in ('build.py','typeset.py','paper.tex','jmlr2e.sty'):
            if (root/name).is_file():
                shutil.copy2(root/name,folder/name)
        subprocess.run([sys.executable,'-B','typeset.py'],cwd=folder,check=True)
        count, fonts, errors = inspect(folder/'paper.pdf')
        print(count,'pages,',fonts,'fonts, issues:',errors)
        assert not errors
        assert contents(folder/'paper.pdf')==original, 'Rebuilt page text differs from the released PDF'
    print('Rebuilt text, metadata, fonts, bounds, page numbers and links passed')


def integrity():
    for line in Path('SHA256SUMS').read_text().splitlines():
        h,filename = line.split('  ',1)
        assert hashlib.sha256(Path(filename).read_bytes()).hexdigest()==h,filename
    print('Packaged file hashes passed')


if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('kind',choices=['offline','metadata','timing','paper','integrity'])
    kind = p.parse_args().kind
    if kind=='offline':
        call('plans')
        call('test',['posets, certificates 6 4824 0','posets, certificates 5 357 465885'])
        call('audit',['promised audits 31217','stretch checks 864'])
        call('monotone',['earliest-plan decisions 4 119700'])
        call('capped',['interval merge checks 12000','paired lower-family checks 512'])
        call('feedback',['earliest-name DAGs 33866'])
    elif kind=='metadata':
        metadata()
    elif kind=='timing':
        call('latency')
    elif kind=='paper':
        paper()
    else:
        integrity()
    print('PASS',kind)

