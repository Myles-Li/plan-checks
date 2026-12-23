"""Obtain the exact upstream style if needed, then build the preprint."""
import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import subprocess
import sys

from build import STYLE_SHA, STYLE_URL, verify_style

HERE = Path(__file__).resolve().parent


def get_style():
    path = HERE / 'jmlr2e.sty'
    if not path.exists() and not path.is_symlink():
        with urlopen(STYLE_URL, timeout=45) as response:
            data = response.read(1024 * 1024)
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit('Unexpected upstream style. Nothing saved.')
        with path.open('xb') as target:
            target.write(data)
    verify_style(HERE)
    print('Verified official JMLR style', STYLE_SHA, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--style-only', action='store_true', help='Fetch and verify the style without compiling')
    args = parser.parse_args()
    get_style()
    if not args.style_only:
        subprocess.run([sys.executable, '-B', 'build.py'], cwd=HERE, check=True)
