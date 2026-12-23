"""Compile an English preprint with the pinned official JMLR style and Tectonic."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

STYLE_SHA = "a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3"
STYLE_REV = "f413f638b407af76074813f8f88a82a7a5a81e9d"
STYLE_URL = f"https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/{STYLE_REV}/jmlr2e.sty"

def verify_style(folder):
    path = folder / "jmlr2e.sty"
    if not path.is_file():
        raise SystemExit(f"Missing official style. Obtain {STYLE_URL} and save it beside the .tex file.")
    if hashlib.sha256(path.read_bytes()).hexdigest() != STYLE_SHA:
        raise SystemExit("Official style differs from the pinned file. Check the version and LF line endings.")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path, nargs="?", default=Path(__file__).with_name("paper.tex"))
    p.add_argument("--output", type=Path)
    p.add_argument("--cached", action="store_true", help="Allow only already cached TeX resources")
    a = p.parse_args()
    src = a.source.resolve(strict=True)
    out = (a.output or src.with_suffix(".pdf")).absolute()
    if src.suffix != ".tex" or out.suffix.lower() != ".pdf" or out.is_symlink():
        p.error("Use a .tex input and a regular .pdf output.")
    verify_style(src.parent)
    body = src.read_text(encoding="utf-8")
    if "TODO" in body:
        p.error("Complete the draft before building.")
    code = re.sub(r"(?<!\\)%[^\n]*", "", body)
    if r"\usepackage[preprint]{jmlr2e}" not in code or r"\author{}" not in code:
        p.error("Keep the official preprint option and the empty author declaration.")
    if re.search(r"\\(?:jmlrheading|editor)\b|\\author\s*\{\s*[^}\s]",code):
        p.error("Check the title block for journal or author fields.")
    tex = shutil.which("tectonic")
    if not tex:
        p.error("Install Tectonic and put it on PATH.")
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".jmlr-",dir=out.parent) as temp, \
            tempfile.TemporaryDirectory(prefix="jmlr-font-") as font_tmp:
        cmd = [tex,"--untrusted","--outdir",temp]
        if a.cached:
            cmd.append("--only-cached")
        env = os.environ.copy()
        env.setdefault("SOURCE_DATE_EPOCH","1798018879")
        if os.name == "nt" and "FONTCONFIG_FILE" not in env:
            # A process-local Windows font configuration. The cache expires with this build.
            import xml.sax.saxutils as xml
            fonts = Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"
            conf = Path(font_tmp)/"fonts.conf"
            conf.write_text("<fontconfig><dir>"+xml.escape(fonts.as_posix())+"</dir><cachedir>"
                            +xml.escape(Path(font_tmp).as_posix())+"</cachedir></fontconfig>",encoding="utf-8")
            env["FONTCONFIG_FILE"] = str(conf)
        z = subprocess.run(cmd+[src.name], cwd=src.parent, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        print(z.stdout)
        fatal = r"Overfull \\[hv]box|undefined (?:references|citations)|(?:Citation|Reference).*undefined|multiply defined|Missing character:|Font shape .*undefined"
        if z.returncode or re.search(fatal,z.stdout,re.I):
            raise SystemExit("Resolve the build diagnostics. No PDF was replaced.")
        pdf = Path(temp)/(src.stem+".pdf")
        if not pdf.is_file() or not pdf.read_bytes().startswith(b"%PDF-"):
            raise SystemExit("No valid output.")
        os.replace(pdf,out)
    print("Official JMLR style", STYLE_REV)
    print(out,hashlib.sha256(out.read_bytes()).hexdigest())

if __name__ == "__main__":
    main()
