# Rebuild the preprint

The 20-page paper is an independent preprint. The [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) is used in preprint mode. This use does not imply submission, acceptance or endorsement.

## Check the released copy

Use Python 3.11 or newer and Tectonic on PATH. The tested versions are Python 3.13.7 and Tectonic 0.17.0. For this document alone, pypdf 6.21.4 and pdfplumber 0.11.9 and their dependencies suffice. From the release root run

~~~sh
python -B check.py integrity
python -m pip install pypdf==6.21.4 pdfplumber==0.11.9
python -B check_pdf.py
python -B check.py paper
~~~

The last command builds in a fresh directory and compares page text, metadata and links with the distributed PDF. It leaves that PDF intact. It needs network access on the first run unless the style and TeX resources are already available.

## Edit and build

The main source is [paper.tex](paper.tex). Run the following in the same directory.

~~~sh
python -B typeset.py --style-only
python -B build.py
python -B check_pdf.py
~~~

The first line downloads and verifies the unmodified [official style](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) only if missing. You can also save it manually as jmlr2e.sty alongside paper.tex. Preserve LF line endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The upstream file retains its own notices and is excluded from this distribution. The [MIT style notice](STYLE-LICENSE) covers the starter and the two template helpers. The project pins a default SOURCE_DATE_EPOCH of 1798018879 in build.py to make the release timestamp reproducible.

The original command `python -B typeset.py` combines the first two steps. It now builds from LaTeX. The historical plain text is provided for comparison. After a first build, use `python -B build.py --cached` for a local style and populated Tectonic cache. For a separate output use `python -B build.py --output revised.pdf` and `python -B check_pdf.py revised.pdf`. The checks for the release assume its exact content. For a modified draft inspect the compiler messages and render every page, especially wide equations, proof endings, tables and references. Byte equality across platforms is not assumed.
