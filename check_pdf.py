"""PDF checks for the AI4Math preprint layout. Always inspect a visual rendering as well."""
import argparse, re
from pathlib import Path
from pypdf import PdfReader
import pdfplumber

def inspect(path):
    errors = []
    pdf = PdfReader(path)
    meta = pdf.metadata or {}
    if str(meta.get("/Author", "")).strip():
        errors.append("PDF Author field is populated")
    if not str(meta.get("/Title", "")).strip():
        errors.append("Missing PDF title")
    xmp = pdf.xmp_metadata
    if xmp and any(str(a).strip() for a in (xmp.dc_creator or [])):
        errors.append("XMP creator field is populated")
    if not pdf.pages:
        errors.append("No pages")
    seen = set()
    for i,page in enumerate(pdf.pages,1):
        if abs(float(page.mediabox.width)-612)>0.6 or abs(float(page.mediabox.height)-792)>0.6:
            errors.append(f"Page {i} is not US Letter")
        fonts=page["/Resources"].get_object().get("/Font")
        for font in (fonts.get_object().values() if fonts else []):
            item=font.get_object()
            for ref in item.get("/DescendantFonts", [font]):
                f=ref.get_object()
                name=str(f.get("/BaseFont", "unknown"))
                if name in seen:
                    continue
                seen.add(name)
                desc=f.get("/FontDescriptor")
                if not desc or not any(k in desc.get_object() for k in ("/FontFile", "/FontFile2", "/FontFile3")):
                    errors.append(f"Check font embedding on page {i}: {name}")
    with pdfplumber.open(path) as book:
        for i,page in enumerate(book.pages,1):
            chars=[c for c in page.chars if c["text"].strip()]
            text=page.extract_text() or ""
            if i==1 and re.search(r"(?im)^\s*(anonymous(?: authors?)?|author name|tbd)\s*$",text):
                errors.append("Possible author placeholder on first page")
            if "TODO" in text or "\ufffd" in text:
                errors.append(f"Placeholder or replacement character on page {i}")
            if not any(66<c["top"]<708 for c in chars):
                errors.append(f"Check for an empty page at {i}")
            out=[c for c in chars if c["x0"]<87 or c["x1"]>525 or c["top"]<24 or c["bottom"]>770]
            if out:
                errors.append(f"Page {i}: {len(out)} glyph(s) outside the layout, first near y={out[0]['top']:.1f}")
            if "".join(c["text"] for c in chars if c["top"]>710 and 270<c["x0"]<342)!=str(i):
                errors.append(f"Check centered folio on page {i}")
            page.close()
    return len(pdf.pages),len(seen),errors

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pdf", nargs="?", type=Path, default=Path(__file__).with_name("paper.pdf"))
    count,fonts,issues=inspect(ap.parse_args().pdf)
    for error in issues:
        print("CHECK",error)
    print(f"{count} pages, {fonts} direct resource fonts, {len(issues)} flags. Inspect the rendered pages as well.")
    raise SystemExit(int(bool(issues)))
