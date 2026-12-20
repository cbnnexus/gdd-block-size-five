"""Optional source audit. Arguments are the journal PDF and arXiv v2 HTML."""
from itertools import product
from pathlib import Path
import re
import sys
import fitz  # PyMuPDF
from verify import FIXED, LINES, HERE, exceptions, need, pinned, read_manifest

def parse(lines):
    def side(s, label):
        s = s.replace(" ","")
        need(re.fullmatch(label+r"(?:=[0-9]+|∈\{[0-9]+(?:,[0-9]+)*\})",s), s)
        return list(map(int,re.findall("[0-9]+",s)))
    return [(side(g,"g"),side(u,"u")) for g,u in lines]

def journal(data):
    pinned(data,"bcbb52653959c944d3c5bcaf17d33e3b0239b60586d173afa37f454e6c506076")
    pdf = fitz.open(stream=data,filetype="pdf")
    header = pdf[1].get_text().rsplit("Theorem 1.2",1)[1]
    need("except possibly" in header, "missing qualification")
    spans = [s for b in pdf[1].get_text("dict")["blocks"]
             for l in b.get("lines",[]) for s in l["spans"]]
    start = max(i for i,s in enumerate(spans) if s["text"] == "types")
    digits = [s for s in spans[start:] if s["text"].isdigit()]
    need(len(digits) == 8,"fixed cases")
    fixed = []
    for g,u in zip(digits[::2],digits[1::2]):
        need(g["origin"][1] > u["origin"][1] and g["size"] > u["size"],"superscript")
        fixed.append((int(g["text"]),int(u["text"])))
    lines = pdf[2].get_text().splitlines()[2:]
    stop = lines.index("2")
    need(lines[stop+1].startswith("GDDs with block size"),"section 2")
    return fixed,parse(s.rstrip(";.").split(" and ") for s in lines[:stop])

def arxiv(data):
    text = data.decode("utf8").split('id="S1.Thmtheorem2"',1)[1].split("</section>",1)[0]
    need("except possibly" in text,"missing qualification")
    tags = re.findall(r'alttext="([^"]+)"',text)
    need(tags[:3] == ["5",r"\mathrm{GDD}","g^{u}"] and len(tags)==21,"math tags")
    fixed = [tuple(map(int,re.fullmatch(r"(\d+)\^\{(\d+)\}",s).groups())) for s in tags[3:7]]
    expr = [s.replace(r"\in","∈").replace("\\","") for s in tags[7:]]
    return fixed,parse(zip(expr[::2],expr[1::2]))

def main(pdf,html):
    fixed,lines = journal(Path(pdf).read_bytes())
    need((fixed,lines)==arxiv(Path(html).read_bytes()), "journal vs arXiv")
    need(len(fixed)==4 and set(fixed)==FIXED and lines==LINES, "Python transcription")
    keys = exceptions(lines)
    rows = (HERE/"manifest.tsv").read_text("ascii").splitlines()[1:]
    need(keys == read_manifest(rows).keys(),"manifest")
    lean = (HERE/"Spectrum.lean").read_text("utf8")
    def pairs(src):
        return [(int(g),int(u)) for g,u in re.findall(r"\((\d+),(\d+)\)",src)]
    need(pairs(lean.split("def keys :",1)[1].split("def known :",1)[0])==sorted(keys),"Lean keys")
    need(pairs(lean.split("def known :",1)[1].split("def Forbes",1)[0])==fixed,"Lean fixed")
    rect = re.findall(r"rectangle \[([\d,]+)\] \[([\d,]+)\]",lean)
    need([(list(map(int,g.split(","))),list(map(int,u.split(",")))) for g,u in rect]==lines,
         "Lean possible")
    print("Fixed",fixed)
    print("Possible",sorted(k for a,b in lines for k in product(a,b)))
    print("PASS  journal, arXiv, Python, manifest and Lean list checks")

if __name__ == "__main__":
    main(*sys.argv[1:])
