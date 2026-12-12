"""Compare the review documents and row lists with the selected manuscript."""
from pathlib import Path
from hashlib import sha256
import re

here = Path(__file__).resolve().parent
paper = here.parent / "论文全文" / "七点与八点球面完全单调能量的全局实现与几何分类.md"
def read(path):
    return path.read_text(encoding="utf-8-sig")

def require(ok, label):
    if not ok:
        raise SystemExit("Review needed: " + label)

require(sha256(paper.read_bytes()).hexdigest() ==
        "2219c68ccddb57f138fa91d98717f4c98a1315e19fe01760e43b64f4ecca4e67",
        "manuscript changed")
# The recorded digests cover all definitions used by the public propositions.
# Normalize CRLF/LF and the optional UTF-8 BOM. The proof files may evolve separately.
for name, digest in {
    "SphereSpace.lean": "a20744c7e4c6166bd959fd6909b6a170c25e98cc2260d219eda468968ab7235e",
    "SphereStatements.lean": "655cc2adce21aa46106db0618ce838d8267df0b63cc34d2a3afd7aed0f23abfb",
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lake-manifest.json": "757a2e293e78d0b657a08066e9c327e242cfc6ad6d1cfb5239aaae32e5059dd3",
}.items():
    require(sha256(read(here / name).encode("utf-8")).hexdigest() == digest,
            name + " changed since semantic review")
print("Public sources and dependency versions match the reviewed version.")
text = read(paper)
space = read(here / "SphereSpace.lean")
src = read(here / "SphereStatements.lean")
assembly = read(here / "SphereAssembly.lean")
table = text.split("**定理 1.1　",1)[1].split("**定理 1.2　",1)[0]
rows = []
for line in table.splitlines():
    if not line.startswith(("| 7 |", "| 8 |")):
        continue
    n, g, sizes, d = [x.strip() for x in line.split("|")[1:5]]
    g = re.sub("[^0-9A-Za-z]", "", g)
    counts = [1]*7 if sizes == "七个单点" else list(map(int, re.findall("[0-9]+", sizes)))
    require(sum(counts) == int(n), line)
    rows.append((n, g, str(counts).replace(" ", ""), d))

require(len(rows) == 11, "row count")
ln = re.findall(r"(?m)^  Row (\d+) (\w+) (\[[0-9,]+\]) (\d+)", src)
require(ln == rows, "Theorem11")
occs = re.findall(r"Occurs ([78]) (\w+) (\[[0-9,]+\])", src)
require(occs == [a[:3] for a in rows], "AllOccur")
for n, name in [("7", "Seven"), ("8", "Eight")]:
    part = src.split("def "+name+" ",1)[1].split("\n\n",1)[0]
    require(re.findall(r"HasType X (\w+) (\[[0-9,]+\])",part) ==
            [(g,s) for m,g,s,_ in rows if n==m], name)
print("11 manuscript rows agree with Row, Occurs, Seven and Eight.")
# Compare the entire list of candidate types before exclusions (Theorem 6.8).
candidate_table = text.split("**定理 6.8**",1)[1].split("**证明",1)[0]
candidates = []
for line in candidate_table.splitlines():
    if not line.startswith(("| 7 |", "| 8 |")):
        continue
    n,g,sizes,_ = [x.strip() for x in line.split("|")[1:5]]
    g = re.sub("[^0-9A-Za-z]", "", g)
    sizes_list = []
    for term in sizes.strip("$").split("+"):
        a,_,power = term.partition("^")
        sizes_list.extend([int(a)] * int(power or "1"))
    require(sum(sizes_list) == int(n), line)
    candidates.append((n,g,str(sizes_list).replace(" ", "")))
part = src.split("def Candidates : Prop :=",1)[1].split("\n\n",1)[0]
seven,eight = part.split("∀ X : Points 8")
extra = [(n,g,s) for n,t in [("7",seven),("8",eight)]
         for g,s in re.findall(r"HasType X (\w+) (\[[0-9,]+\])", t)]
require("Seven X" in seven and "Eight X" in eight and "Trivial X" in eight, "Candidates")
extra.append(("8","C1","[1,1,1,1,1,1,1,1]"))
require(len(candidates) == 16 and sorted(candidates) == sorted(occs+extra), "Theorem 6.8")
print("All 7 + 9 candidate types agree with the manuscript.")
index = read(here / "05-全文命题索引.md")
entries = [(m[1],m[2],str(i)) for i,l in enumerate(text.splitlines(),1)
           if (m:=re.match(r"^\*\*(定理|命题|推论|引理) ([\dA-D]+\.\d+)",l))]
require(entries == re.findall(r"(?m)^\|\[(定理|命题|推论|引理) ([\dA-D]+\.\d+)\].*?#L(\d+)", index),
        "numbered results or line numbers")
print(len(entries), "numbered statements indexed.")
count = 0
for name in ["02-主定理逐句对照.md", "03-关键命题及组合.md"]:
    doc = read(here / name)
    for block in re.findall(r"```lean\n(.*?)\n```",doc,re.S):
        require(block in src or block in space or block in assembly, name + " " + block[:50])
        count += 1
print(count, "Lean excerpts agree with the sources.")
print("These checks concern text and row data only.")
