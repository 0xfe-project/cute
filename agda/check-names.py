import re
import sys
from pathlib import Path

ROOT = Path(__file__).parent


def postulates(path):
    names, block, first = [], None, None
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if re.match(r"\s*postulate\s*$", line):
            block, first = indent, None
        elif block is not None and indent <= block:
            block = None
        elif block is not None:
            first = first or indent
            name = re.match(r"\s*(\S+)\s+:\s", line)
            if indent == first and name:
                names.append(name[1])
    return names


def plain(name):
    return name.replace("ᴹ", "")


syntax = [name for path in sorted((ROOT / "Syntax").glob("*.agda")) for name in postulates(path)]
rules = postulates(ROOT / "Induction.agda")
model = {
    plain(name)
    for path in (ROOT / "Model").glob("*.agda")
    for name in re.findall(r"(\S*ᴹ\S*)\s+:\s", path.read_text())
}
equations = {
    name[:-1]
    for path in (ROOT / "Valued").glob("*.agda")
    for name in re.findall(r"^ *(\S+ᵛ)\s+:\s", path.read_text(), re.M)
}
computed = [name for name in syntax if name not in model and re.match(r"(transp|comp)-", name)]
missing = [name for name in syntax if name not in model and name not in computed]
unproved = [name for name in computed if name not in equations]
allowed = {Path("Equality.agda"), Path("Induction.agda")}
elsewhere = [
    str(path.relative_to(ROOT))
    for path in ROOT.rglob("*.agda")
    if "_build" not in path.parts
    and path.relative_to(ROOT) not in allowed
    and path.parent != ROOT / "Syntax"
    and re.search(r"\bpostulate\b", path.read_text())
]

if not syntax or not rules:
    sys.exit("No postulates were found, so nothing was compared.")
if missing:
    print("In Syntax/ but not in the model:", ", ".join(missing))
if unproved:
    print("In Syntax/ without an equation in Valued/:", ", ".join(unproved))
if elsewhere:
    print("Postulates in other files:", ", ".join(elsewhere))
if missing or unproved or elsewhere:
    sys.exit(1)
print(f"Of the {len(syntax)} names of the syntax, {len(syntax) - len(computed)} are in the model and {len(computed)} are proved as equations in Valued/: {', '.join(computed)}.")
