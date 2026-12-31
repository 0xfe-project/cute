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
missing = [name for name in syntax if name not in model]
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
if elsewhere:
    print("Postulates in other files:", ", ".join(elsewhere))
if missing or elsewhere:
    sys.exit(1)
print(f"All {len(syntax)} names of the syntax are in the model.")
