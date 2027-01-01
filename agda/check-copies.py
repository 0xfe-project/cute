import difflib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).parent
RULES = ["Contexts", "Places", "Functions", "Pairs", "Paths", "Universes"]
RELATION = [
    ("Kernel/Worlds.agda", "-- What a variable of the kernel stands for", "moved-twice :"),
    ("Kernel/Meanings.agda", "-- What a definition stands for", "-- What is under a binder"),
    ("Kernel/Meanings.agda", "module _ (means : Definitions) where", "  -- Only what is built"),
]
WHOLE = "Kernel/WholeMeanings.agda"

failed = False


def compare(one, other, first, second):
    global failed
    if first == second:
        return
    failed = True
    print(f"{one} is not the same as {other}:")
    print("\n".join(difflib.unified_diff(second.splitlines(), first.splitlines(), other, one, lineterm="", n=1)))


for name in RULES:
    rules = (ROOT / "Syntax" / f"{name}.agda").read_text()
    compare(f"Fragment/{name}.agda", f"Syntax/{name}.agda", (ROOT / "Fragment" / f"{name}.agda").read_text(), re.sub(r"\bSyntax\.(?=\w)", "Fragment.", rules))

whole = (ROOT / WHOLE).read_text()
for file, start, end in RELATION:
    text = (ROOT / file).read_text()
    if start not in text or end not in text[text.index(start):]:
        sys.exit(f"{file} has no part from '{start}' to '{end}', so nothing was compared.")
    part = text[text.index(start):text.index(end, text.index(start))].rstrip()
    if part not in whole:
        at = whole.find(start)
        compare(WHOLE, file, whole[at:at + len(part)] if at >= 0 else "", part)

if failed:
    sys.exit(1)
print(f"The {len(RULES)} files of rules in Fragment/ are the same as in Syntax/, and {WHOLE} has the same relation as Kernel/Meanings.agda.")
