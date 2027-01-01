import re
import sys
from pathlib import Path

ROOT = Path(__file__).parent
SORTS = {"Con", "Sub", "Ty", "Tm", "Int"}
OTHER_NAMES = {"_[_]_": "[]t", "_,_[_]": ","}


def statements(path):
    found, block, first, name = {}, None, None, None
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
            declared = re.match(r"\s*(\S+(?: \S+)*?)\s+:\s(.*)", line)
            if indent == first and declared:
                names = declared[1].split()
                for name in names:
                    found[name] = declared[2]
            elif name:
                found[name] += " " + line.strip()
    return found


def is_operation(statement):
    depth, start = 0, 0
    for at, letter in enumerate(statement):
        depth += {"(": 1, "{": 1, ")": -1, "}": -1}.get(letter, 0)
        if letter == "→" and depth == 0:
            start = at + 1
    result = statement[start:]
    return result.split()[0] in SORTS and " ≡ " not in result


def plain(name):
    return name.replace("ᴹ", "")


def fields(folder):
    return {
        plain(name)
        for path in folder.glob("*.agda")
        for names in re.findall(r"^ *(?:field )?((?:\S*ᴹ\S* +)+): ", path.read_text(), re.M)
        for name in names.split()
    }


def unfollowed(rules, induction):
    followed = {name.removeprefix("every-") for name in statements(induction)}
    return [
        name
        for name, statement in rules.items()
        if name not in SORTS and is_operation(statement) and OTHER_NAMES.get(name, name.replace("_", "")) not in followed
    ]


def rules_in(folder):
    return {name: statement for path in sorted(folder.glob("*.agda")) if path.name != "Induction.agda" for name, statement in statements(path).items()}


syntax = rules_in(ROOT / "Syntax")
smaller = rules_in(ROOT / "Fragment")
model, smaller_model = fields(ROOT / "Model"), fields(ROOT / "Fragment/Model")
equations = {
    name[:-1]
    for path in (ROOT / "Valued").glob("*.agda")
    for name in re.findall(r"^ *(\S+ᵛ)\s+:\s", path.read_text(), re.M)
}
computed = [name for name in syntax if name not in model and re.match(r"(transp|comp)-", name)]
missing = [name for name in syntax if name not in model and name not in computed]
unproved = [name for name in computed if name not in equations]
smaller_missing = [name for name in smaller if name not in smaller_model]
allowed = {Path("Equality.agda"), Path("Induction.agda"), Path("Fragment/Induction.agda")} | {
    Path("Fragment") / f"{name}.agda" for name in ["Contexts", "Places", "Functions", "Pairs", "Paths", "Universes"]
}
elsewhere = [
    str(path.relative_to(ROOT))
    for path in ROOT.rglob("*.agda")
    if "_build" not in path.parts
    and path.relative_to(ROOT) not in allowed
    and path.parent != ROOT / "Syntax"
    and re.search(r"\bpostulate\b", path.read_text())
]
problems = {
    "In Syntax/ but not in Model/": missing,
    "In Syntax/ without an equation in Valued/": unproved,
    "In Syntax/ but not followed by Induction.agda": unfollowed(syntax, ROOT / "Induction.agda"),
    "In the rules of Fragment/ but not in Fragment/Model/": smaller_missing,
    "In the rules of Fragment/ but not followed by Fragment/Induction.agda": unfollowed(smaller, ROOT / "Fragment/Induction.agda"),
    "Postulates in other files": elsewhere,
}

if not syntax or not smaller:
    sys.exit("No postulates were found, so nothing was compared.")
for problem, names in problems.items():
    if names:
        print(f"{problem}: {', '.join(names)}")
if any(problems.values()):
    sys.exit(1)
print(f"Of the {len(syntax)} names of the syntax, {len(syntax) - len(computed)} are in the model and {len(computed)} are proved as equations in Valued/: {', '.join(computed)}.")
print(f"All {len(smaller)} names of the smaller language are in its model, without exception.")
