import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

from running import Translation

HERE = Path(__file__).parent
KERNEL = HERE.parent.parent / "src/cute/kernel"
TRANSLATED = {"interval": "Interval", "level": "Level"}
RUNNING = {
    "syntax": ("Syntax", ["Level"]),
    "value": ("Value", ["Interval", "Level", "Syntax"]),
    "equivalence": ("Equivalence", ["Syntax"]),
    "eval": ("Eval", ["Equivalence", "Interval", "Level", "Syntax", "Value"]),
    "conversion": ("Conversion", ["Eval", "Interval", "Level", "Syntax", "Value"]),
    "check": ("Check", ["Conversion", "Equivalence", "Eval", "Interval", "Level", "Syntax", "Value"]),
}
LEFT_OUT = {"instanceEqualityLevel", "instanceDebugLevel", "Mistake", "Refusal", "Result"}
NOT_STRUCTURAL = {"occurs", "intervalOf", "accelerate-domains", "shapeOf", "folded", "unfoldingsOf", "convertRigid"}
ABORTING = {"settledLevel"}
RENAMED = {"variable": "level-variable"}
ORDERINGS = {"LT": "less", "EQ": "equal", "GT": "greater"}


def closing(text, start):
    depth = 0
    for at in range(start, len(text)):
        depth += text[at] in "([{"
        depth -= text[at] in ")]}"
        if depth == 0:
            return at
    sys.exit(f"a bracket stays open: {text}")


def parts(text):
    found, depth, last = [], 0, 0
    for at, sign in enumerate(text):
        depth += sign in "([{"
        depth -= sign in ")]}"
        if sign == "," and depth == 0:
            found.append(text[last:at])
            last = at + 1
    return [*found, text[last:]]


def bracketed(text, pair):
    at = re.search(r"[(\[]", text)
    if not at:
        return text
    start = at.start()
    end = closing(text, start)
    inside = [bracketed(part.strip(), pair) for part in parts(text[start + 1:end])]
    if text[start] == "(":
        shown = f"({pair.join(inside)})"
    elif inside == [""]:
        shown = "[]"
    else:
        shown = "(" + " ∷ ".join([*inside, "[]"]) + ")"
    return text[:start] + shown + bracketed(text[end + 1:], pair)


def expression(text, pair=" , "):
    for before, after in RENAMED.items():
        text = re.sub(rf"\b{before}\b", after, text)
    text = re.sub(r"^( *)(\\(?:\w+ )*\([^:\n]*?\) -> .*)$", r"\1(\2)", text, flags=re.M)
    text = re.sub(r"^( +\w+ : )(.*)$", lambda found: found[1] + expression(found[2], " × "), text, flags=re.M)
    text = bracketed(text, pair)
    text = re.sub(r"\\(.*?) -> ", r"λ \1 → ", text)
    text = re.sub(r"\bList\.(\w+)", r"list-\1", text)
    return text.replace("->", "→").replace("::", "∷")


def clause(text):
    matched = re.fullmatch(r"(.*) = case (.*) of\n(.*)", text, re.S)
    if not matched:
        return expression(text)
    ways = dict(re.fullmatch(r"(\w+) -> (.*)", way.strip(), re.S).groups() for way in re.split(r"\n(?=  \S)", matched[3]))
    if not {*ORDERINGS} & {*ways}:
        sys.exit(f"only a case on LT, EQ and GT can be translated: {text}")
    rest = next((name for name in ways if name not in ORDERINGS), None)
    shown = [f"{expression(matched[1])} = case {expression(matched[2])}"]
    for ordering, word in ORDERINGS.items():
        meaning = ways[ordering] if ordering in ways else re.sub(rf"\b{rest}\b", ordering, ways[rest])
        shown.append(f"  {word} {expression(meaning)}")
    return "\n".join(shown)


def equations(text):
    return "\n".join(clause(each) for each in re.split(r"\n(?=\S)", text))


def with_named_parts(text):
    lines, name = [], ""
    for line in text.split("\n"):
        name = re.match(r"\w+", line)[0] if re.match(r"\w+", line) else name
        lines.append(f"  module {name}-parts where" if line == "  where" else line)
    return "\n".join(lines)


def words(text):
    found, at = [], 0
    while at < len(text):
        if text[at] == " ":
            at += 1
            continue
        end = closing(text, at) + 1 if text[at] == "(" else (text + " ").index(" ", at)
        found.append(text[at:end])
        at = end
    return found


def data(text):
    made, *derived = re.split(r"\n  deriving ", text.removeprefix("data "))
    name, ways = made.split(" = ", 1)
    ways = [words(way) for way in ways.split(" | ")]
    lines = [f"data {name} : Set where"]
    for constructor, *arguments in ways:
        lines.append(f"  {constructor} : " + " → ".join([*(expression(a, " × ") for a in arguments), name]))
    if derived and "Equality" in derived[0]:
        lines += compared(name, ways)
    return "\n".join(lines)


def compared(name, ways):
    if len(ways) != 1:
        sys.exit(f"only types with one constructor can be compared: {name}")
    constructor, *arguments = ways[0]
    left, right = ([f"{side}{n}" for n in range(len(arguments))] for side in "xy")
    equal = " && ".join(f"({x} == {y})" for x, y in zip(left, right))
    steps = [
        f"cong (λ z → {constructor} {' '.join([*right[:n], 'z', *left[n + 1:]])}) (same {left[n]} {right[n]} e{n})"
        for n in range(len(arguments))
    ]
    proof = steps[-1]
    for step in reversed(steps[:-1]):
        proof = f"trans ({step}) ({proof})"
    for n in reversed(range(len(arguments) - 1)):
        rest = f"r{n}" if n + 1 < len(arguments) - 1 else f"e{n + 1}"
        given = "e" if n == 0 else f"r{n - 1}"
        proof = f"and-both {{{left[n]} == {right[n]}}} {given} λ e{n} {rest} → {proof}"
    shape = f"({constructor} {' '.join(left)}) ({constructor} {' '.join(right)})"
    return [
        "",
        "instance",
        f"  eq-{name} : Eq {name}",
        f"  eq-{name} = record {{ _==_ = equal ; same = equal-same }}",
        "    where",
        f"    equal : {name} → {name} → Bool",
        f"    equal {shape} = {equal}",
        f"    equal-same : (x y : {name}) → equal x y ≡ True → x ≡ y",
        f"    equal-same {shape} e = {proof}",
    ]


def declaration(text):
    if text.startswith("type "):
        name, meaning = text.removeprefix("type ").split(" = ", 1)
        return f"{name} : Set\n{name} = {expression(meaning, ' × ')}"
    if text.startswith("data "):
        return data(text)
    signature, *rest = text.split("\n", 1)
    if re.match(r"\w+(, \w+)* : ", signature):
        names, meaning = signature.split(" : ", 1)
        signature = f"{names.replace(',', '')} : {meaning}"
        return "\n".join([expression(signature, " × "), *map(equations, rest)])
    return equations(text)


def translated(source, name):
    header, *blocks = re.split(r"\n(?=\S)", source.strip())
    if not re.fullmatch(r"module [\w.]+(\s*\([^)]*(\(\.\.\)[^)]*)*\))?\s*", header):
        sys.exit(f"this header cannot be translated: {header}")
    shown = [
        f"module Kernel.{name} where",
        "",
        "open import Equality using (_≡_; cong; trans)",
        "open import Kernel.Heff",
        "",
        f"-- Translated from src/cute/kernel/{name.lower()}.hf by Kernel/translate.py. Do not edit it here.",
    ]
    last = "\n"
    for block in blocks:
        if last.endswith("\n"):
            shown.append("")
        shown.append(declaration(block.strip()))
        last = block
    return with_named_parts("\n".join(shown)) + "\n"


def running():
    sources = {name: (KERNEL / f"{name}.hf").read_text() for name in [*TRANSLATED, *RUNNING]}
    made = Translation(sources, LEFT_OUT, NOT_STRUCTURAL, ABORTING)
    for source, (name, imports) in RUNNING.items():
        header = [
            f"module Kernel.{name} where",
            "",
            "open import Equality using (_≡_; refl; cong)",
            "open import Kernel.Heff",
            *(f"open import Kernel.{each}" for each in imports),
            "",
            f"-- Translated from src/cute/kernel/{source}.hf by Kernel/translate.py. Do not edit it here.",
        ]
        parts = [part for part in (made.types(source), made.functions(source)) if part]
        yield name, "\n".join(header) + "\n\n" + "\n\n".join(parts) + "\n"


def main():
    checking = sys.argv[1:] == ["--check"]
    if sys.argv[1:] and not checking:
        sys.exit("usage: translate.py [--check]")
    found = [(name, translated((KERNEL / f"{source}.hf").read_text(), name)) for source, name in TRANSLATED.items()]
    for name, text in [*found, *running()]:
        to = HERE / f"{name}.agda"
        if not checking:
            to.write_text(text)
        elif not to.exists() or to.read_text() != text:
            sys.exit(f"Kernel/{name}.agda is not the translation of the kernel: run Kernel/translate.py")


main()
