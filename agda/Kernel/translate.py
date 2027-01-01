import re
import sys
from pathlib import Path

HERE = Path(__file__).parent
KERNEL = HERE.parent.parent / "src/cute/kernel"
TRANSLATED = {"interval": "Interval"}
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
        matching = re.match(r"\\(\([^:]*?\)) -> (.*)", inside[0], re.S)
        shown = f"(λ {{ {matching[1]} → {matching[2]} }})" if matching and len(inside) == 1 else f"({pair.join(inside)})"
    elif inside == [""]:
        shown = "[]"
    else:
        shown = "(" + " ∷ ".join([*inside, "[]"]) + ")"
    return text[:start] + shown + bracketed(text[end + 1:], pair)


def expression(text, pair=" , "):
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


def declaration(text):
    if text.startswith("type "):
        name, meaning = text.removeprefix("type ").split(" = ", 1)
        return f"{name} : Set\n{name} = {expression(meaning, ' × ')}"
    if text.startswith("data "):
        name, made = text.removeprefix("data ").split(" = ", 1)
        lines = [f"data {name} : Set where"]
        for way in made.split(" | "):
            constructor, *arguments = re.findall(r"\([^)]*\)|\S+", way)
            lines.append(f"  {constructor} : " + " → ".join([*(re.sub(r"^\((.*)\)$", r"\1", a) for a in arguments), name]))
        return "\n".join(lines)
    signature, *rest = text.split("\n", 1)
    if re.match(r"\w+ : ", signature):
        return "\n".join([expression(signature, " × "), *map(equations, rest)])
    return equations(text)


def translated(source, name):
    header, *blocks = re.split(r"\n(?=\S)", source.strip())
    if not re.fullmatch(r"module [\w.]+\s*", header):
        sys.exit(f"this header cannot be translated: {header}")
    shown = [
        f"module Kernel.{name} where",
        "",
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
    return "\n".join(shown) + "\n"


def main():
    checking = sys.argv[1:] == ["--check"]
    if sys.argv[1:] and not checking:
        sys.exit("usage: translate.py [--check]")
    for source, name in TRANSLATED.items():
        text = translated((KERNEL / f"{source}.hf").read_text(), name)
        to = HERE / f"{name}.agda"
        if not checking:
            to.write_text(text)
        elif not to.exists() or to.read_text() != text:
            sys.exit(f"Kernel/{name}.agda is not the translation of {source}.hf: run Kernel/translate.py")


main()
