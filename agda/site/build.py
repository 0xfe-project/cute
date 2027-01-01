import html
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
ROOT = HERE.parent
REPOSITORY = "https://github.com/0xfe-project/cute"

CHAPTERS = [
    ("Equality", "Equality", "what equal means", "Defines equality, and how things are carried along it"),
    ("Syntax", "Syntax", "the language", "Writes down the types, the terms and their equations"),
    ("Terms", "Terms", "terms of the language", "Writes the terms that the rules for transport and composition need"),
    ("Joined", "Joined", "a check of the equations", "Checks that equations which apply to the same term agree"),
    ("Model", "Model", "what has to be given", "Says what has to be given for each rule, so that something holds for every term"),
    ("Induction", "Induction", "from a model to every term", "Gives every term its meaning in a model"),
    ("Covered", "Covered", "equal terms on a face", "Says when it is enough to compare two terms at the ends of the places"),
    ("Assignments", "Assignments", "values of places", "Computes with places by giving them values"),
    ("Decided", "Decided", "is a face the whole cube?", "Decides whether a face of a cube is the whole cube"),
    ("Cubes", "Cubes", "what computable means", "Defines, for each type, what a computable element is"),
    ("Valued", "Valued", "transport stays computable", "Proves that transport and composition give computable elements in every type"),
    ("Moving", "Moving", "the parts put together", "Makes a model of the parts, so that every term is computable"),
    ("Canonical", "Canonical", "the results", "Reads off that closed numbers are numerals, and that the language is consistent"),
    ("Built", "Built", "how closed types are built", "Shows that equal types have equal parts if they depend on nothing but places"),
    ("Fragment", "Fragment", "a smaller language", "Shows that equal types have equal parts in every context of a smaller language, and translates it into the whole one"),
    ("Examples", "Examples", "the proof as a program", "Runs the proof on some terms"),
    ("Kernel", "Kernel", "the program itself", "Proves that the program follows the rules, for functions, pairs, paths, universes and definitions"),
]
KINDS = [
    ("Glued types", r"Glue|Gluing|Grounded|Nearest"),
    ("Functions", r"Function"),
    ("Pairs", r"Pair"),
    ("Paths", r"Path"),
    ("Sums", r"Sum"),
    ("Numbers and small types", r"Number|Small"),
    ("Universes", r"Universe|Raised|Codes"),
]
SECTIONS = ["General", "Functions", "Pairs", "Paths", "Sums", "Numbers and small types", "Universes", "Glued types"]


def chapter_of(module):
    return module.split(".")[0]


def section_of(module):
    return next((kind for kind, pattern in KINDS if re.search(pattern, module.split(".")[-1])), "General")


def within(module):
    return module.split(".", 1)[-1]


def sources():
    found = {}
    for path in sorted(ROOT.rglob("*.agda")):
        if "_build" not in path.parts:
            found[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path.read_text()
    return found


def first_remark(text):
    lines = text.splitlines()
    start = next((n for n, line in enumerate(lines) if line.lstrip().startswith("-- ")), None)
    if start is None:
        return ""
    said = []
    for line in lines[start:]:
        if not line.lstrip().startswith("-- "):
            break
        said.append(line.strip()[3:])
    return " ".join(said)


def postulated(text):
    names, block, first = [], None, None
    for line in text.splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if line.strip() == "postulate":
            block, first = indent, None
        elif block is not None and indent <= block:
            block = None
        elif block is not None:
            first = first or indent
            name = re.match(r"\s*(\S+)\s+:\s", line)
            if indent == first and name:
                names.append(name[1])
    return names


def proved_apart(texts, assumed):
    def named(folder, mark):
        return {name for module, text in texts.items() if module.startswith(folder) for name in re.findall(rf"^ *(\S+){mark}\s+:\s", text, re.M)}

    syntax = {name for module, names in assumed.items() if module.startswith("Syntax.") for name in names if re.match("(transp|comp)-", name)}
    return syntax & named("Valued.", "ᵛ") - named("Model.", "ᴹ")


def code_of(page):
    return re.search(r'<pre class="Agda">(.*)</pre>', page, re.S)[1]


def with_definitions(page):
    return re.sub(r'(<a id="(\d+)" href="[^"]*#\2" class=")(?!Bound|Generalizable|Module)', r"\1defined ", page)


def definition(pages, module, name):
    page = pages[module]
    named = re.search(rf'<a id="{re.escape(html.escape(name))}"></a><a id="(\d+)"', page)
    if named:
        return named[1]
    short = re.escape(html.escape(name.split(".")[-1]))
    own = re.escape(f"{module}.html")
    found = re.search(rf'<a id="(\d+)" href="{own}#\1"[^>]*>{short}</a>', page)
    return found[1] if found else sys.exit(f"{module} has no {name}")


def plain(line):
    return re.sub("<[^>]*>", "", line)


def indent(line):
    return len(plain(line)) - len(plain(line).lstrip())


def laid_out(lines):
    shown = []
    for line in lines:
        own = indent(line)
        shown.append(f'<span class="line" style="--indent:{own}">{line[own:]}</span>')
    return f'<pre class="Agda">{"".join(shown)}</pre>'


def excerpt(pages, module, place):
    lines = code_of(pages[module]).split("\n")
    at = next(n for n, line in enumerate(lines) if f'<a id="{place}"' in line)
    own = indent(lines[at])
    name = plain(lines[at]).split()[0]
    end = at + 1
    while end < len(lines) and plain(lines[end]).strip() and (own == 0 or indent(lines[end]) > own or plain(lines[end]).split()[0] == name):
        end += 1
    return laid_out([re.sub(r' id="[^"]*"', "", line[own:]).replace("<a></a>", "") for line in lines[at:end]])


def code(pages, target):
    module, name = target.split("#")
    place = definition(pages, module, name)
    return f'<figure>{excerpt(pages, module, place)}<figcaption><a href="{module}.html#{place}">{module}</a></figcaption></figure>'


def kernel_line(name):
    for path in sorted((ROOT.parent / "src/cute/kernel").glob("*.hf")):
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if re.match(rf"\s*{name}\s*:( |$)", line):
                return path.name, number
    sys.exit(f"the kernel has no {name}")


def kernel_code(name, commit):
    file, number = kernel_line(name)
    lines = (ROOT.parent / "src/cute/kernel" / file).read_text().splitlines()
    own = len(lines[number - 1]) - len(lines[number - 1].lstrip())
    end = number
    while end < len(lines) and (not lines[end].strip() or lines[end][:own + 1].isspace() or lines[end].strip().startswith(f"{name} ")):
        end += 1
    shown = html.escape("\n".join(line[own:] for line in lines[number - 1:end]).rstrip())
    return f'<figure><pre>{shown}</pre><figcaption><a href="{REPOSITORY}/blob/{commit}/src/cute/kernel/{file}#L{number}">{file}</a></figcaption></figure>'


def body(page):
    lines = code_of(page).rstrip("\n").split("\n")
    start = 0
    while start < len(lines) and (not plain(lines[start]).strip() or re.match(r"(open |import |module (?!_)\S*\.?\S* ?.*where$|  \S)", plain(lines[start]))):
        start += 1
    parts = [f"<details><summary>Module and imports</summary>{laid_out(lines[:start])}</details>"] if start else []
    block = []

    def close():
        while block and not plain(block[-1]).strip():
            block.pop()
        if block:
            parts.append(laid_out(block))
            block.clear()

    remark = []
    for line in lines[start:]:
        if plain(line).startswith("-- "):
            close()
            remark.append(plain(line)[3:])
            continue
        if remark:
            parts.append(f"<p>{' '.join(remark)}</p>")
            remark = []
        if block or plain(line).strip():
            block.append(line)
    close()
    return "".join(parts)


def sections(names):
    grouped = {section: [name for name in names if section_of(name) == section] for section in SECTIONS}
    return {section: own for section, own in grouped.items() if own}


def sidebar(modules, chapter, module=None):
    shown = ['<nav><ol>']
    for key, title, about, _ in CHAPTERS:
        here = ' aria-current="page"' if key == chapter and not module else ""
        shown.append(f'<li><a href="{key}.html"{here}>{title}<small>{about}</small></a>')
        if key == chapter:
            for section, names in sections([name for name in modules if chapter_of(name) == key and name != key]).items():
                links = "".join(f'<a href="{name}.html"{" aria-current=page" if name == module else ""}>{within(name)}</a>' for name in names)
                shown.append(f'<details{" open" if module in names else ""}><summary>{section}</summary>{links}</details>')
        shown.append("</li>")
    return "".join(shown) + "</ol></nav>"


TOP = f'''<header>
<a class="brand" href="https://0xfe-project.github.io/cute/">cute</a>
<a href="index.html">What is proved</a>
<a class="code" href="{REPOSITORY}" aria-label="cute on GitHub"><svg viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27s1.36.09 2 .27c1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0 0 16 8c0-4.42-3.58-8-8-8Z"/></svg></a>
</header>'''


def page(title, side, content):
    return (
        f'<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n'
        f'<title>{title}</title>\n<link rel="stylesheet" href="site.css">\n</head>\n<body>\n{TOP}\n{side}\n<main>\n{content}\n</main>\n<script src="preview.js"></script>\n</body>\n</html>\n'
    )


def listing(names, texts):
    shown = ["<h2>Modules</h2>"] if names else []
    grouped = sections(names)
    for section, own in grouped.items():
        rows = "".join(f'<dt><a href="{name}.html">{within(name)}</a></dt><dd>{html.escape(first_remark(texts[name]))}</dd>' for name in own)
        shown.append((f"<h3>{section}</h3>" if len(grouped) > 1 else "") + f"<dl>{rows}</dl>")
    return "".join(shown)


def onward(number):
    links = []
    if number > 0:
        links.append(f'<a href="{CHAPTERS[number - 1][0]}.html">Previous: {CHAPTERS[number - 1][1]}</a>')
    if number + 1 < len(CHAPTERS):
        links.append(f'<a class="next" href="{CHAPTERS[number + 1][0]}.html">Next: {CHAPTERS[number + 1][1]}</a>')
    return f'<p class="onward">{"".join(links)}</p>'


def proved_apart(texts, assumed):
    def named(folder, mark):
        return {name for module, text in texts.items() if module.startswith(folder) for name in re.findall(rf"^ *(\S+){mark}\s+:\s", text, re.M)}

    syntax = {name for module, names in assumed.items() if module.startswith("Syntax.") for name in names if re.match("(transp|comp)-", name)}
    return syntax & named("Valued.", "ᵛ") - named("Model.", "ᴹ")


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: build.py DIRECTORY")
    to = Path(sys.argv[1]).resolve()
    texts = sources()
    left_out = {chapter_of(name) for name in texts} - {key for key, *_ in CHAPTERS}
    if left_out:
        sys.exit(f"these modules have no chapter: {', '.join(sorted(left_out))}")
    everything = ROOT / "Everything.agda"
    everything.write_text("module Everything where\n\n" + "".join(f"import {name}\n" for name in texts))
    try:
        subprocess.run(["agda", "--html", f"--html-dir={to}", "--css=site.css", everything.name], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    finally:
        everything.unlink()
    (to / "Everything.html").unlink()
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()

    written = {"index", *(key for key, *_ in CHAPTERS if key not in texts)}
    pages = {path.stem: with_definitions(path.read_text()) for path in to.glob("*.html") if path.stem not in written}
    assumed = {name: postulated(text) for name, text in texts.items()}
    numbers = {
        "syntax": sum(len(names) for name, names in assumed.items() if name.startswith("Syntax.")),
        "equality": len(assumed["Equality"]),
        "induction": len(assumed["Induction"]),
        "long": len(proved_apart(texts, assumed)),
        "kernel": f"{sum(len(path.read_text().splitlines()) for path in (ROOT.parent / 'src/cute/kernel').glob('*.hf')):,}",
        "chapters": "<ol>" + "".join(f'<li><a href="{key}.html">{title}</a> ({short}). {about}.</li>' for key, title, short, about in CHAPTERS) + "</ol>",
    }

    def filled(key):
        text = (HERE / "chapters" / f"{key}.html").read_text()
        text = re.sub(r"\{\{code:([^}]+)\}\}", lambda found: code(pages, found[1]), text)
        text = re.sub(r"\{\{kernel:([^}]+)\}\}", lambda found: kernel_code(found[1], commit), text)
        return re.sub(r"\{\{(\w+)\}\}", lambda found: str(numbers[found[1]]), text)

    (to / "index.html").write_text(page("What is proved about cute", sidebar(texts, None), filled("index")))
    for number, (key, title, about, _) in enumerate(CHAPTERS):
        names = [name for name in texts if chapter_of(name) == key and name != key]
        source = f"<h2>Source of {title}</h2>{body(pages[key])}" if key in pages else ""
        content = f"<h1>{title}<small>{about}</small></h1>\n{filled(key)}{listing(names, texts)}{source}{onward(number)}"
        (to / f"{key}.html").write_text(page(title, sidebar(texts, key), content))
    for name, text in pages.items():
        if any(name == key for key, *_ in CHAPTERS):
            continue
        chapter = chapter_of(name) if name in texts else None
        (to / f"{name}.html").write_text(page(name, sidebar(texts, chapter, name), f'<h1 class="name">{name}</h1>\n{body(text)}'))
    for name in ("site.css", "preview.js"):
        (to / name).write_text((HERE / name).read_text())
    print(f"{len(CHAPTERS)} chapters and {len(pages)} modules are in {to}")


main()
