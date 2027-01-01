import html
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
ROOT = HERE.parent
REPOSITORY = "https://github.com/0xfe-project/cute"

GROUPS = [
    ("language", "The language", "Contexts, types, terms and their equations, as in cute"),
    ("terms", "Terms for the long rules", "What transport and composition compute to, written in the language"),
    ("model", "What a model is", "Everything that has to be given to prove something about the whole language"),
    ("cubes", "What computable means", "The meaning of each type over a cube, and decisions about faces"),
    ("valued", "Terms with their values", "The operations of each type, and the long rules as equations"),
    ("moving", "The model", "All parts put together"),
    ("results", "Results", "What follows from the model"),
]
RESULTS = {"Canonical", "Examples", "Joined", "Terms.Univalence", "Terms.Arithmetic", "Terms.Levels"}
KINDS = [
    ("Glued types", r"Glue|Gluing|Grounded|Nearest"),
    ("Functions", r"Function"),
    ("Pairs", r"Pair"),
    ("Paths", r"Path"),
    ("Sums", r"Sum"),
    ("Numbers and small types", r"Number|Small"),
    ("Universes", r"Universe|Raised|Codes"),
]


def group_of(module):
    if module in RESULTS:
        return "results"
    if module in ("Equality", "Syntax") or module.startswith("Syntax."):
        return "language"
    if module in ("Model", "Induction") or module.startswith("Model."):
        return "model"
    if module in ("Assignments", "Covered", "Decided") or module.startswith("Cubes."):
        return "cubes"
    if module == "Cubes" or module.startswith("Moving."):
        return "moving"
    return "terms" if module.startswith("Terms.") else "valued"


def kind_of(module):
    name = module.split(".")[-1]
    return next((kind for kind, pattern in KINDS if re.search(pattern, name)), "Shared")


def sources():
    found = {}
    for path in sorted(ROOT.rglob("*.agda")):
        if "_build" not in path.parts:
            found[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path.read_text()
    return found


def imports(text, known):
    return sorted({name for name in re.findall(r"^\s*(?:open )?import (\S+)", text, re.M) if name in known})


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


def definition(pages, module, name):
    page = pages[module]
    named = re.search(rf'<a id="{re.escape(html.escape(name))}"></a><a id="(\d+)"', page)
    if named:
        return named[1]
    short = re.escape(html.escape(name.split(".")[-1]))
    own = re.escape(f"{module}.html")
    found = re.search(rf'<a id="(\d+)" href="{own}#\1"[^>]*>{short}</a>', page)
    return found[1] if found else sys.exit(f"{module} has no {name}")


def excerpt(pages, module, place):
    lines = code_of(pages[module]).split("\n")
    at = next(n for n, line in enumerate(lines) if f'<a id="{place}"' in line)

    def indent(line):
        plain = re.sub("<[^>]*>", "", line)
        return len(plain) - len(plain.lstrip()) if plain.strip() else None

    own = indent(lines[at])
    start = at
    while start > 0 and 'class="Comment"' in lines[start - 1] and indent(lines[start - 1]) == own:
        start -= 1
    end = at + 1
    name = re.sub("<[^>]*>", "", lines[at]).split()[0]

    def belongs(line):
        return own == 0 or indent(line) > own or re.sub("<[^>]*>", "", line).split()[0] == name

    while end < len(lines) and indent(lines[end]) is not None and belongs(lines[end]):
        end += 1
    shown = "\n".join(line[own:] if line[:own].isspace() else line for line in lines[start:end])
    return re.sub(r' id="[^"]*"', "", shown).replace("<a></a>", "")


def code(pages, target):
    module, name = target.split("#")
    place = definition(pages, module, name)
    return (
        f'<figure class="code"><figcaption><a href="{module}.html#{place}">{html.escape(name)}</a>'
        f'<span>{module}</span></figcaption><pre class="Agda">{excerpt(pages, module, place)}</pre></figure>'
    )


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
    return f'<figure class="code"><figcaption>{kernel_link(name, commit)}<span>{file}</span></figcaption><pre>{shown}</pre></figure>'


def kernel_link(name, commit):
    file, number = kernel_line(name)
    return f'<a class="kernel" href="{REPOSITORY}/blob/{commit}/src/cute/kernel/{file}#L{number}"><code>{name}</code></a>'


def rule_parts(pages, commit):
    parts = []
    for rule in json.loads((HERE / "rules.json").read_text()):
        stages = []
        for stage in rule["stages"]:
            shown = "".join(code(pages, target) for target in stage.get("code", []))
            kernel = "".join(kernel_code(name, commit) for name in stage.get("kernel", []))
            stages.append({"title": stage["title"], "says": stage["says"], "shown": shown + kernel})
        parts.append({"name": rule["name"], "stages": stages})
    return parts


def wrapped(module, page, modules):
    group = next((title for key, title, _ in GROUPS if key == modules[module]["group"]), "") if module in modules else "Part of Agda"
    about = modules.get(module, {"uses": [], "used": []})

    def listed(title, names):
        links = " ".join(f'<a href="{name}.html">{name}</a>' for name in names)
        return f"<details><summary>{title} {len(names)}</summary><p>{links}</p></details>" if names else ""

    head = (
        f'<header class="module"><p><a href="index.html" target="_top">Guide</a> / {group}</p><h1>{module}</h1>'
        f'{listed("Uses", about["uses"])}{listed("Used by", about["used"])}</header>'
    )
    page = page.replace("<head>", '<head><meta name="viewport" content="width=device-width, initial-scale=1">')
    page = re.sub(r"<body[^>]*>", lambda found: found[0] + head, page)
    return page.replace("</body>", '<script src="preview.js"></script></body>')


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: build.py DIRECTORY")
    to = Path(sys.argv[1]).resolve()
    texts = sources()
    everything = ROOT / "Everything.agda"
    everything.write_text("module Everything where\n\n" + "".join(f"import {name}\n" for name in texts))
    try:
        subprocess.run(["agda", "--html", f"--html-dir={to}", "--css=site.css", everything.name], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    finally:
        everything.unlink()
    (to / "Everything.html").unlink()
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()

    modules = {
        name: {"group": group_of(name), "kind": kind_of(name), "about": first_remark(text), "uses": imports(text, texts), "used": [], "lines": len(text.splitlines())}
        for name, text in texts.items()
    }
    for name, module in modules.items():
        for used in module["uses"]:
            modules[used]["used"].append(name)

    pages = {path.stem: path.read_text() for path in to.glob("*.html") if path.stem != "index"}
    assumed = {name: postulated(text) for name, text in texts.items()}
    numbers = {
        "modules": len(texts),
        "lines": f"{sum(module['lines'] for module in modules.values()):,}",
        "syntax": sum(len(names) for name, names in assumed.items() if name.startswith("Syntax.")),
        "equality": len(assumed["Equality"]),
        "induction": len(assumed["Induction"]),
        "long": len(proved_apart(texts, assumed)),
        "kernel": f"{sum(len(path.read_text().splitlines()) for path in (ROOT.parent / 'src/cute/kernel').glob('*.hf')):,}",
    }
    data = {
        "groups": [{"key": key, "title": title, "about": about} for key, title, about in GROUPS],
        "kinds": ["Shared"] + [kind for kind, _ in KINDS],
        "modules": modules,
        "rules": rule_parts(pages, commit),
    }
    page = (HERE / "index.html").read_text()
    page = re.sub(r"\{\{code:([^}]+)\}\}", lambda found: code(pages, found[1]), page)
    page = re.sub(r"\{\{kernel:([^}]+)\}\}", lambda found: kernel_link(found[1], commit), page)
    page = re.sub(r"\{\{(\w+)\}\}", lambda found: str(numbers[found[1]]), page)
    page = page.replace("/*data*/", json.dumps(data, ensure_ascii=False).replace("</", "<\\/"))
    (to / "index.html").write_text(page)
    for name, text in pages.items():
        (to / f"{name}.html").write_text(wrapped(name, text, modules))
    for name in ("site.css", "guide.js", "preview.js"):
        (to / name).write_text((HERE / name).read_text())
    print(f"{len(pages)} modules and the guide are in {to}")


main()
