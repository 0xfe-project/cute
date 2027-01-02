import sys
from dataclasses import dataclass, field

import heff
from heff import (
    Alias, Arrow, Binary, Call, Case, Clause, Data, Do, Draw, Field, ForAll, Function, If, Lambda, Later, LaterType,
    Let, ListOf, Name, Number, Record, RecordType, Text, Tuple, TupleType, Typed, TypeName, Update,
)

CLOSURES = {"Clo": "Value", "Line": "Interval", "Multi": "List Value"}
PLAIN = {"ContextOver": "Context", "GlobalOver": "Global", "EliminatorOver": "Eliminator"}
RENAMED = {"abstract": "abstracted", "variable": "level-variable", "done": "finished", "more": "further", "none": "nothing-left"}
STOPS = {"panicking": "stuck", "abandonWith": "stuck", "refuse": "refused", "mistaken": "refused", "wanted": "refused"}
FROM_THE_LIBRARY = {"require", "within"}
INLINED = {"lineIn"}
PLACED = {"hypothesisType": "eval"}
OTHERWISE = {"check": "check-otherwise"}
TRANSLATED_BEFORE = {"interval", "level"}
SIGNS = {"/=": "/=", "::": "∷"}
FIELDS = {"variable": "variable-at"}


class Stops(Exception):
    pass


@dataclass(eq=False)
class Unknown:
    known: object = None


@dataclass(eq=False)
class Effect:
    runs: object = None
    same: object = None

    def root(self):
        return self.same.root() if self.same else self


@dataclass
class Made:
    name: str
    arguments: list = field(default_factory=list)


@dataclass
class Taking:
    taken: list
    given: object
    effect: Effect


INT, BOOL, STRING, UNIT, ORDERING = (Made(each) for each in ("Int", "Bool", "String", "Unit", "Ordering"))


def list_of(kind):
    return Made("List", [kind])


def later(kind):
    return Made("Run", [kind])


def pair(*kinds):
    return Made("×", list(kinds))


def pure(*kinds):
    return Taking(list(kinds[:-1]), kinds[-1], Effect(False))


def settled(kind):
    while isinstance(kind, Unknown) and kind.known is not None:
        kind = kind.known
    return kind


def bracket(code):
    if code.endswith((")", "]")) and code.startswith(("(", "[")):
        depth = 0
        for at, sign in enumerate(code):
            depth += sign in "(["
            depth -= sign in ")]"
            if depth == 0:
                return code if at == len(code) - 1 else f"({code})"
    return f"({code})" if " " in code or "\n" in code else code


def deeper(code, by=2):
    return code.replace("\n", "\n" + " " * by)


def shown_type(kind, inside=False):
    kind = settled(kind)
    if isinstance(kind, Unknown):
        return "Unit"
    if isinstance(kind, Taking):
        given = shown_type(kind.given, True) if kind.effect.root().runs else shown_type(kind.given)
        given = f"Run {given}" if kind.effect.root().runs else given
        code = " → ".join([*(shown_type(each, True) for each in kind.taken), given])
    elif kind.name == "×":
        code = " × ".join(shown_type(each, True) for each in kind.arguments)
    else:
        code = " ".join([kind.name.removeprefix("'"), *(shown_type(each, True) for each in kind.arguments)])
    return bracket(code) if inside else code


@dataclass
class Known:
    name: str
    module: str
    generic: list
    taken: list
    given: object
    source: Function
    outside: list = field(default_factory=list)
    runs: bool = False
    fuel: bool = False
    spends: bool = False
    calls: set = field(default_factory=set)
    makes: str = ""
    code: str = ""
    beside: dict = field(default_factory=dict)


@dataclass
class Closure:
    name: str
    kind: str
    module: str
    captured: list
    clause: str = ""


@dataclass
class Scope:
    names: dict
    owner: Known
    steps: list = None

    def with_names(self, more):
        return Scope({**self.names, **more}, self.owner, self.steps)

    def fresh_steps(self):
        return Scope(self.names, self.owner, [])

    def without_steps(self):
        return Scope(self.names, self.owner, None)


def with_last_way_apart(function):
    if function.name not in OTHERWISE:
        return [function]
    apart = OTHERWISE[function.name]
    (clause,) = function.clauses
    *ways, (pattern, body) = clause.body.ways
    call = Call(Name(apart), [*clause.patterns])
    first = Clause(clause.patterns, Case(clause.body.subject, [*ways, (pattern, call)]), clause.local)
    return [Function(function.name, function.type, [first], function.mutual), Function(apart, function.type, [Clause(clause.patterns, body, [])], function.mutual)]


class Program:
    def __init__(self, sources, left_out, not_structural):
        self.left_out = left_out
        self.not_structural = not_structural
        self.aliases, self.records, self.constructors, self.functions = {}, {}, {}, {}
        self.types, self.closures, self.by_lambda = [], {}, {}
        self.counter, self.complaints = 0, []
        read = {module: heff.read_module(text) for module, text in sources.items()}
        for module, found in read.items():
            for each in found:
                if isinstance(each, (Alias, Data)) and each.name in left_out:
                    continue
                if isinstance(each, Alias):
                    self.alias(module, each)
                elif isinstance(each, Data):
                    self.types.append((module, each))
        for module, each in self.types:
            if isinstance(each, Data):
                result = Made(PLAIN.get(each.name, each.name), [self.generic(p) for p in each.parameters if p != "v"])
                for name, arguments in each.ways:
                    self.constructors[name] = (each.parameters, arguments, result)
        for name, kinds in {
            "Just": (["a"], [TypeName("a", [])], Made("Maybe", [self.generic("a")])),
            "Nothing": (["a"], [], Made("Maybe", [self.generic("a")])),
            "True": ([], [], BOOL),
            "False": ([], [], BOOL),
            "LT": ([], [], ORDERING),
            "EQ": ([], [], ORDERING),
            "GT": ([], [], ORDERING),
        }.items():
            self.constructors[name] = kinds
        for module, found in read.items():
            for each in found:
                if isinstance(each, Function) and each.name not in {*left_out, *STOPS, *FROM_THE_LIBRARY}:
                    for part in with_last_way_apart(each):
                        self.declare(module, part)
        self.library()

    def generic(self, name):
        return Made(f"'{name}")

    def alias(self, module, each):
        name = PLAIN.get(each.name, each.name)
        if isinstance(each.type, RecordType):
            self.records[name] = [(field_name, kind, default) for field_name, kind, default in each.type.fields]
            self.types.append((module, Alias(name, each.parameters, each.type)))
        elif name not in CLOSURES and each.name not in PLAIN.values():
            self.aliases[each.name] = each
            self.types.append((module, each))

    def kind(self, source, effect=False, generics=None):
        generics = generics or {}
        again = lambda each: self.kind(each, effect, generics)
        if isinstance(source, LaterType):
            return later(again(source.type))
        if isinstance(source, TupleType):
            return pair(*map(again, source.parts)) if source.parts else UNIT
        if isinstance(source, Arrow):
            taken, given = [*map(again, source.taken)], again(source.given)
            return self.closure_type(taken, given) or Taking(taken, given, Effect(effect and not self.is_run(given)))
        name = PLAIN.get(source.name, source.name)
        if name in generics:
            return generics[name]
        if name == "Result":
            return later(again(source.arguments[0]))
        if name == "OrdMap.OrdMap":
            return Made("OrdMap", [*map(again, source.arguments)])
        if name in self.aliases:
            meaning = self.aliases[name]
            return self.kind(meaning.type, effect, {**generics, **dict(zip(meaning.parameters, map(again, source.arguments)))})
        if name == "v":
            return Made("Value")
        if name in PLAIN.values():
            return Made(name)
        if len(name) == 1 and name.islower():
            return self.generic(name)
        return Made(name, [*map(again, source.arguments)])

    def is_run(self, kind):
        kind = settled(kind)
        return isinstance(kind, Made) and kind.name == "Run"

    def same_effect(self, left, right, why):
        one, other = left.effect.root(), right.effect.root()
        if one.runs is None:
            one.runs = other.runs
        elif other.runs is None:
            other.runs = one.runs
        elif one.runs != other.runs and not self.is_run(left.given):
            self.complaints.append(f"{why}: one of two functions runs and the other does not")

    def closure_type(self, taken, given):
        shown = [shown_type(each) for each in taken]
        for name, last in CLOSURES.items():
            if shown == ["List (Int × Interval)", "Context", last] and shown_type(given) == "Value":
                return Made(name)
        return None

    def declare(self, module, each, outside=(), name=None):
        module = PLACED.get(each.name, module)
        source, generic = each.type, []
        while isinstance(source, ForAll):
            generic += source.names
            source = source.type
        runs_inside = module in ("eval", "conversion", "check")
        arity = max((len(clause.patterns) for clause in each.clauses), default=0)
        expanded = source
        if isinstance(source, Arrow):
            taken, given = [self.kind(t, runs_inside) for t in source.taken], self.kind(source.given, runs_inside)
        else:
            taken, given = [], self.kind(expanded, runs_inside)
        known = Known(name or each.name, module, generic, taken, given, each, [*outside])
        if len(taken) < arity and isinstance(settled(given), Made) and given.name in CLOSURES:
            known.makes = given.name
        elif len(taken) > 3 and self.closure_type(taken[-3:], given) and each.name in ("closure", "line", "multi"):
            known.makes = self.closure_type(taken[-3:], given).name
            known.taken, known.given = taken[:-3], Made(known.makes)
        elif len(taken) > arity:
            known.given = Taking(taken[arity:], given, Effect())
            known.taken = taken[:arity]
        self.functions[known.name] = known
        return known

    def library(self):
        a, b = self.generic("a"), self.generic("b")
        flexible = lambda *kinds: Taking(list(kinds[:-1]), kinds[-1], Effect(None))
        self.standard = {
            "List.all": ([flexible(a, BOOL), list_of(a)], BOOL),
            "List.any": ([flexible(a, BOOL), list_of(a)], BOOL),
            "List.concatMap": ([flexible(a, list_of(b)), list_of(a)], list_of(b)),
            "List.map": ([flexible(a, b), list_of(a)], list_of(b)),
            "List.foldl": ([flexible(b, a, b), b, list_of(a)], b),
            "List.keepIf": ([flexible(a, BOOL), list_of(a)], list_of(a)),
            "List.dropIf": ([flexible(a, BOOL), list_of(a)], list_of(a)),
            "List.find": ([flexible(a, BOOL), list_of(a)], Made("Maybe", [a])),
            "List.generate": ([INT, flexible(INT, a)], list_of(a)),
            "List.drop": ([INT, list_of(a)], list_of(a)),
            "List.take": ([INT, list_of(a)], list_of(a)),
            "List.head": ([list_of(a)], Made("Maybe", [a])),
            "List.index": ([INT, list_of(a)], Made("Maybe", [a])),
            "List.indexed": ([list_of(a)], list_of(pair(INT, a))),
            "List.length": ([list_of(a)], INT),
            "List.null": ([list_of(a)], BOOL),
            "List.replicate": ([INT, a], list_of(a)),
            "List.reverse": ([list_of(a)], list_of(a)),
            "List.zip": ([list_of(a), list_of(b)], list_of(pair(a, b))),
            "OrdMap.lookup": ([a, Made("OrdMap", [a, b])], Made("Maybe", [b])),
            "OrdMap.member": ([a, Made("OrdMap", [a, b])], BOOL),
            "OrdMap.insert": ([a, b, Made("OrdMap", [a, b])], Made("OrdMap", [a, b])),
            "OrdMap.toList": ([Made("OrdMap", [a, b])], list_of(pair(a, b))),
            "OrdMap.empty": ([], Made("OrdMap", [a, b])),
            "maybe": ([b, flexible(a, b), Made("Maybe", [a])], b),
            "maybeMap": ([flexible(a, b), Made("Maybe", [a])], Made("Maybe", [b])),
            "fromMaybe": ([a, Made("Maybe", [a])], a),
            "not": ([BOOL], BOOL),
            "max": ([INT, INT], INT),
            "min": ([INT, INT], INT),
            "compare": ([INT, INT], ORDERING),
            "fst": ([pair(a, b)], a),
            "snd": ([pair(a, b)], b),
            "pure": ([a], later(a)),
            "require": ([BOOL, STRING], later(UNIT)),
            "within": ([STRING, later(a)], later(a)),
            "each": ([flexible(a, later(UNIT)), list_of(a)], later(UNIT)),
        }

    def renewed(self, kinds):
        found = {}

        def renew(kind):
            kind = settled(kind)
            if isinstance(kind, Made):
                if kind.name.startswith("'"):
                    return found.setdefault(kind.name, Unknown())
                return Made(kind.name, [*map(renew, kind.arguments)])
            if isinstance(kind, Taking):
                effect = Effect() if kind.effect.root().runs is None else kind.effect
                return Taking([*map(renew, kind.taken)], renew(kind.given), effect)
            return kind

        return [*map(renew, kinds)]

    def unify(self, left, right, why=""):
        left, right = settled(left), settled(right)
        if left is right:
            return
        if isinstance(left, Unknown):
            left.known = right
        elif isinstance(right, Unknown):
            right.known = left
        elif isinstance(left, Made) and isinstance(right, Made) and left.name == right.name and len(left.arguments) == len(right.arguments):
            for one, other in zip(left.arguments, right.arguments):
                self.unify(one, other, why)
        elif isinstance(left, Taking) and isinstance(right, Taking) and len(left.taken) == len(right.taken):
            for one, other in zip(left.taken, right.taken):
                self.unify(one, other, why)
            self.unify(left.given, right.given, why)
            self.same_effect(left, right, why)
        else:
            sys.exit(f"{why}: {shown_type(left)} is not {shown_type(right)}")


def local_name(name):
    return RENAMED.get(name, name)


def rewritten(source, change):
    if isinstance(source, list):
        return [rewritten(each, change) for each in source]
    if isinstance(source, tuple):
        return tuple(rewritten(each, change) for each in source)
    if isinstance(source, heff.Node):
        return change(type(source)(*(rewritten(each, change) for each in vars(source).values())))
    return source


def free_names(source, bound=frozenset()):
    if isinstance(source, Name):
        return set() if source.name in bound else {source.name}
    if isinstance(source, Lambda):
        return free_names(source.body, bound | pattern_names(*source.patterns))
    if isinstance(source, Let):
        inner = bound | pattern_names(source.pattern)
        return free_names(source.value, bound) | (free_names(source.body, inner) if source.body else set())
    if isinstance(source, Case):
        found = free_names(source.subject, bound)
        for pattern, body in source.ways:
            found |= free_names(body, bound | pattern_names(pattern))
        return found
    if isinstance(source, Do):
        found = set()
        for step in source.steps:
            if isinstance(step, Draw):
                found |= free_names(step.value, bound)
                bound = bound | pattern_names(step.pattern)
            else:
                found |= free_names(step, bound)
                if isinstance(step, Let):
                    bound = bound | pattern_names(step.pattern)
        return found
    if isinstance(source, (Record, Update)):
        found = free_names(source.record, bound) if isinstance(source, Update) else set()
        for _, value in source.fields:
            found |= free_names(value, bound)
        return found
    if isinstance(source, Typed):
        return free_names(source.value, bound)
    found = set()
    for each in vars(source).values() if isinstance(source, heff.Node) else source if isinstance(source, list) else []:
        found |= free_names(each, bound)
    return found


def pattern_names(*patterns):
    found = set()
    for each in patterns:
        if isinstance(each, Name):
            found |= {each.name} if each.name[0].islower() else set()
        elif isinstance(each, Typed):
            found |= pattern_names(each.value)
        elif isinstance(each, Call):
            found |= pattern_names(*each.arguments)
        elif isinstance(each, (Tuple, ListOf)):
            found |= pattern_names(*each.parts)
        elif isinstance(each, Binary):
            found |= pattern_names(each.left, each.right)
    return frozenset(found)


def block(steps, last):
    if not steps:
        return last
    return "do\n  " + "\n  ".join([*map(deeper, steps), deeper(last)])


class Writer:
    def __init__(self, program):
        self.program = program

    def pattern(self, source, kind, names):
        again = lambda each, its: self.pattern(each, its, names)
        program = self.program
        if isinstance(source, Typed):
            program.unify(kind, program.kind(source.type), "a pattern")
            return again(source.value, kind)
        if isinstance(source, Number):
            return str(source.value)
        if isinstance(source, Tuple):
            if not source.parts:
                program.unify(kind, UNIT)
                return "unit"
            kinds = [Unknown() for _ in source.parts]
            program.unify(kind, pair(*kinds), "a pattern")
            return "(" + " , ".join(map(again, source.parts, kinds)) + ")"
        if isinstance(source, ListOf):
            item = Unknown()
            program.unify(kind, list_of(item), "a pattern")
            return "(" + " ∷ ".join([*(again(each, item) for each in source.parts), "[]"]) + ")" if source.parts else "[]"
        if isinstance(source, Binary):
            item = Unknown()
            program.unify(kind, list_of(item), "a pattern")
            return f"({again(source.left, item)} ∷ {again(source.right, list_of(item))})"
        head, arguments = (source.function, source.arguments) if isinstance(source, Call) else (source, [])
        if head.name == "_":
            return "_"
        if head.name[0].islower():
            names[head.name] = (local_name(head.name), kind)
            return local_name(head.name)
        taken, given = self.constructor(head.name)
        program.unify(given, kind, head.name)
        return bracket(" ".join([head.name, *map(again, arguments, taken)]))

    def constructor(self, name):
        parameters, arguments, result = self.program.constructors[name]
        kinds = self.program.renewed([*(self.program.kind(each) for each in arguments), result])
        return kinds[:-1], kinds[-1]

    def value(self, source, scope, wanted):
        program = self.program
        wanted = settled(wanted)
        if isinstance(wanted, Made) and wanted.name == "Run":
            return self.delayed(source, scope, wanted.arguments[0])
        if isinstance(source, Lambda) and isinstance(wanted, Made) and wanted.name in CLOSURES:
            return self.closure(source, scope, wanted.name)
        handler = getattr(self, "value_" + type(source).__name__.lower())
        return handler(source, scope, wanted)

    def delayed(self, source, scope, wanted):
        return self.run(source, scope, wanted)

    def is_run(self, kind):
        return self.program.is_run(kind)

    def run(self, source, scope, wanted):
        inner = scope.fresh_steps()
        last = self.last(source, inner, wanted)
        return block(inner.steps, last)

    def last(self, source, scope, wanted):
        if self.is_run(wanted):
            wanted = settled(wanted).arguments[0]
        again = lambda each: self.run(each, scope, wanted)
        if isinstance(source, Later):
            return self.last(source.value, scope, wanted)
        if isinstance(source, Typed):
            return self.last(source.value, scope, wanted)
        if isinstance(source, If):
            condition = self.value(source.condition, scope, BOOL)
            return f"if {condition} then {bracket(again(source.yes))} else {bracket(again(source.no))}"
        if isinstance(source, Case):
            kind = Unknown()
            subject = self.value(source.subject, scope, kind)
            return self.ways(subject, source.ways, kind, scope, lambda body, names: self.run(body, scope.with_names(names), wanted))
        if isinstance(source, Let):
            names = self.let(source, scope)
            inner = scope.with_names(names)
            return self.last(source.body, inner, wanted)
        if isinstance(source, Do):
            return self.do(source, scope, wanted)
        if isinstance(source, Call) and isinstance(source.function, Name) and source.function.name == "force":
            return self.value(source.arguments[0], scope, later(wanted))
        if isinstance(source, Binary) and source.sign in ("&&", "||"):
            self.program.unify(wanted, BOOL, source.sign)
            try:
                return f"done {bracket(self.value(source, scope.without_steps(), BOOL))}"
            except Stops:
                left = self.value(source.left, scope, BOOL)
                right = bracket(again(source.right))
                return f"if {left} then {right} else done False" if source.sign == "&&" else f"if {left} then done True else {right}"
        called = self.called(source, scope, wanted)
        if called:
            code, kind, runs = called
            is_run = self.is_run(kind)
            self.program.unify(kind, later(wanted) if is_run else wanted, f"the result of {code}")
            return code if runs or is_run else f"done {bracket(code)}"
        return f"done {bracket(self.value(source, scope, wanted))}"

    def do(self, source, scope, wanted):
        *steps, final = source.steps
        for step in steps:
            if isinstance(step, Draw):
                kind, names = Unknown(), {}
                code = self.run(step.value, scope, later(kind))
                shown = self.pattern(step.pattern, kind, names)
                scope.steps.append(f"{shown} ← {code}")
                scope = scope.with_names(names)
            elif isinstance(step, Let):
                scope = scope.with_names(self.let(step, scope))
            else:
                scope.steps.append(f"_ ← {self.run(step, scope, later(Unknown()))}")
        return self.last(final, scope, wanted)

    def let(self, source, scope):
        program = self.program
        kind = program.kind(source.type, scope.owner.module in ("eval", "conversion", "check")) if source.type else Unknown()
        names = {}
        value = self.value(source.value, scope, kind)
        shown = self.pattern(source.pattern, kind, names)
        kind = settled(kind)
        if isinstance(kind, Taking):
            step = f"let {shown} : {shown_type(kind)}\n    {shown} = {deeper(value, 4)}"
        else:
            step = f"let {shown} = {deeper(value, 2)}"
        if scope.steps is None:
            names["let"] = step
        else:
            scope.steps.append(step)
        return names

    def ways(self, subject, ways, kind, scope, written):
        lines = []
        for pattern, body in ways:
            names = {}
            shown = self.pattern(pattern, kind, names)
            lines.append(f"  {shown} → {deeper(written(body, names), 4)}")
        return f"case {subject} of λ where\n" + "\n".join(lines)

    def bound(self, code, scope, hint="v"):
        if scope.steps is None:
            raise Stops
        self.program.counter += 1
        name = f"{hint}{self.program.counter}"
        scope.steps.append(f"{name} ← {code}")
        return name

    def either(self, source, scope, wanted, pure_writing):
        counter = self.program.counter
        steps = len(scope.steps) if scope.steps is not None else 0
        try:
            return pure_writing(scope.without_steps())
        except Stops:
            self.program.counter = counter
            if scope.steps is None:
                raise
            del scope.steps[steps:]
            return self.bound(self.run(source, scope, wanted), scope)

    def value_if(self, source, scope, wanted):
        def writing(inner):
            parts = [self.value(source.condition, inner, BOOL), self.value(source.yes, inner, wanted), self.value(source.no, inner, wanted)]
            return "(if {} then {} else {})".format(*parts)

        return self.either(source, scope, wanted, writing)

    def value_case(self, source, scope, wanted):
        outcomes = self.outcomes(source.ways)

        def writing(inner):
            kind = Unknown()
            if outcomes:
                self.program.unify(wanted, BOOL, "whether it is accepted")
                whether = f"accepted {bracket(self.value(source.subject, inner, later(kind)))}"
                return f"({whether})" if outcomes == {"Left": "False", "Right": "True"} else f"(not ({whether}))"
            subject = self.value(source.subject, inner, kind)
            return "(" + self.ways(subject, source.ways, kind, inner, lambda body, names: self.value(body, inner.with_names(names), wanted)) + ")"

        return self.either(source, scope, wanted, writing)

    def outcomes(self, ways):
        if not all(isinstance(pattern, Call) and pattern.function in (Name("Left"), Name("Right")) for pattern, _ in ways):
            return None
        found = {pattern.function.name: body.name for pattern, body in ways if isinstance(body, Name)}
        if len(ways) != 2 or sorted(found.values()) != ["False", "True"]:
            raise SystemExit("a case on a result that does not only say whether it is accepted")
        return found

    def value_let(self, source, scope, wanted):
        names = self.let(source, scope)
        step = names.pop("let", None)
        body = self.value(source.body, scope.with_names(names), wanted)
        return f"let\n    {step.removeprefix('let ')}\n  in {body}" if step else body

    def value_do(self, source, scope, wanted):
        return self.bound(self.run(source, scope, wanted), scope)

    def value_later(self, source, scope, wanted):
        inside = Unknown()
        self.program.unify(wanted, later(inside), "a later value")
        return self.run(source.value, scope, inside)

    def value_typed(self, source, scope, wanted):
        self.program.unify(wanted, self.program.kind(source.type, True), "an annotation")
        return self.value(source.value, scope, wanted)

    def value_number(self, source, scope, wanted):
        self.program.unify(wanted, INT, "a number")
        return str(source.value)

    def value_text(self, source, scope, wanted):
        self.program.unify(wanted, STRING, "a text")
        return source.value

    def value_tuple(self, source, scope, wanted):
        if not source.parts:
            self.program.unify(wanted, UNIT, "()")
            return "unit"
        kinds = [Unknown() for _ in source.parts]
        self.program.unify(wanted, pair(*kinds), "a tuple")
        return "(" + " , ".join(self.value(each, scope, kind) for each, kind in zip(source.parts, kinds)) + ")"

    def value_listof(self, source, scope, wanted):
        item = Unknown()
        self.program.unify(wanted, list_of(item), "a list")
        parts = [bracket(self.value(each, scope, item)) for each in source.parts]
        return "(" + " ∷ ".join([*parts, "[]"]) + ")" if parts else "[]"

    def value_field(self, source, scope, wanted):
        kind = Unknown()
        whole = self.value(source.record, scope, kind)
        code, its = self.field(whole, kind, source.name)
        self.program.unify(wanted, its, f"the field {source.name}")
        return code

    def field(self, whole, kind, name):
        kind = settled(kind)
        if isinstance(kind, Unknown):
            sys.exit(f"the record of {name} is not known: {whole}")
        for field_name, its, _ in self.program.records[kind.name]:
            if field_name == name:
                return f"{kind.name}.{FIELDS.get(name, name)} {bracket(whole)}", self.program.kind(its)
        sys.exit(f"{kind.name} has no field {name}")

    def value_record(self, source, scope, wanted):
        kind = settled(wanted)
        given = dict(source.fields)
        if isinstance(kind, Unknown):
            name = next(
                name for name, fields in self.program.records.items()
                if {*given} <= {f for f, _, _ in fields} and {f for f, _, default in fields if not default} <= {*given}
            )
            kind = Made(name)
            self.program.unify(wanted, kind)
        parts = []
        for name, its, default in self.program.records[kind.name]:
            code = self.value(given.get(name, default), scope, self.program.kind(its))
            parts.append(f"{FIELDS.get(name, name)} = {code}")
        return "record { " + " ; ".join(parts) + " }"

    def value_update(self, source, scope, wanted):
        whole = self.value(source.record, scope, wanted)
        kinds = {name: self.program.kind(its) for name, its, _ in self.program.records[settled(wanted).name]}
        parts = [f"{FIELDS.get(name, name)} = {self.value(value, scope, kinds[name])}" for name, value in source.fields]
        return f"record {bracket(whole)} {{ {' ; '.join(parts)} }}"

    def value_binary(self, source, scope, wanted):
        sign, unify = source.sign, self.program.unify
        if sign in ("&&", "||"):
            unify(wanted, BOOL, sign)
            return self.short(source, scope)
        if sign in ("::", "++"):
            item = Unknown()
            unify(wanted, list_of(item), sign)
            left = self.value(source.left, scope, list_of(item) if sign == "++" else item)
            right = self.value(source.right, scope, list_of(item))
            return f"({bracket(left)} {SIGNS.get(sign, sign)} {bracket(right)})"
        if sign in ("==", "/=", "<", "<=", ">", ">="):
            unify(wanted, BOOL, sign)
            kind = Unknown()
            left = self.value(source.left, scope, kind)
            right = self.value(source.right, scope, kind)
            return f"({bracket(left)} {sign} {bracket(right)})"
        if sign == "^":
            unify(wanted, STRING, sign)
            return '""'
        unify(wanted, INT, sign)
        return f"({self.value(source.left, scope, INT)} {sign} {self.value(source.right, scope, INT)})"

    def short(self, source, scope):
        left = self.value(source.left, scope, BOOL)
        try:
            right = self.value(source.right, scope.without_steps(), BOOL)
            return f"({left} {source.sign} {right})"
        except Stops:
            if scope.steps is None:
                raise
        right = bracket(self.run(source.right, scope, BOOL))
        ways = f"{right} else done False" if source.sign == "&&" else f"done True else {right}"
        return self.bound(f"if {left} then {ways}", scope)

    def value_name(self, source, scope, wanted):
        return self.value_call(Call(source, []), scope, wanted)

    def value_call(self, source, scope, wanted):
        if isinstance(source.function, Name) and source.function.name == "force":
            return self.bound(self.value(source.arguments[0], scope, later(wanted)), scope)
        code, kind, runs = self.called(source, scope, wanted)
        kind = settled(kind)
        self.program.unify(kind, wanted, code)
        return self.bound(code, scope) if runs else code

    def value_lambda(self, source, scope, wanted):
        if not isinstance(wanted, Taking):
            kind = Taking([Unknown() for _ in source.patterns], Unknown(), Effect())
            self.program.unify(wanted, kind, "a function")
            wanted = kind
        effect = wanted.effect.root()
        names, shown = {}, []
        for pattern, kind in zip(source.patterns, wanted.taken):
            shown.append(self.pattern(pattern, kind, names))
        inner = scope.with_names(names)
        head = f"λ {' '.join(shown)} → "
        if self.is_run(wanted.given) and effect.runs is None:
            effect.runs = False
        if effect.runs is not True:
            counter = self.program.counter
            try:
                body = self.value(source.body, inner.without_steps(), wanted.given)
                effect.runs = False if effect.runs is None else effect.runs
                return f"({head}{deeper(body)})"
            except Stops:
                self.program.counter = counter
                if effect.runs is False:
                    raise
                effect.runs = True
        return f"({head}{deeper(self.run(source.body, inner, wanted.given))})"

    def closure(self, source, scope, kind):
        program = self.program
        if id(source) not in program.by_lambda:
            base = f"{scope.owner.name}-{kind.lower()}"
            used = sum(each.name.startswith(base) for each in program.closures.values())
            made = Closure(f"{base}{used + 1 if used else ''}", kind, scope.owner.module, [])
            program.by_lambda[id(source)] = made
            program.closures[made.name] = made
        made = program.by_lambda[id(source)]
        reading = {}
        body = self.with_fields(self.inlined(source.body), scope, reading)
        around = {**scope.names, **{name: (name, kind) for name, (_, kind) in reading.items()}}
        free = [each for each in around if each in free_names(Lambda(source.patterns, body))]
        given = [reading[each][0] if each in reading else around[each][0] for each in free]
        made.captured = [(around[each][0], around[each][1]) for each in free]
        names, last = {}, {"Clo": Made("Value"), "Line": Made("Interval"), "Multi": list_of(Made("Value"))}[kind]
        shown = [self.pattern(p, k, names) for p, k in zip(source.patterns, [program.kind(TypeName("Substitution", [])), Made("Context"), last])]
        owner = program.functions["apply" + kind]
        written = self.run(body, Scope({**{each: around[each] for each in free}, **names}, owner), Made("Value"))
        made.clause = self.applied(kind, " ".join([made.name, *(code for code, _ in made.captured)]), shown, written)
        return " ".join([made.name, *map(bracket, given)])

    def inlined(self, source):
        def change(each):
            if isinstance(each, Name) and each.name in INLINED:
                clause = self.program.functions[each.name].source.clauses[0]
                return Lambda(clause.patterns, clause.body)
            if isinstance(each, Call) and isinstance(each.function, Lambda):
                taken = {p.name: a for p, a in zip(each.function.patterns, each.arguments)}
                whole = rewritten(each.function.body, lambda it: taken.get(it.name, it) if isinstance(it, Name) else it)
                rest = each.arguments[len(taken):]
                return Call(whole, rest) if rest else whole
            return each

        return rewritten(source, change)

    def with_fields(self, source, scope, reading):
        def change(each):
            if isinstance(each, Field) and isinstance(each.record, Name) and each.record.name in scope.names:
                code, kind = scope.names[each.record.name]
                if settled(kind).name == "Scope":
                    name = f"{each.record.name}-{each.name}"
                    reading[name] = self.field(code, kind, each.name)
                    return Name(name)
            return each

        return rewritten(source, change)

    def applied(self, kind, made, shown, body):
        return f"apply{kind} (more fuel) {bracket(made)} {' '.join(shown)} = {deeper(body)}"

    def called(self, source, scope, wanted):
        function, arguments = (source.function, source.arguments) if isinstance(source, Call) else (source, [])
        program = self.program
        if isinstance(function, Call):
            return self.called(Call(function.function, [*function.arguments, *arguments]), scope, wanted)
        if isinstance(function, Name):
            name = function.name.removeprefix("Eval.")
            if name in scope.names:
                code, kind = scope.names[name]
                if isinstance(kind, Known):
                    return self.known(kind, arguments, scope, wanted)
                return self.applying(code, kind, arguments, scope)
            if name in STOPS or name in program.left_out:
                if scope.steps is None:
                    raise Stops
                return STOPS.get(name, "stuck"), wanted, True
            if name in program.constructors:
                taken, given = self.constructor(name)
                if len(arguments) < len(taken):
                    given = Taking(taken[len(arguments):], given, Effect(False))
                else:
                    program.unify(given, wanted if settled(given).name == getattr(settled(wanted), "name", None) else given, name)
                codes = [bracket(self.value(each, scope, kind)) for each, kind in zip(arguments, taken)]
                return " ".join([name, *codes]), given, False
            if name in program.functions:
                return self.known(program.functions[name], arguments, scope, wanted)
            if name in program.standard:
                return self.standard(name, arguments, scope, wanted)
            sys.exit(f"{name} is not known in {scope.owner.name}")
        if isinstance(function, Field) and arguments:
            kind = Unknown()
            whole = self.value(function.record, scope, kind)
            code, its = self.field(whole, kind, function.name)
            return self.applying(code, its, arguments, scope)
        if isinstance(source, Call) and not arguments:
            return None
        if isinstance(function, Typed):
            return self.called(Call(function.value, arguments), scope, wanted)
        return None

    def applying(self, code, kind, arguments, scope):
        kind = settled(kind)
        if not arguments:
            return code, kind, False
        if isinstance(kind, Made) and kind.name in CLOSURES:
            return self.known(self.program.functions["apply" + kind.name], [CodeOf(code, kind), *arguments], scope, None)
        if not isinstance(kind, Taking) or len(arguments) != len(kind.taken):
            sys.exit(f"{code} cannot be applied in {scope.owner.name}")
        codes = [bracket(self.value(each, scope, its)) for each, its in zip(arguments, kind.taken)]
        runs = bool(kind.effect.root().runs)
        if runs and scope.steps is None:
            raise Stops
        return " ".join([bracket(code) if code.startswith("λ") else code, *codes]), kind.given, runs

    def known(self, function, arguments, scope, wanted):
        program = self.program
        before = {*scope.owner.calls}
        scope.owner.calls.add(function.name)
        kinds = program.renewed([*function.taken, function.given])
        taken, given = kinds[:-1], kinds[-1]
        if function.name == "afterward":
            kind = wanted if wanted is not None else Unknown()
            codes = [bracket(self.value(each, scope, its)) for each, its in zip(arguments, [taken[0], kind])]
            return " ".join(["afterward", *codes]), kind, False
        if len(arguments) > len(taken):
            kind = settled(given)
            first, rest = arguments[:len(taken)], arguments[len(taken):]
            code, kind, runs = self.known(function, first, scope, wanted)
            return self.applying(code if not runs else self.bound(code, scope), kind, rest, scope)
        if len(arguments) < len(taken):
            rest = settled(given)
            given = (
                Taking([*taken[len(arguments):], *rest.taken], rest.given, rest.effect)
                if isinstance(rest, Taking)
                else Taking(taken[len(arguments):], given, Effect(function.runs))
            )
        if wanted is not None and isinstance(settled(given), Made) and self.agrees(given, wanted):
            program.unify(given, wanted, function.name)
        order = sorted(range(len(arguments)), key=lambda n: isinstance(arguments[n], Lambda))
        try:
            codes = {n: bracket(self.value(arguments[n], scope, taken[n])) for n in order}
        except Stops:
            if scope.steps is None or function.module not in TRANSLATED_BEFORE:
                raise
            scope.owner.calls = before
            return "stuck", given, True
        outside = [scope.names[each][0] for each, _ in function.outside]
        fuel = ["fuel"] if function.fuel else []
        code = " ".join([function.makes and local_name(function.name) or local_name(function.name), *fuel, *outside, *(codes[n] for n in range(len(arguments)))])
        runs = function.runs and len(arguments) == len(taken)
        if runs and scope.steps is None:
            raise Stops
        return code, given, runs and not self.is_run(given)

    def agrees(self, given, wanted):
        given, wanted = settled(given), settled(wanted)
        return isinstance(wanted, Made) and given.name == wanted.name and given.name not in CLOSURES

    def standard(self, name, arguments, scope, wanted):
        program = self.program
        taken, given = program.standard[name]
        kinds = program.renewed([*taken, given])
        taken, given = kinds[:-1], kinds[-1]
        if name == "within":
            return self.run(arguments[1], scope, taken[1]), given, False
        if len(arguments) < len(taken):
            given = Taking(taken[len(arguments):], given, Effect(False))
        elif isinstance(settled(given), Unknown) or self.agrees(given, wanted):
            program.unify(given, wanted, name)
        order = sorted(range(len(arguments)), key=lambda n: isinstance(arguments[n], Lambda) or isinstance(taken[n], Taking))
        codes = {n: bracket(self.value(arguments[n], scope, taken[n])) for n in order}
        runs = any(isinstance(each, Taking) and each.effect.root().runs for each in taken)
        shown = name.replace("List.", "list-").replace("OrdMap.", "map-")
        if name == "require":
            return f"require {codes[0]}", given, False
        if name == "pure":
            return f"done {codes[0]}", given, False
        if runs and scope.steps is None:
            raise Stops
        if name == "each":
            return " ".join([shown, codes[0], codes[1]]), given, False
        return " ".join([shown + ("!" if runs else ""), *(codes[n] for n in range(len(arguments)))]), given, runs

    def value_codeof(self, source, scope, wanted):
        return source.code


CodeOf = heff.node("CodeOf", "code", "kind")


def shown_source(source, runs, inside=False):
    again = lambda each: shown_source(each, runs, True)
    if isinstance(source, LaterType):
        code = f"Run {again(source.type)}"
    elif isinstance(source, TupleType):
        code = " × ".join(map(again, source.parts)) or "Unit"
    elif isinstance(source, Arrow):
        kind = WRITING.closure_type([WRITING.kind(each) for each in source.taken], WRITING.kind(source.given))
        given = shown_source(source.given, runs)
        if runs and not given.startswith("Run "):
            given = f"Run {bracket(given)}"
        code = kind.name if kind else " → ".join([*map(again, source.taken), given])
    else:
        name = {"Result": "Run", "v": "Value", "OrdMap.OrdMap": "OrdMap"}.get(source.name, PLAIN.get(source.name, source.name))
        code = " ".join([name, *([] if source.name in PLAIN else map(again, source.arguments))])
    return bracket(code) if inside else code


def components(names, needs):
    found, number, low, stack, on = [], {}, {}, [], set()

    def visit(name):
        number[name] = low[name] = len(number)
        stack.append(name)
        on.add(name)
        for other in sorted(needs[name], key=names.index):
            if other not in number:
                visit(other)
                low[name] = min(low[name], low[other])
            elif other in on:
                low[name] = min(low[name], number[other])
        if low[name] == number[name]:
            group = []
            while not group or group[-1] != name:
                group.append(stack.pop())
                on.discard(group[-1])
            found.append(sorted(group, key=names.index))

    for name in names:
        if name not in number:
            visit(name)
    return found


WRITING = None


class Translation:
    def __init__(self, sources, left_out, not_structural, running):
        global WRITING
        sys.setrecursionlimit(10000)
        self.program = program = WRITING = Program(sources, left_out, not_structural)
        self.writer = Writer(program)
        last = {"Clo": "Value", "Line": "Interval", "Multi": None}
        for kind, name in last.items():
            taken = [Made(kind), program.kind(TypeName("Substitution", [])), Made("Context"), Made(name) if name else list_of(Made("Value"))]
            known = Known("apply" + kind, "eval", [], taken, Made("Value"), None, runs=True, fuel=True)
            program.functions[known.name] = known
        for name in {*not_structural, *running}:
            if name in program.functions:
                program.functions[name].runs = True
        self.settle()

    def settle(self):
        program = self.program
        while True:
            before = [(each.name, each.runs, each.fuel, each.spends) for each in program.functions.values()]
            program.complaints = []
            for each in [*program.functions.values()]:
                each.calls = set()
            for each in [*program.functions.values()]:
                self.write(each)
            self.fuels()
            after = [(each.name, each.runs, each.fuel, each.spends) for each in program.functions.values()]
            if before == after:
                if program.complaints:
                    sys.exit("\n".join(program.complaints))
                return

    def fuels(self):
        functions = self.program.functions
        names = [*functions]
        needs = {name: {each for each in functions[name].calls if each in functions} for name in names}
        for group in components(names, needs):
            own = len(group) > 1 or group[0] in self.program.not_structural
            outer = any(functions[other].fuel for name in group for other in needs[name] if other not in group)
            for name in group:
                each = functions[name]
                each.fuel = not each.makes and (own or outer)
                each.spends = own and each.fuel and (each.runs or self.program.is_run(each.given))

    def write(self, known):
        self.program.counter = 0
        if known.makes or known.name == "afterward" or known.module in TRANSLATED_BEFORE:
            return
        if known.source is None:
            self.write_applying(known)
            return
        try:
            self.write_clauses(known)
        except Stops:
            known.runs = True
            self.write_clauses(known)

    def write_applying(self, known):
        kind = known.name.removeprefix("apply")
        lines = []
        for each in [*self.program.functions.values()]:
            if each.makes != kind:
                continue
            clause = each.source.clauses[0]
            names = {}
            kinds = [*each.taken, *known.taken[1:]]
            shown = [self.writer.pattern(p, k, names) for p, k in zip(clause.patterns, kinds)]
            body = self.writer.run(clause.body, Scope(names, known), Made("Value"))
            count = len(each.taken)
            made = " ".join([local_name(each.name), *shown[:count]])
            lines.append(self.writer.applied(kind, made, shown[count:], body))
        if kind in ("Clo", "Line", "Multi"):
            lines.append(f"apply{kind} (more fuel) (afterward s f) t ctx v = apply{kind} fuel f (andThen s t) ctx v")
        known.calls.add(known.name)
        for closure in self.program.closures.values():
            if closure.kind == kind:
                lines.append(closure.clause)
        known.code = "\n".join([f"apply{kind} none _ _ _ _ = stuck", *lines])
        self.of_closures(known)

    def of_closures(self, known):
        pass

    def write_clauses(self, known):
        lines = []
        has_run = known.runs or self.program.is_run(known.given)
        outside = [name for name, _ in known.outside]
        for clause in known.source.clauses:
            names = {**known.beside, **{name: (local_name(name), kind) for name, kind in known.outside}}
            shown = [*map(local_name, outside), *(self.writer.pattern(p, k, names) for p, k in zip(clause.patterns, known.taken))]
            names = self.with_local(known, clause, names)
            lines += self.clause(known, clause, shown, names, has_run)
        if known.spends:
            count = len(known.taken) + len(outside)
            lines = [" ".join([local_name(known.name), "none", *["_"] * count, "= stuck"]), *lines]
        known.code = "\n".join(lines)

    def with_local(self, known, clause, names):
        if not clause.local:
            return names
        free = {}
        for each in clause.local:
            found = set()
            for its in each.clauses:
                found |= free_names(its.body, pattern_names(*its.patterns)) | {n for inner in its.local for c in inner.clauses for n in free_names(c.body, pattern_names(*c.patterns))}
            free[each.name] = found
        changed = True
        while changed:
            changed = False
            for name in free:
                more = set().union(free[name], *(free[other] for other in free if other in free[name]))
                changed, free[name] = changed or more != free[name], more
        made = dict(names)
        for each in clause.local:
            outside = [(name, names[name][1]) for name in names if name in free[each.name] and not isinstance(names[name][1], Known)]
            full = f"{known.name}-{each.name}"
            if full in self.program.functions:
                self.program.functions[full].outside = outside
            else:
                self.program.declare(known.module, each, outside, full)
                self.program.functions[full].generic = known.generic
            made[each.name] = (full, self.program.functions[full])
        beside = {each.name: made[each.name] for each in clause.local}
        for each in clause.local:
            self.program.functions[f"{known.name}-{each.name}"].beside = {**known.beside, **beside}
        return made

    def clause(self, known, clause, shown, names, has_run):
        head = [local_name(known.name), *(["(more fuel)" if known.spends else "fuel"] if known.fuel else [])]
        writer = self.writer

        def body(source, its):
            scope = Scope(its, known)
            return writer.run(source, scope, known.given) if has_run else writer.value(source, scope, known.given)

        source = clause.body
        if isinstance(source, Case) and isinstance(source.subject, Tuple) and all(each in clause.patterns for each in source.subject.parts):
            return self.clauses_by_parts(clause, shown, names, head, body)
        if isinstance(source, Case) and isinstance(source.subject, Name) and Name(source.subject.name) in clause.patterns:
            subject = source.subject.name
            at = len(known.outside) + clause.patterns.index(source.subject)
            kind = names[subject][1]
            lines = []
            for pattern, way in source.ways:
                inner = {}
                written = writer.pattern(pattern, kind, inner)
                used = subject in free_names(way) or any(subject == name for each in names.values() if isinstance(each[1], Known) for name, _ in each[1].outside)
                if isinstance(pattern, Name) and pattern.name[0].islower():
                    inner = {pattern.name: (local_name(subject), kind)}
                    written = local_name(subject)
                elif used:
                    written = local_name(subject) if written == "_" else f"{local_name(subject)}@{written}"
                patterns = [*shown[:at], written, *shown[at + 1:]]
                lines.append(" ".join([*head, *patterns]) + " = " + deeper(body(way, {**names, **inner})))
            return lines
        return [" ".join([*head, *shown]) + " = " + deeper(body(source, names))]

    def clauses_by_parts(self, clause, shown, names, head, body):
        lines = []
        for pattern, way in clause.body.ways:
            inner, patterns = {}, [*shown]
            for n, subject in enumerate(clause.body.subject.parts):
                part = pattern.parts[n] if isinstance(pattern, Tuple) else pattern
                written = self.writer.pattern(part, names[subject.name][1], inner)
                name = local_name(subject.name)
                used = subject.name in free_names(way)
                patterns[clause.patterns.index(subject)] = (name if written == "_" else f"{name}@{written}") if used else written
            lines.append(" ".join([*head, *patterns]) + " = " + deeper(body(way, {**names, **inner})))
        return lines

    def signature(self, known):
        source = known.source.type if known.source else None
        while isinstance(source, ForAll):
            source = source.type
        running = known.module in ("eval", "conversion", "check")
        if source is None:
            parts = [f"{known.taken[0].name}", "Substitution", "Context", shown_type(known.taken[3], True), "Run Value"]
        else:
            whole = shown_source(source, False)
            if isinstance(source, Arrow):
                count = len(known.taken)
                parts = [shown_source(each, running, True) for each in source.taken[:count]]
                rest = source.taken[count:]
                given = shown_source(Arrow(rest, source.given) if rest else source.given, running)
            else:
                parts, given = [], whole
            if isinstance(known.given, Taking):
                given = shown_type(known.given)
            elif known.runs and not self.program.is_run(known.given):
                given = f"Run {bracket(given)}"
            parts.append(given)
        outside = [shown_type(kind, True) for _, kind in known.outside]
        generic = [f"{{{' '.join(known.generic)} : Set}}"] if known.generic else []
        return f"{local_name(known.name)} : " + " → ".join([*generic, *(["Fuel"] if known.fuel else []), *outside, *parts])

    def functions(self, module):
        functions = self.program.functions
        names = [name for name, each in functions.items() if each.module == module and not each.makes and name != "afterward"]
        needs = {name: {each for each in functions[name].calls if each in names} for name in names}
        shown = []
        for group in components(names, needs):
            signatures = [self.signature(functions[name]) for name in group]
            codes = [functions[name].code for name in group]
            if len(group) == 1:
                shown.append(signatures[0] + "\n" + codes[0])
            else:
                shown += ["\n".join(signatures), *codes]
        return "\n\n".join(shown)

    def types(self, module):
        program = self.program
        found = [(each.name, each) for its, each in program.types if its == module]
        found = [(PLAIN.get(name, name), each) for name, each in found]
        if module == "value":
            found += [(kind, None) for kind in CLOSURES]
        names = [name for name, _ in found]
        written = {name: self.type(name, each) for name, each in found}
        needs = {name: {other for other in names if other in written[name][1]} for name in names}
        shown = []
        for group in components(names, needs):
            if len(group) == 1:
                shown.append(written[group[0]][2])
            else:
                shown.append("\n".join(written[name][0] for name in group))
                shown += [written[name][3] for name in group]
        return "\n\n".join(shown)

    def type(self, name, each):
        program = self.program
        if each is None:
            lines = ["  afterward : Substitution → {0} → {0}".format(name)]
            words = {name}
            for known in program.functions.values():
                if known.makes == name:
                    source = known.source.type
                    parts = [shown_source(its, True, True) for its in source.taken[:len(known.taken)]]
                    lines.append(f"  {local_name(known.name)} : " + " → ".join([*parts, name]))
            for closure in program.closures.values():
                if closure.kind == name:
                    lines.append(f"  {closure.name} : " + " → ".join([*(shown_type(kind, True) for _, kind in closure.captured), name]))
            head, body = f"data {name}", "\n".join(lines)
            return self.typed(head, "", body, "data")
        parameters = [p for p in each.parameters if p != "v"]
        given = f" ({' '.join(parameters)} : Set)" if parameters else ""
        if isinstance(each, Data):
            result = " ".join([name, *parameters])
            lines = ["  {} : {}".format(way, " → ".join([*(shown_source(its, False, True) for its in kinds), result])) for way, kinds in each.ways]
            made = self.typed(f"data {name}", given, "\n".join(lines), "data")
            if "Equality" in each.derived:
                made = (*made[:2], made[2] + compared(name, each.ways), made[3])
            return made
        if isinstance(each.type, RecordType):
            lines = ["  field", *(f"    {FIELDS.get(field_name, field_name)} : {shown_source(kind, False)}" for field_name, kind, _ in each.type.fields)]
            return self.typed(f"record {name}", given, "\n".join(lines), "record")
        code = f"{name} : {'Set → ' * len(parameters)}Set\n{' '.join([name, *parameters])} = {shown_source(each.type, False)}"
        return code, set(code.replace("(", " ").replace(")", " ").split()) - {name}, code, code

    def typed(self, head, given, body, word):
        used = set(body.replace("(", " ").replace(")", " ").split())
        inductive = "  inductive\n" if word == "record" else ""
        return f"{head}{given} : Set", used, f"{head}{given} : Set where\n{body}", f"{head}{' ' + given.strip().split(' : ')[0][1:] if given else ''} where\n{inductive}{body}"


def compared(name, ways):
    equal, same = [], []
    for way, arguments in ways:
        left, right = ([f"{side}{n}" for n in range(len(arguments))] for side in "xy")
        shape = lambda names: bracket(" ".join([way, *names]))
        kinds = [getattr(each, "name", "") for each in arguments]
        if any(kind != name for kind in kinds) or len(arguments) > 1:
            sys.exit(f"{name} cannot be compared")
        test = f"equal {left[0]} {right[0]}" if arguments else "True"
        proof = f"cong {way} (equal-same {left[0]} {right[0]} e)" if arguments else "refl"
        equal.append(f"    equal {shape(left)} {shape(right)} = {test}")
        same.append(f"    equal-same {shape(left)} {shape(right)} e = {proof}")
    return "\n" + "\n".join([
        "",
        "instance",
        f"  eq-{name} : Eq {name}",
        f"  eq-{name} = record {{ _==_ = equal ; same = equal-same }}",
        "    where",
        f"    equal : {name} → {name} → Bool",
        *equal,
        *(["    equal _ _ = False"] if len(ways) > 1 else []),
        f"    equal-same : (x y : {name}) → equal x y ≡ True → x ≡ y",
        *same,
    ])
