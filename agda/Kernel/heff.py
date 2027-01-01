import re
import sys
from dataclasses import dataclass, field

TOKEN = re.compile(
    r"""(?P<space>[ \n]+)
      | (?P<text>"(?:[^"\\]|\\.)*")
      | (?P<number>\d+)
      | (?P<field>(?<=[\w)}])\.[a-z]\w*)
      | (?P<name>[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)?)
      | (?P<sign>->|<-|::|\+\+|&&|\|\||==|/=|<=|>=|[\\~$^=<>|:,()\[\]{}+\-*/%])""",
    re.X,
)
WORDS = {"case", "of", "let", "in", "if", "then", "else", "do", "where", "mutual", "data", "type", "deriving", "import", "module"}
RIGHT, LEFT = "right", "left"
OPERATORS = {
    "$": (0, RIGHT),
    "||": (2, RIGHT),
    "&&": (3, RIGHT),
    **{sign: (4, LEFT) for sign in ("==", "/=", "<", "<=", ">", ">=")},
    "::": (5, RIGHT),
    "++": (5, RIGHT),
    "^": (5, RIGHT),
    "+": (6, LEFT),
    "-": (6, LEFT),
    "*": (7, LEFT),
    "/": (7, LEFT),
    "%": (7, LEFT),
}


@dataclass
class Token:
    kind: str
    text: str
    column: int
    begins_line: bool
    line: int


@dataclass
class Node:
    pass


def node(name, *fields):
    return dataclass(type(name, (Node,), {"__annotations__": {each: object for each in fields}}))


Name = node("Name", "name")
Number = node("Number", "value")
Text = node("Text", "value")
Call = node("Call", "function", "arguments")
Field = node("Field", "record", "name")
Lambda = node("Lambda", "patterns", "body")
Case = node("Case", "subject", "ways")
If = node("If", "condition", "yes", "no")
Let = node("Let", "pattern", "type", "value", "body")
Do = node("Do", "steps")
Draw = node("Draw", "pattern", "value")
Tuple = node("Tuple", "parts")
ListOf = node("ListOf", "parts")
Record = node("Record", "fields")
Update = node("Update", "record", "fields")
Later = node("Later", "value")
Typed = node("Typed", "value", "type")
Binary = node("Binary", "sign", "left", "right")

TypeName = node("TypeName", "name", "arguments")
Arrow = node("Arrow", "taken", "given")
TupleType = node("TupleType", "parts")
RecordType = node("RecordType", "fields")
LaterType = node("LaterType", "type")
ForAll = node("ForAll", "names", "type")

Alias = node("Alias", "name", "parameters", "type")
Data = node("Data", "name", "parameters", "ways", "derived")


@dataclass
class Function(Node):
    name: str
    type: object
    clauses: list = field(default_factory=list)
    mutual: bool = False


@dataclass
class Clause(Node):
    patterns: list
    body: object
    local: list


def tokens(text):
    found, at, line, start = [], 0, 1, 0
    fresh = True
    while at < len(text):
        matched = TOKEN.match(text, at)
        if not matched:
            sys.exit(f"line {line}: cannot read {text[at:at + 20]!r}")
        kind = matched.lastgroup
        if kind == "space":
            lines = matched[0].count("\n")
            if lines:
                line += lines
                start = at + matched[0].rindex("\n") + 1
                fresh = True
        else:
            shown = "word" if matched[0] in WORDS else kind
            found.append(Token(shown, matched[0], at - start, fresh, line))
            fresh = False
        at = matched.end()
    return [*found, Token("end", "", -1, True, line)]


class Parser:
    def __init__(self, text):
        self.tokens = tokens(text)
        self.at = 0
        self.columns = [-1]

    @property
    def token(self):
        token = self.tokens[self.at]
        if token.kind != "end" and token.begins_line and token.column <= self.columns[-1]:
            return Token("stop", "", token.column, True, token.line)
        return token

    def fail(self, wanted):
        token = self.tokens[self.at]
        sys.exit(f"line {token.line}: expected {wanted}, but found {token.text!r}")

    def sees(self, *texts):
        if texts in (("then",), ("else",), ("in",)):
            return self.tokens[self.at].text == texts[0]
        return self.token.kind in ("sign", "word") and self.token.text in texts

    def take(self, *texts):
        if not self.sees(*texts):
            self.fail(" or ".join(texts))
        self.at += 1
        return self.tokens[self.at - 1].text

    def accept(self, *texts):
        return self.take(*texts) if self.sees(*texts) else None

    def name(self):
        if self.token.kind != "name":
            self.fail("a name")
        self.at += 1
        return self.tokens[self.at - 1].text

    def within(self, column, reading):
        self.columns.append(column)
        result = reading()
        self.columns.pop()
        return result

    def block(self, reading):
        first = self.token
        if first.kind in ("stop", "end"):
            self.fail("a block")
        found = []
        while True:
            token = self.tokens[self.at]
            found.append(self.within(token.column, self.skipping_start(reading)))
            token = self.token
            if token.kind in ("stop", "end") or token.text == "where" or token.column != first.column or not token.begins_line:
                return found

    def skipping_start(self, reading):
        def read():
            self.tokens[self.at].begins_line = False
            return reading()

        return read

    def enclosed(self, opening, closing, reading):
        self.take(opening)
        self.columns.append(-1)
        found = []
        while not self.sees(closing):
            found.append(reading())
            if not self.accept(","):
                break
        self.take(closing)
        self.columns.pop()
        return found

    def type(self):
        if self.sees("{") and self.any_type_follows():
            names = self.enclosed("{", "}", self.implicit)[0]
            self.take("->")
            return ForAll(names, self.type())
        taken = self.type_applied()
        if self.accept("->"):
            rest = self.type()
            if isinstance(rest, Arrow):
                return Arrow([taken, *rest.taken], rest.given)
            return Arrow([taken], rest)
        return taken

    def any_type_follows(self):
        at = self.at + 1
        while self.tokens[at].kind == "name":
            at += 1
        return [each.text for each in self.tokens[at:at + 4]] == [":", "Type", "}", "->"]

    def implicit(self):
        names = [self.name()]
        while not self.sees(":"):
            names.append(self.name())
        self.take(":")
        self.type()
        return names

    def type_applied(self):
        if self.token.kind != "name":
            return self.type_atom()
        name, arguments = self.name(), []
        while self.token.kind == "name" or self.sees("(", "{", "~"):
            arguments.append(self.type_atom())
        return TypeName(name, arguments)

    def type_atom(self):
        if self.accept("~"):
            return LaterType(self.type_atom())
        if self.sees("("):
            parts = self.enclosed("(", ")", self.type)
            return parts[0] if len(parts) == 1 else TupleType(parts)
        if self.sees("{"):
            return RecordType(self.enclosed("{", "}", self.type_field))
        return TypeName(self.name(), [])

    def type_field(self):
        name = self.name()
        self.take(":")
        kind = self.type()
        return name, kind, self.expression() if self.accept("=") else None

    def expression(self):
        return self.binary(0)

    def binary(self, level):
        left = self.applied()
        while self.token.kind == "sign" and self.token.text in OPERATORS:
            strength, side = OPERATORS[self.token.text]
            if strength < level:
                break
            sign = self.take(self.token.text)
            right = self.binary(strength if side == RIGHT else strength + 1)
            left = Call(left, [right]) if sign == "$" else Binary(sign, left, right)
        return left

    def applied(self):
        if self.sees("\\", "case", "if", "let", "do"):
            return self.open_ended()
        function, arguments = self.atom(), []
        while self.starts_atom():
            arguments.append(self.atom())
        if self.sees("\\", "do"):
            arguments.append(self.open_ended())
        return Call(function, arguments) if arguments else function

    def starts_atom(self):
        return self.token.kind in ("name", "number", "text") or self.sees("(", "[", "{", "~")

    def atom(self):
        found = self.bare_atom()
        while self.token.kind == "field":
            found = Field(found, self.token.text[1:])
            self.at += 1
        return found

    def bare_atom(self):
        token = self.token
        if token.kind == "number":
            self.at += 1
            return Number(int(token.text))
        if token.kind == "text":
            self.at += 1
            return Text(token.text)
        if token.kind == "name":
            self.at += 1
            first, dot, rest = token.text.partition(".")
            if dot and first[0].islower():
                return Field(Name(first), rest)
            return Name(token.text)
        if self.accept("~"):
            return Later(self.atom())
        if self.sees("("):
            parts = self.enclosed("(", ")", self.typed)
            return parts[0] if len(parts) == 1 else Tuple(parts)
        if self.sees("["):
            return ListOf(self.enclosed("[", "]", self.expression))
        if self.sees("{"):
            return self.record()
        self.fail("an expression")

    def typed(self):
        found = self.expression()
        return Typed(found, self.type()) if self.accept(":") else found

    def record(self):
        ahead = self.tokens[self.at + 2]
        if ahead.text == "=":
            return Record(self.enclosed("{", "}", self.record_field))
        self.take("{")
        self.columns.append(-1)
        whole = self.expression()
        self.take("|")
        fields = [self.record_field()]
        while self.accept(",", "|"):
            fields.append(self.record_field())
        self.take("}")
        self.columns.pop()
        return Update(whole, fields)

    def record_field(self):
        name = self.name()
        self.take("=")
        return name, self.expression()

    def open_ended(self):
        if self.accept("\\"):
            patterns = [self.atom()]
            while not self.sees("->"):
                patterns.append(self.atom())
            self.take("->")
            return Lambda(patterns, self.expression())
        if self.accept("case"):
            subject = self.expression()
            self.take("of")
            return Case(subject, self.block(self.way))
        if self.accept("if"):
            condition = self.expression()
            self.take("then")
            yes = self.expression()
            self.take("else")
            return If(condition, yes, self.expression())
        if self.accept("let"):
            pattern, kind, value = self.binding()
            self.take("in")
            return Let(pattern, kind, value, self.expression())
        self.take("do")
        return Do(self.block(self.step))

    def way(self):
        pattern = self.expression()
        self.take("->")
        return pattern, self.expression()

    def binding(self):
        pattern = self.atom()
        kind = self.type() if self.accept(":") else None
        self.take("=")
        return pattern, kind, self.expression()

    def step(self):
        if self.accept("let"):
            pattern, kind, value = self.binding()
            return Let(pattern, kind, value, None)
        found = self.expression()
        return Draw(found, self.expression()) if self.accept("<-") else found

    def functions(self, mutual=False):
        named, order = {}, []

        def read():
            if self.accept("mutual"):
                for each in self.block_functions(True):
                    named[each.name] = each
                    order.append(each)
                return
            if self.accept("data"):
                order.append(self.data())
                return
            if self.accept("type"):
                order.append(self.alias())
                return
            self.equation_or_signature(named, order, mutual)

        self.block(read)
        return order

    def block_functions(self, mutual=False):
        return self.functions(mutual)

    def equation_or_signature(self, named, order, mutual):
        names = [self.name()]
        while self.accept(","):
            names.append(self.name())
        if self.accept(":"):
            kind = self.type()
            for name in names:
                named[name] = Function(name, kind, mutual=mutual)
                order.append(named[name])
            return
        patterns = []
        while not self.sees("="):
            patterns.append(self.atom())
        self.take("=")
        body = self.expression()
        local = self.block_functions() if self.accept("where") else []
        named[names[0]].clauses.append(Clause(patterns, body, local))

    def alias(self):
        name, parameters = self.name(), []
        while not self.sees("="):
            parameters.append(self.name())
        self.take("=")
        return Alias(name, parameters, self.type())

    def data(self):
        name, parameters = self.name(), []
        while not self.sees("="):
            parameters.append(self.name())
        self.take("=")
        ways = [self.constructor()]
        while self.accept("|"):
            ways.append(self.constructor())
        derived = self.enclosed("(", ")", self.name) if self.accept("deriving") else []
        return Data(name, parameters, ways, derived)

    def constructor(self):
        name, arguments = self.name(), []
        while self.token.kind == "name" or self.sees("(", "{", "~"):
            arguments.append(self.type_atom())
        return name, arguments


def read_module(text):
    lines = text.split("\n")
    start = next(n for n, line in enumerate(lines) if re.match(r"(data|type|mutual|[a-z]\w*(, \w+)* :)", line))
    parser = Parser("\n" * start + "\n".join(lines[start:]))
    found = parser.functions()
    if parser.tokens[parser.at].kind != "end":
        parser.fail("the end")
    return found
