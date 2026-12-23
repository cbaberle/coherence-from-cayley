#!/usr/bin/env python3
"""Fail if the development assumes more than it says.

    python3 src/tools/check_axioms.py [SRC]

Reads every module reachable from the two entry points, without comments,
and reports: postulates outside the list below, holes, options outside the
list below, and pragmas that switch off a check or change evaluation.
It reads text only; that the modules typecheck is Agda's business.
"""
import os, re, sys

POSTULATES = {                       # module -> the names it may postulate
    "Cayley.Axioms.Univalence": {"funext-isEquiv", "univalence"},
    "Cayley.Axioms.Parametricity": {"PA"},
    "Cayley.Axioms.OuterFunext": {"funextᶠ"},
}
# --save-metas only changes what Agda writes to its interface files.
OPTIONS = {"--without-K", "--two-level", "--lossy-unification", "--save-metas"}
VALUED = {"--termination-depth"}     # these take a number, as =N
PRAGMAS = {"OPTIONS", "BUILTIN", "INLINE", "NOINLINE", "DISPLAY"}
ENTRY = ["Everything", "EverythingMeta"]

TOKEN = re.compile(r'\{-#.*?#-\}|\{-|-\}|(?<![^\s(){};.@"])--+(?=[\s(){};.@"]|$)[^\n]*|"(?:\\.|[^"\\\n])*"', re.S)

def strip(text):
    """Blank out comments and strings; return the code and its pragmas."""
    out, pragmas, depth, pos = [], [], 0, 0
    blank = lambda s: re.sub(r'[^\n]', ' ', s)
    while True:
        m = TOKEN.search(text, pos)
        if depth:                    # inside a block comment: only braces count
            m = re.compile(r'\{-|-\}').search(text, pos)
        if not m:
            out.append(blank(text[pos:]) if depth else text[pos:]); break
        out.append(blank(text[pos:m.start()]) if depth else text[pos:m.start()])
        t = m.group()
        if t == '{-': depth += 1
        elif t == '-}': depth = max(0, depth - 1)
        elif t.startswith('{-#'): pragmas.append((text.count('\n', 0, m.start()) + 1, t))
        out.append(blank(t)); pos = m.end()
    return ''.join(out), pragmas

def postulated(code):
    """(line, name) for every name declared in a postulate block."""
    lines = code.split('\n'); i = 0
    while i < len(lines):
        m = re.match(r'(\s*)(?:private\s+|abstract\s+|instance\s+)*postulate(?=\s|$)(.*)', lines[i])
        if not m: i += 1; continue
        base, rest, j, first = len(m.group(1)), m.group(2), i, None
        if rest.strip(): yield i + 1, rest.split(':')[0].strip()
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or len(lines[j]) - len(lines[j].lstrip()) > base):
            s = lines[j]
            if s.strip():
                ind = len(s) - len(s.lstrip())
                if first is None and not rest.strip(): first = ind
                if ind == first: yield j + 1, s.split(':')[0].strip()
            j += 1
        i = j

def main():
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    todo, seen, bad, found = list(ENTRY), set(), [], {}
    while todo:
        mod = todo.pop()
        if mod in seen: continue
        seen.add(mod)
        path = os.path.join(root, *mod.split('.')) + '.agda'
        with open(path, encoding='utf8') as f: code, pragmas = strip(f.read())
        todo += [m for m in re.findall(r'(?<!\S)import\s+(\S+)', code) if not m.startswith('Agda.')]
        for ln, names in postulated(code):
            for n in names.split():
                if n in POSTULATES.get(mod, ()): found.setdefault(mod, set()).add(n)
                else: bad.append(f"{path}:{ln}: postulate {n}")
        for ln, l in enumerate(code.split('\n'), 1):
            if re.search(r'(?<![^\s(){};])\?(?![^\s(){};])|\{!', l): bad.append(f"{path}:{ln}: hole")
            if re.search(r'(?<![^\s(){};])primTrustMe\b', l): bad.append(f"{path}:{ln}: primTrustMe")
            if re.match(r'\s*(open\s+)?import\s+Agda\.Builtin\.TrustMe', l): bad.append(f"{path}:{ln}: TrustMe")
        for ln, p in pragmas:
            w = p[3:-3].split()
            if not w or w[0] not in PRAGMAS: bad.append(f"{path}:{ln}: pragma {p}")
            elif w[0] == 'OPTIONS':
                for o in w[1:]:
                    if o not in OPTIONS and o.split('=')[0] not in VALUED: bad.append(f"{path}:{ln}: option {o}")
    for m, ns in POSTULATES.items():
        for n in ns - found.get(m, set()): bad.append(f"{m}: expected postulate {n} not found")
    for b in sorted(bad): print(b)
    print(f"{len(seen)} modules; postulates: " + ', '.join(f"{m}.{n}" for m in sorted(found) for n in sorted(found[m])))
    print("FAILED" if bad else "OK")
    sys.exit(bool(bad))

main()
