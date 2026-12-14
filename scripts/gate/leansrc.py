"""Lean source policy for automatically mergeable contributions.

Lean elaboration can execute code, so a contribution that the manager may
merge automatically must be plain mathematics: definitions, theorems,
instances and proofs, using only existing tactics and attributes. Anything
that can run new code at elaboration time, add axioms, change how later
files parse, or bypass the kernel is reported, and the PR goes to the owner.

This is a conservative, deterministic filter, not a proof of safety. It errs
towards false alarms: code that cannot be classified is reported.
"""
import re

ALLOWED_IMPORTS = ("Init", "Std", "Batteries", "Mathlib", "Collatz", "obstructions", "Sieve")

# `#` commands that only inspect.
ALLOWED_HASH = {"#check", "#print", "#reduce", "#exit", "#guard_msgs", "#help", "#synth", "#where"}

# set_option names (exact or prefix followed by a dot).
ALLOWED_OPTIONS = ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize",
                   "linter", "autoImplicit", "relaxedAutoImplicit", "pp", "trace", "profiler",
                   "push_neg.use_distrib", "warningAsError", "exponentiation.threshold")

# Attributes that only tag existing code paths (simp sets, extensionality, ...).
ALLOWED_ATTRS = {"simp", "simps", "ext", "reducible", "irreducible", "semireducible", "instance", "inline",
                 "specialize", "elab_as_elim", "refl", "symm", "trans", "gcongr", "mono", "norm_cast",
                 "push_cast", "nolint", "deprecated", "induction_eliminator", "cases_eliminator", "congr",
                 "match_pattern", "default_instance", "grind", "aesop", "fun_prop", "bound", "positivity_ext_off",
                 "zify_simps", "qify_simps", "field_simps", "mfld_simps", "ring_nf", "local", "scoped"}

# Reserved keywords: reported as whole tokens.
KEYWORDS = {
    "axiom": "new axiom", "sorry": "sorry", "admit": "admit", "prelude": "prelude",
    "initialize": "initialize", "builtin_initialize": "initialize",
    "run_cmd": "run_cmd", "run_elab": "run_elab", "run_meta": "run_meta", "run_tac": "run_tac",
    "elab": "elaborator", "elab_rules": "elaborator", "macro": "macro", "macro_rules": "macro",
    "syntax": "syntax extension", "declare_syntax_cat": "syntax extension", "notation": "notation",
    "infix": "notation", "infixl": "notation", "infixr": "notation", "prefix": "notation",
    "postfix": "notation", "binder_predicate": "notation", "implemented_by": "implemented_by",
    "extern": "extern", "native_decide": "native_decide",
}
# Names reported when they are any component of a dotted identifier.
COMPONENTS = {
    "IO": "IO", "EIO": "IO", "BaseIO": "IO", "MetaM": "meta code", "TermElabM": "meta code",
    "CommandElabM": "meta code", "TacticM": "meta code", "CoreM": "meta code", "MacroM": "meta code",
    "ofReduceBool": "compiler trust", "ofReduceNat": "compiler trust", "trustCompiler": "compiler trust",
}
# Substrings that are reported wherever they occur in an identifier.
FORBIDDEN_FRAGMENTS = [("unsafe", "unsafe code"), ("Unsafe", "unsafe code"), ("native", "native code"),
                       ("Lean.Elab", "meta code"), ("Lean.Meta", "meta code"), ("Lean.Compiler", "meta code"),
                       ("Lean.Environment", "environment access"), ("addDecl", "environment access"),
                       ("Lean.Parser", "parser access"), ("System.", "system access"),
                       ("debug.", "debug option")]

IDENT = r"[A-Za-z_À-῿℀-⅏ᵉC-ᵙFα-ωΑ-Ω][A-Za-z0-9_'!?À-῿℀-⅏α-ωΑ-Ω.]*"


class LexError(Exception):
    pass


def strip_comments(src):
    """Return the code with comments blanked out (newlines kept).

    String literals, raw strings, char literals and «quoted identifiers» are
    kept as code (their text is still scanned, which only adds false alarms),
    but comment markers inside them are not treated as comments."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        two = src[i:i + 2]
        if two == "--":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif two == "/-":
            depth, j = 1, i + 2
            while j < n and depth:
                if src[j:j + 2] == "/-":
                    depth, j = depth + 1, j + 2
                elif src[j:j + 2] == "-/":
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise LexError("unterminated block comment")
            out.append("".join("\n" if ch == "\n" else " " for ch in src[i:j]))
            i = j
        elif c == '"' or (c == "r" and re.match(r'r#*"', src[i:]) and (i == 0 or not re.match(r"[\w'.]", src[i - 1]))):
            if c == "r":
                hashes = len(re.match(r'r(#*)"', src[i:]).group(1))
                end = '"' + "#" * hashes
                j = src.find(end, i + 2 + hashes)
                if j < 0:
                    raise LexError("unterminated raw string")
                j += len(end)
            else:
                j = i + 1
                while j < n and src[j] != '"':
                    j += 2 if src[j] == "\\" else 1
                if j >= n:
                    raise LexError("unterminated string")
                j += 1
            out.append(src[i:j])
            i = j
        elif c == "«":
            j = src.find("»", i)
            if j < 0:
                raise LexError("unterminated quoted identifier")
            out.append(src[i:j + 1])
            i = j + 1
        elif c == "'" and (i == 0 or not re.match(r"[\w'.!?À-￿]", src[i - 1])) \
                and re.match(r"'(?:\\.|[^\\'\n])'", src[i:]):
            m = re.match(r"'(?:\\.|[^\\'\n])'", src[i:])
            out.append(m.group(0))
            i += len(m.group(0))
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _words(code):
    # `#cmd` counts only at the start of a line; elsewhere `#s` is notation (Finset.card).
    return re.finditer(IDENT + r"|(?m:^[ \t]*#[A-Za-z_]+)|@\[", code)


def check(path, src):
    """Return a list of findings (strings). Empty means the file is plain mathematics."""
    findings = []
    try:
        code = strip_comments(src)
    except LexError as e:
        return [f"{path}: cannot lex ({e})"]
    lines = code.split("\n")

    def where(pos):
        return f"{path}:{code.count(chr(10), 0, pos) + 1}"

    for m in _words(code):
        tok = m.group(0).strip()
        if tok.startswith("#"):
            if tok not in ALLOWED_HASH:
                findings.append(f"{where(m.start())}: command {tok}")
            continue
        if tok == "@[":
            continue
        if tok in KEYWORDS:
            findings.append(f"{where(m.start())}: {KEYWORDS[tok]}")
            continue
        for part in tok.split("."):
            if part in COMPONENTS:
                findings.append(f"{where(m.start())}: {COMPONENTS[part]} ({tok})")
                break
        for frag, what in FORBIDDEN_FRAGMENTS:
            if frag in tok:
                findings.append(f"{where(m.start())}: {what} ({tok})")
                break
    # imports
    for k, line in enumerate(lines, 1):
        m = re.match(r"\s*import\s+(.*)", line)
        if m:
            for mod in m.group(1).split():
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*", mod) or \
                        mod.split(".")[0] not in ALLOWED_IMPORTS:
                    findings.append(f"{path}:{k}: import {mod}")
    # set_option
    for m in re.finditer(r"\bset_option\s+([^\s]+)", code):
        opt = m.group(1)
        if not any(opt == a or opt.startswith(a + ".") for a in ALLOWED_OPTIONS):
            findings.append(f"{where(m.start())}: set_option {opt}")
    # attributes: @[...] and `attribute [...]`
    for m in re.finditer(r"@\[([^\]]*)\]|\battribute\s*\[([^\]]*)\]", code):
        body = m.group(1) if m.group(1) is not None else m.group(2)
        for entry in _split_attrs(body):
            words = entry.replace("-", " ").split()
            while words and words[0] in ("local", "scoped"):
                words = words[1:]
            if not words:
                continue
            name = re.match(r"[A-Za-z_][A-Za-z0-9_.]*", words[0])
            name = name.group(0) if name else words[0]
            if name not in ALLOWED_ATTRS:
                findings.append(f"{where(m.start())}: attribute {name}")
    return findings


def _split_attrs(body):
    depth, cur, parts = 0, [], []
    for ch in body:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur).strip())
    return [p for p in parts if p]
