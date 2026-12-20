#!/usr/bin/env python3
"""Enforce the repository's source, statement and axiom policy.

This guard is not Comparator and not an independent kernel. It checks:

1. every Lean file outside `.lake` and `.git` (library, Challenge, Solution), with comments and
   string literals masked, for placeholders and proof-bypass constructs; `Challenge.lean` may
   contain exactly its thirteen inthirteentional placeholders, each the whole body of one compared theorem;
2. that `Solution.lean` states the thirteen compared theorems with exactly the statements of
   `Challenge.lean` and proves each by its proof in `RestrictedAP/Proof/`, that the frozen
   theorems in `RestrictedAP/Frozen` have the same statements and proofs, and that
   `RestrictedAP/Frozen/Definitions.lean` has the imports of `Challenge.lean` and repeats its text
   from `@[expose] public noncomputable section` to the end of the last definition byte for byte,
   and nothing else (so that the twenty-two definitions elaborate to the same terms);
3. that `comparator.json` names exactly the thirteen compared theorems and permits only `propext`,
   `Classical.choice` and `Quot.sound`;
4. unless `--source-only` is given: the transitive axioms of the audited declarations, by Lean's
   `#print axioms` on the built project (run `lake build` first).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
CHALLENGE = ROOT / "Challenge.lean"
SOLUTION = ROOT / "Solution.lean"
FROZEN = ROOT / "RestrictedAP" / "Frozen"
COMPARATOR_CONFIG = ROOT / "comparator.json"
NAMESPACE = "RestrictedAP"

# Compared theorem (short name) -> the frozen file that states and proves it.
CHALLENGE_THEOREMS = {
    "restricted_three_ap_bound": "ThreeAPBound.lean",
    "restricted_kap_bound_quasipoly": "KAPBoundQuasipoly.lean",
    "restricted_four_ap_bound_polynomial": "FourAPBoundPolynomial.lean",
    "restricted_kap_bound_tower": "KAPBoundTower.lean",
    "local_cube_inequality": "LocalCubeInequality.lean",
    "polynomial_constant_partition": "PolynomialConstantPartition.lean",
    "small_alphabet_obstruction": "SmallAlphabetObstruction.lean",
    "restricted_kap_bound_quasipoly_unconditional": "KAPBoundQuasipolyUnconditional.lean",
    "restricted_four_ap_bound_polynomial_unconditional": "FourAPBoundPolynomialUnconditional.lean",
    "restricted_kap_bound_tower_unconditional": "KAPBoundTowerUnconditional.lean",
    "restricted_kap_bound_polynomial_unconditional": "KAPBoundPolynomialUnconditional.lean",
    "polynomial_inverse_theorem": "PolynomialInverseTheorem.lean",
    "common_physical_factors_det": "CommonPhysicalFactorsDet.lean",
}
COMPARED = tuple(NAMESPACE + "." + name for name in CHALLENGE_THEOREMS)
# The definitions stated in Challenge.lean, in order. They are defined once more, with the same
# text in the same single-module context, in RestrictedAP/Frozen/Definitions.lean: Lean shares
# auxiliary proofs between the declarations of one file, and Comparator compares terms exactly.
CHALLENGE_DEFINITIONS = (
    "stepAlphabet", "IsRestrictedAPFree", "restrictedAPDensity", "ep", "gowersCubeAvg",
    "gowersNorm", "faceRestrict", "bernoulliMaskExpect", "faceGowersMass", "progressionAvg",
    "tauK", "qP", "thetaPK", "HasInverseBound", "IsCombDirections", "affineCombMap",
    "partitionConst", "partitionThreshold", "IsCoordForm", "PartitionRankAtMost", "partitionRank",
    "InFormIdeal",
)
FROZEN_DEFINITIONS = FROZEN / "Definitions.lean"
FROZEN_FILES = frozenset({FROZEN_DEFINITIONS.name, *CHALLENGE_THEOREMS.values()})
SECTION_START = "@[expose] public noncomputable section"
# Two probes: Solution re-states the compared theorems under the frozen names, so it cannot be
# imported together with the frozen theorem files.
SOLUTION_AUDIT = COMPARED
LIBRARY_AUDIT = COMPARED + tuple(
    NAMESPACE + "." + name
    for name in (
        "gowersCubeAvg_eq_ofReal",
        "hasInverseBound_two",
        "box_cs",
        "exists_mixture",
        "exists_boolean_common_zero",
        "exists_comb_directions_annihilating",
        "density_increment_of_localCube_free",
        "iterationHyp_of_increment",
        "polynomial_density_bound_of_kappa_eq_one",
        "quasipolynomial_density_bound_of_kappa_lt_one",
        "tower_density_bound_of_kappa_lt_one",
        "HasInverseBound.le_self",
    )
) + ("RestrictedKAP.main_bounds",)
LIBRARY_IMPORTS = ("RestrictedAP", "RestrictedKAP") + tuple(
    "RestrictedAP.Frozen." + file.removesuffix(".lean") for file in CHALLENGE_THEOREMS.values())

# Searched in sources whose comments and string literals are masked.
FORBIDDEN = re.compile(
    r"(?<![.\w])stop\b(?!\s*:)|"  # the `stop` tactic, not a field `stop : …` or `h.stop`
    r"\b(sorry|admit|sorryAx|axiom|axioms|implemented_by|extern|native_decide|"
    r"ofReduceBool|ofReduceNat|trustCompiler|run_tac|run_cmd|run_elab|opaque|"
    r"initialize|builtin_initialize|simproc|dsimproc|simproc_decl|"
    r"macro|elab|macro_rules|elab_rules|syntax|declare_syntax_cat)\b|"
    r"\bunsafe\b(?!\s+(\d+%\s+)?(apply|cases|constructors|destruct|forward)\b)|"
    r"@\[\s*(command_elab|term_elab|tactic|csimp|init|builtin_init)\b|"
    r"debug\.skipKernelTC|kernel\.trust|#eval\b|#exit\b"
)
# Top-level commands allowed in Challenge.lean (masked; indented lines are continuations).
CHALLENGE_COMMANDS = re.compile(
    r"(module|public import Mathlib(\.[A-Za-z0-9_.]+)?|@\[expose\] public noncomputable section|"
    r"open( scoped)? [A-Za-z][A-Za-z0-9_. ]*|set_option autoImplicit false|"
    r"namespace [A-Za-z][A-Za-z0-9_.]*|end [A-Za-z][A-Za-z0-9_.]*|def \S+ .*|theorem \S+ .*)"
)
# Top-level commands allowed in RestrictedAP/Frozen/Definitions.lean: those of Challenge.lean
# without theorems.
DEFINITIONS_COMMANDS = re.compile(
    r"(module|public import Mathlib(\.[A-Za-z0-9_.]+)?|@\[expose\] public noncomputable section|"
    r"open( scoped)? [A-Za-z][A-Za-z0-9_. ]*|set_option autoImplicit false|"
    r"namespace [A-Za-z][A-Za-z0-9_.]*|end [A-Za-z][A-Za-z0-9_.]*|def \S+ .*)"
)
IDENT_CHAR = re.compile(r"[A-Za-z0-9_'!?Ͱ-Ͽἀ-῿₀-ₜᵢ-ᵪ]")
CHAR_LITERAL = re.compile(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
RAW_STRING = re.compile(r'r(#*)"')
PLACEHOLDER = re.compile(r"^[ \t]*sorry[ \t]*$", re.MULTILINE)
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)
COMPARATOR_KEYS = frozenset({
    "challenge_module", "solution_module", "theorem_names", "permitted_axioms",
    "definition_names", "enable_nanoda",
})


def mask(text: str) -> str:
    """Blank out comments (nested block comments included), string, raw-string and character
    literals. The result has the same length and line structure as the input."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        after_ident = i > 0 and IDENT_CHAR.match(text[i - 1]) is not None
        if not depth and text[i] == "'" and not after_ident and (m := CHAR_LITERAL.match(text, i)):
            out.append("'" + " " * (m.end() - i - 2) + "'")
            i = m.end()
        elif not depth and text[i] == "r" and not after_ident and (m := RAW_STRING.match(text, i)):
            close = '"' + m.group(1)
            j = text.find(close, m.end())
            if j < 0:
                raise ValueError("unterminated raw string literal")
            body = text[m.end():j]
            out.append(text[i:m.end()] + re.sub(r"[^\n]", " ", body) + close)
            i = j + len(close)
        elif text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth:
            if text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise ValueError("unterminated string literal")
            out.append('"' + re.sub(r"[^\n]", " ", text[i + 1:j]) + '"')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def lean_sources() -> list[Path]:
    files = []
    for directory, directories, names in os.walk(ROOT):
        directories[:] = sorted(d for d in directories if d not in {".lake", ".git"})
        for name in directories + sorted(names):
            path = Path(directory) / name
            if path.is_symlink():
                raise ValueError(f"symlink could evade the scan: {path.relative_to(ROOT)}")
            if name.endswith(".lean") and path.is_file():
                files.append(path)
    return files


def forbidden_matches(path: Path, text: str) -> list[str]:
    masked = mask(text)
    lines = masked.splitlines()
    return [
        f"{path.relative_to(ROOT)}:{masked.count(chr(10), 0, m.start()) + 1}: "
        f"{lines[masked.count(chr(10), 0, m.start())].strip()[:100]}"
        for m in FORBIDDEN.finditer(masked)
    ]


def validate_challenge_source(challenge: str) -> None:
    masked = mask(challenge)
    if len(PLACEHOLDER.findall(masked)) != len(CHALLENGE_THEOREMS):
        raise ValueError("Challenge.lean must contain exactly one placeholder per compared theorem.")
    for name in CHALLENGE_THEOREMS:
        body = re.compile(
            rf"^theorem {re.escape(name)}\b(?:(?!^theorem\b).)*?:=\s*by\s*\n[ \t]*sorry[ \t]*$",
            re.MULTILINE | re.DOTALL,
        )
        if not body.search(masked):
            raise ValueError(f"the placeholder of Challenge.lean must be the body of {name}")
    rest = PLACEHOLDER.sub("", masked)
    if FORBIDDEN.search(rest):
        raise ValueError("Challenge.lean contains a forbidden construct outside its placeholders.")
    for number, line in enumerate(masked.splitlines(), start=1):
        if line.strip() and not line[0].isspace() and not CHALLENGE_COMMANDS.fullmatch(line.rstrip()):
            raise ValueError(f"Challenge.lean:{number}: command not allowed in the challenge: "
                             f"{line.strip()[:60]}")


# Top-level commands allowed in Solution.lean (masked; indented lines are continuations).
SOLUTION_COMMANDS = re.compile(
    r"(module|public import (Mathlib|RestrictedAP\.Proof)(\.[A-Za-z0-9_.]+)?|"
    r"@\[expose\] public noncomputable section|open( scoped)? [A-Za-z][A-Za-z0-9_. ]*|"
    r"namespace RestrictedAP|end RestrictedAP|attribute \[-instance\] ZMod\.instField|theorem \S+ .*)"
)


def validate_solution_source(solution: str) -> None:
    masked = mask(solution)
    for number, line in enumerate(masked.splitlines(), start=1):
        if line.strip() and not line[0].isspace() and not SOLUTION_COMMANDS.fullmatch(line.rstrip()):
            raise ValueError(f"Solution.lean:{number}: command not allowed in the solution: "
                             f"{line.strip()[:60]}")


def unique_match(source: str, pattern: str, where: str, what: str) -> re.Match:
    """Locate `pattern` in the masked source, exactly once (masking preserves offsets, so a
    commented-out decoy cannot be matched)."""
    matches = list(re.finditer(pattern, mask(source), re.MULTILINE | re.DOTALL))
    if len(matches) != 1:
        raise ValueError(f"{where} must contain exactly one {what}; found {len(matches)}")
    return matches[0]


def unique_span(source: str, pattern: str, where: str, what: str, group: int = 0) -> str:
    """The original text at the unique match of `pattern` in the masked source."""
    match = unique_match(source, pattern, where, what)
    return source[match.start(group):match.end(group)]


def theorem_statement(source: str, name: str, where: str) -> str:
    """The text from `theorem <name>` up to the `:=` that ends its statement."""
    return unique_span(source, rf"^theorem {re.escape(name)}\b(.*?):=[ \t]*(?:by[ \t]*)?$",
                       where, f"theorem {name}", group=1).strip()


def definitions_section(source: str, where: str) -> tuple[list[str], str]:
    """The import lines, and the original text from `@[expose] public noncomputable section` to
    the end of the last definition of `CHALLENGE_DEFINITIONS`, docstrings included."""
    imports = re.findall(r"^(?:public\s+)?import\s+\S+[ \t]*$", mask(source), re.MULTILINE)
    start = unique_match(source, rf"^{re.escape(SECTION_START)}[ \t]*$", where, SECTION_START).start()
    last = CHALLENGE_DEFINITIONS[-1]
    end = unique_match(source, rf"^def {re.escape(last)}\b.*?(?=^\s*$|^end\b)", where,
                       f"definition {last}").end()
    if end <= start:
        raise ValueError(f"{where}: the definition {last} precedes `{SECTION_START}`")
    return imports, source[start:end].rstrip()


def validate_definitions_source(source: str) -> None:
    """RestrictedAP/Frozen/Definitions.lean: only module, Mathlib imports, the section commands and
    the twenty-two definitions, ending with `end RestrictedAP` right after the last definition."""
    where = "RestrictedAP/Frozen/Definitions.lean"
    masked = mask(source)
    for number, line in enumerate(masked.splitlines(), start=1):
        if line.strip() and not line[0].isspace() and not DEFINITIONS_COMMANDS.fullmatch(line.rstrip()):
            raise ValueError(f"{where}:{number}: command not allowed in the frozen definitions: "
                             f"{line.strip()[:60]}")
    defined = re.findall(r"^def (\S+)", masked, re.MULTILINE)
    if defined != list(CHALLENGE_DEFINITIONS):
        raise ValueError(f"{where} defines {defined}, expected {list(CHALLENGE_DEFINITIONS)} in order")
    last = CHALLENGE_DEFINITIONS[-1]
    end = unique_match(source, rf"^def {re.escape(last)}\b.*?(?=^\s*$|^end\b)", where,
                       f"definition {last}").end()
    if masked[end:].strip() != f"end {NAMESPACE}":
        raise ValueError(f"{where} must end with `end {NAMESPACE}` right after the definition {last}")


def proved_by_its_proof(source: str, name: str) -> bool:
    """`theorem <name>` is proved by exactly `by exact RestrictedAP.Proof.<name>`, the body that
    directly follows its statement (comments masked, so a decoy in a comment does not count)."""
    body = (rf"^theorem {re.escape(name)}\b(?:(?!\n\S).)*?:=[ \t]*\n[ \t]+by exact "
            rf"{NAMESPACE}\.Proof\.{re.escape(name)}[ \t]*$")
    return re.search(body, mask(source), re.MULTILINE | re.DOTALL) is not None


def check_statements() -> None:
    challenge = CHALLENGE.read_text(encoding="utf-8")
    solution = SOLUTION.read_text(encoding="utf-8")
    validate_challenge_source(challenge)
    validate_solution_source(solution)
    imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", solution, re.MULTILINE)
    if "Challenge" in imports:
        raise ValueError("Solution.lean must not import Challenge.lean.")
    if any(module.startswith(NAMESPACE + ".Frozen.") for module in imports):
        raise ValueError("Solution.lean must not import the frozen theorem files.")
    if not re.search(rf"^namespace {NAMESPACE}$", solution, re.MULTILINE):
        raise ValueError(f"Solution.lean must state the theorems in {NAMESPACE}.")
    for name, frozen_file in CHALLENGE_THEOREMS.items():
        frozen_source = (FROZEN / frozen_file).read_text(encoding="utf-8")
        stated = theorem_statement(challenge, name, "Challenge.lean")
        proved = theorem_statement(solution, name, "Solution.lean")
        frozen = theorem_statement(frozen_source, name, f"RestrictedAP/Frozen/{frozen_file}")
        if not stated == proved == frozen:
            raise ValueError(f"the statements of {name} differ between Challenge.lean, "
                             f"Solution.lean and RestrictedAP/Frozen/{frozen_file}")
        for text, where in ((solution, "Solution.lean"),
                            (frozen_source, f"RestrictedAP/Frozen/{frozen_file}")):
            if not proved_by_its_proof(text, name):
                raise ValueError(f"{where} must prove {name} by {NAMESPACE}.Proof.{name}")
    frozen_files = {path.name for path in FROZEN.iterdir()}
    if frozen_files != FROZEN_FILES:
        raise ValueError(f"RestrictedAP/Frozen must contain exactly {sorted(FROZEN_FILES)}; "
                         f"found {sorted(frozen_files)}")
    definitions = FROZEN_DEFINITIONS.read_text(encoding="utf-8")
    validate_definitions_source(definitions)
    if definitions_section(challenge, "Challenge.lean") != definitions_section(
            definitions, "RestrictedAP/Frozen/Definitions.lean"):
        raise ValueError("RestrictedAP/Frozen/Definitions.lean must have the imports of "
                         "Challenge.lean and repeat its definition section byte for byte")
    defined = re.findall(r"^(?:noncomputable )?def (\S+)", mask(challenge), re.MULTILINE)
    if defined != list(CHALLENGE_DEFINITIONS):
        raise ValueError(f"Challenge.lean defines {defined}, expected {list(CHALLENGE_DEFINITIONS)}")
    stated = set(re.findall(r"^theorem (\S+)", mask(challenge), re.MULTILINE))
    if stated != set(CHALLENGE_THEOREMS):
        raise ValueError(f"Challenge.lean states {sorted(stated)}, expected "
                         f"{sorted(CHALLENGE_THEOREMS)}")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def validate_config(config) -> None:
    if not isinstance(config, dict):
        raise ValueError("comparator.json must be a JSON object")
    if set(config) - COMPARATOR_KEYS:
        raise ValueError(f"unknown comparator.json keys: {sorted(set(config) - COMPARATOR_KEYS)}")
    permitted = config.get("permitted_axioms")
    if (not isinstance(permitted, list) or not all(isinstance(a, str) for a in permitted)
            or not set(permitted) <= ALLOWED_AXIOMS):
        raise ValueError("permitted_axioms must be a subset of propext, Classical.choice, Quot.sound")
    if config.get("enable_nanoda") is not True:
        raise ValueError("comparator.json must enable NanoDa")


def check_config() -> None:
    config = json.loads(COMPARATOR_CONFIG.read_text(encoding="utf-8"),
                        object_pairs_hook=unique_object)
    validate_config(config)
    if (config.get("challenge_module") != "Challenge"
            or config.get("solution_module") != "Solution"
            or config.get("theorem_names") != list(COMPARED)):
        raise ValueError("comparator.json must name Challenge, Solution and the thirteen compared theorems")


def check_sources() -> None:
    files = lean_sources()
    if len(files) < 70:
        raise ValueError("too few Lean files found; refusing an empty scan")
    matches = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        if not re.match(r"(\s*(--[^\n]*|/-.*?-/))*\s*module\b", text, re.DOTALL):
            matches.append(f"{path.relative_to(ROOT)}: no `module` header")
        if path != CHALLENGE:
            matches.extend(forbidden_matches(path, text))
    if matches:
        raise ValueError("forbidden constructs:\n" + "\n".join(matches))
    check_statements()
    check_config()
    print(f"PASS: source policy ({len(files)} Lean files, all modules; the thirteen placeholders of "
          "Challenge.lean are the bodies of the compared theorems).")
    print("PASS: Challenge, Solution and RestrictedAP/Frozen state the same thirteen theorems, and "
          "RestrictedAP/Frozen/Definitions.lean repeats the imports and the twenty-two definitions of "
          "Challenge.lean byte for byte; comparator.json names exactly those theorems.")


def validate_reports(output: str, expected) -> None:
    reports = list(REPORT.finditer(output))
    names = [report.group(1) for report in reports]
    if len(names) != len(expected) or set(names) != set(expected):
        raise ValueError("missing, duplicate or unexpected axiom reports:\n" + output)
    for report in reports:
        used = {a.strip() for a in (report.group(2) or "").split(",") if a.strip()}
        if used - ALLOWED_AXIOMS:
            raise ValueError(f"{report.group(1)} depends on {sorted(used - ALLOWED_AXIOMS)}")


def run_probe(imports, names) -> str:
    probe_text = "".join(f"import {module}\n" for module in imports) + "\n" + "".join(
        f"#print axioms {name}\n" for name in names)
    with tempfile.TemporaryDirectory() as directory:
        probe = Path(directory) / "AxiomAudit.lean"
        probe.write_text(probe_text, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                                capture_output=True, text=True)
    if result.returncode != 0:
        raise ValueError("the axiom audit failed:\n" + result.stdout + result.stderr)
    print(result.stdout, end="")
    validate_reports(result.stdout, names)
    return result.stdout


def check_axioms() -> None:
    run_probe(("Solution",), SOLUTION_AUDIT)
    run_probe(LIBRARY_IMPORTS, LIBRARY_AUDIT)
    print(f"PASS: the {len(SOLUTION_AUDIT)} theorems of Solution.lean and {len(LIBRARY_AUDIT)} audited "
          "declarations of the library use only propext, Classical.choice and Quot.sound.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--source-only", action="store_true",
                        help="check sources and configuration only; skip the axiom audit")
    args = parser.parse_args()
    check_sources()
    if args.source_only:
        print("NOTE: the axiom audit was not run (--source-only).")
    else:
        check_axioms()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
