#!/usr/bin/env python3
"""Create an isolated project and verify the public proof and its exports."""

from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AX = ["propext", "Classical.choice", "Quot.sound"]
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")
ARGUMENTS = {
    "zero_mode": "L g hg hu",
    "microscopic_model": "L hL",
    "finite_spectrum": "L hL",
    "highest_weight": "L g E hp hn he",
    "spiral_correction": "L hL",
    "energy_window": "L hL",
    "electron_spectrum": "L hL ρ",
    "sharp_pauli": "ε hε",
    "all_ground_spins": "L hL hl",
    "macroscopic_spin_drop": "",
}
TARGETS = ["Nagaoka." + name for name in ARGUMENTS]
CHECKS = [Path("Axioms.lean"), Path("scripts/Interface.lean")]
SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml", "CITATION.cff", "LICENSE",
    "lean-toolchain", "lake-manifest.json", "lakefile.toml",
    "formalization.yaml", "comparator.json", "scripts/check.py", "scripts/verify.sh",
    "scripts/compare.sh")))
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")
COMPILED = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
PINNED = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lakefile.toml": "2a36f6409223ef0fe8a826ca1188b63c3d01c8c7723a789bc74c46cdc951a0cf",
    "lake-manifest.json": "b314c97a59f2d41cc683c95a08326cc81102b44cb7fa01405456f6abf71cb935",
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(f"{digest(p.read_bytes())}  {p.as_posix()}\n"
                   for p in sorted(files, key=lambda p: p.as_posix()))


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def metadata():
    require(load("comparator.json") == dict(challenge_module="Challenge",
            solution_module="Solution", theorem_names=TARGETS, permitted_axioms=AX),
            "Public comparator config changed")
    meta = load("formalization.yaml")  # JSON subset, with duplicate keys rejected
    proj = meta["project"]
    require(meta["version"] == "v0.4" and proj["license"] == "Apache-2.0"
            and proj["authors"] == [PERSON]
            and proj["responsible_maintainers"] == [PERSON["name"]]
            and 1 <= len(proj["name"]) <= 300 and 1 <= len(proj["description"]) <= 10000,
            "Unexpected project metadata")
    require(meta["repository"] == {"role": "substantive-development"},
            "Unexpected repository role")
    proof, *references = meta["sources"]
    require(proof["title"] == proj["name"] and proof["authors"] == [PERSON]
            and proof["type"] == "original-proof" and proof["relationship"] == "other"
            and proof.get("note"), "Unexpected proof provenance")
    require(len(references) >= 1 and all(
        ref["relationship"] == "background" and ref["type"] == "paper"
        and ref["title"] and ref["location"] and ref["authors"]
        and all(isinstance(a, str) and a.strip() for a in ref["authors"])
        for ref in references), "Unexpected background references")
    methods = meta["automation"]["methods"]
    require(meta["classification"] == dict(arxiv=["math-ph", "cond-mat.str-el"],
                                           msc2020=["82B10", "82B20"])
            and len(methods) == 1 and methods[0].get("method") == "agent"
            and methods[0].get("framework") == "OpenAI Codex"
            and methods[0].get("tool_setup") and methods[0].get("prompting_notes")
            and meta["review"]["status"] == "self-assessed" and meta["fidelity"]["divergences"],
            "Unexpected classification, automation, or review metadata")
    require(isinstance(meta.get("related_formalizations"), list)
            and all(isinstance(r, dict) and r.get("id") and r.get("relationship")
                    for r in meta["related_formalizations"]),
            "Unexpected related_formalizations metadata")
    status = meta["status"]
    require(meta["alignment"] == {"targets": TARGETS} and
            status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX
            and status["main_results"] == [
                dict(declaration=n, file="Solution.lean", sorry_count=0, axioms=AX,
                     comparator_config="comparator.json", literature_dependencies=[])
                for n in TARGETS], "Result metadata does not match the public interface")
    cff = read("CITATION.cff")
    require(f'title: "{proj["name"]} (Lean 4 Formalization)"' in cff
            and 'affiliation: "Sakana AI"' in cff
            and 'repository-code: "https://github.com/takkyu2/nagaoka-two-holes-lean"' in cff
            and "license: Apache-2.0" in cff
            and f'https://orcid.org/{PERSON["orcid"]}' in cff, "Citation metadata mismatch")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Wrong toolchain")
    for name, expected in PINNED.items():
        require(digest(Path(name).read_bytes()) == expected, f"Unexpected {name}")


def files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name == ".git":
                continue
            p = Path(folder, name)
            require(p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                    f"Unexpected file type at {p}")
            require(not p.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                    f"LFS pointer at {p}")
            yield p


def statements():
    spec, sol = read("Challenge.lean"), read("Solution.lean")
    noms = r"^theorem (\w+)"
    require(re.findall(noms, spec, re.M) == list(ARGUMENTS) == re.findall(noms, sol, re.M),
            "Wrong public inventory")
    require(re.findall(r"^#print axioms (\S+)$", read(CHECKS[0]), re.M) == TARGETS,
            "Axioms.lean is not synchronized")
    model = re.findall(r"^(?:def|abbrev) (\w+)", spec, re.M)
    names = read(CHECKS[1]).split("  let model := #[")[1].split("]")[0]
    require(len(model) == 44 and model == re.findall(r"Nagaoka\.(\w+)", names),
            "Update the model comparison")
    signatures = re.findall(r"^theorem .*? := by(?=\n  sorry$)", spec, re.M | re.S)
    require(len(signatures) == len(ARGUMENTS) == spec.count("sorry"), "Wrong statement slots")
    for name, statement in zip(ARGUMENTS, signatures):
        require(statement.startswith("theorem " + name + " ") and sol.count(statement + "\n") == 1,
                f"Wrong signature of {name}")
        spec = spec.replace(statement + "\n  sorry", statement, 1)
    return spec


def restate():
    """Duplicate the complete statement model in a fresh namespace, using only Solution."""
    code = read("Challenge.lean").replace("module\n", "module\npublic import Solution\n", 1)
    code = code.replace("namespace Nagaoka\n", "namespace Restated\n")
    code = code.replace("end Nagaoka\n", "end Restated\n")
    for name, args in ARGUMENTS.items():
        code = code.replace(":= by\n  sorry", f":= Nagaoka.{name} {args}".rstrip(), 1)
    require("sorry" not in code and "import Challenge" not in code, "Invalid restatement")
    return code + "\n" + "".join(f"#print axioms Restated.{n}\n" for n in ARGUMENTS)


def check_graph(graph):
    parents = {}
    while len(parents) < len(graph):
        ready = [m for m, prev in graph.items() if m not in parents and prev <= parents.keys()]
        require(ready, "Import cycle or absent module")
        for m in ready:
            parents[m] = graph[m].union(*(parents[x] for x in graph[m]))
    require(parents["Solution"] == graph.keys() - {"Solution"}, "Unreachable proof module")


def audit():
    metadata()
    release = set(files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Check the release files")
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), "Unexpected files outside docs")
    require(all(Path(n).stat().st_size <= 2**20 for n in ["lakefile.toml", "comparator.json", "LICENSE"])
            and Path("formalization.yaml").stat().st_size <= 256 * 1024,
            "Check configuration and license sizes")
    challenge = Path("Challenge.lean")
    proof = {Path("Solution.lean"), *Path("Nagaoka").glob("*.lean")}
    require(lean == proof | {challenge, *CHECKS} and len(proof) == 51, "Unexpected Lean inventory")
    require(len(read(challenge).splitlines()) <= 300 and challenge.stat().st_size <= 32 * 1024,
            "Independent statement exceeds the preferred size")
    clean_spec = statements()
    graph = {}
    for p in sorted(lean):
        code = read(p)
        require(code.startswith("module\n") and len(code.splitlines()) <= 10000, f"Line limit or header: {p}")
        scan = clean_spec if p == challenge else code
        if p == CHECKS[0]:
            scan = re.sub(r"^#print axioms ", "", scan, flags=re.M)
        hit = BAN.search(scan)
        require(not hit, f"Prohibited token in {p}: {hit and hit[0]}")
        if p in CHECKS:
            continue
        imports = re.findall(r"^(?:public )?import (.+)$", code, re.M)
        if p == challenge:
            require(imports and all(i.startswith("Mathlib.") for i in imports),
                    "Unexpected import in Challenge")
            continue
        require(all(n.startswith("Mathlib.") or re.fullmatch(r"Nagaoka\.\w+", n) for n in imports),
                f"Unapproved import in {p}")
        graph[".".join(p.with_suffix("").parts)] = {n for n in imports if n.startswith("Nagaoka.")}
    check_graph(graph)
    print(f"Package: {len(release)} files, {total} bytes. Lean: {len(lean)} files, "
          f"maximum {max(len(read(p).splitlines()) for p in lean)} lines.")
    print(f"Challenge: {len(read(challenge).splitlines())} lines, {challenge.stat().st_size} bytes. "
          f"{len(TARGETS)} statement slots, none in proof files.")
    print(f"Solution: {len(graph)} modules.")
    rows = manifest(lean | set(SUPPORT))
    print(f"Lean SHA256   {digest(manifest(lean).encode())}")
    print(f"Inputs SHA256 {digest(rows.encode())}", flush=True)
    return graph, rows


def capture(*cmd):
    return subprocess.check_output(cmd, encoding="utf-8").strip()


def pinned():
    version = capture("lean", "--version")
    require("version 4.36.0," in version and LEAN in version, f"Unexpected Lean: {version}")
    print(version)
    print(capture("lake", "--version"))
    deps = load("lake-manifest.json")["packages"]
    require([d["rev"] for d in deps if d["name"] == "mathlib"] == [MATHLIB], "Unexpected Mathlib")
    for d in deps:
        root = Path(".lake/packages", d["name"])
        require(root.is_dir(), f"Fetch pinned dependencies first. Missing {root}")
        git = ("git", "-C", str(root))
        require(capture(*git, "rev-parse", "HEAD") == d["rev"], f"Wrong revision for {root}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--"], check=True)
        require(not capture(*git, "ls-files", "--others", "--exclude-standard", "--", "*.lean"),
                f"Untracked Lean source in {root}")
        print(f'{d["name"]} {d["rev"]}')
    require(read(".lake/packages/mathlib/lean-toolchain") == read("lean-toolchain"),
            "Lean and Mathlib must use identical toolchains")
    expected = load(".lake/packages/mathlib/lake-manifest.json")["packages"]
    key = lambda d: (d["name"], d["type"], d["url"], d["rev"], d["subDir"])
    require(sorted(map(key, expected)) == sorted(key(d) for d in deps if d["name"] != "mathlib"),
            "Dependencies differ from Mathlib's manifest")
    print(f"All {len(deps)} pinned dependency trees clean. Mathlib {MATHLIB}.", flush=True)


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def warnings(output, statements=False):
    expected = [i for i, line in enumerate(read("Challenge.lean").splitlines(), 1)
                if line.startswith("theorem ")] if statements else []
    warnings = [line for line in output.splitlines() if "warning:" in line.lower()]
    positions = []
    for line in warnings:
        m = re.search(r"Challenge\.lean:(\d+):\d+: (?:warning: )?declaration uses .sorry.", line)
        require(m, f"Unexpected warning: {line}")
        positions.append(int(m[1]))
    require(sorted(positions) == expected, "Unexpected warnings or missing statement placeholders")


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def timed(out, label, cmd, env=None, binary=None):
    """Use the child's own wait4 statistics. Output and status survive failure."""
    start, t0 = utc(), time.monotonic()
    print(start, label, flush=True)
    with open(out / (label + ".log"), "wb") as log:
        dest = open(binary, "wb") if binary else log
        try:
            proc = subprocess.Popen(cmd, env=env, stdout=dest, stderr=log)
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        finally:
            if binary:
                dest.close()
    stop, delta = utc(), time.monotonic() - t0
    peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    path = out / (label + ".log")
    text = (read(path)
            .replace(str(Path.cwd()), ".")
            .replace(str(ROOT), ".")
            .replace(str(Path.home()), "$HOME"))
    path.write_text(text, encoding="utf-8")
    row = [label, start, stop, f"{delta:.3f}", str(peak), str(proc.returncode)]
    with open(out / "times.tsv", "a", encoding="utf-8") as fp:
        print(*row, sep="\t", file=fp)
    print(text.rstrip(), flush=True)
    print(stop, f"{label}: {delta:.3f}s, peak {peak} bytes, exit {proc.returncode}", flush=True)
    require(proc.returncode == 0, f"Failed at {label}")
    return text


def dependencies(out, work):
    # Keep one searchable union table, plus hashes of each complete sorted name list.
    rows = []
    members = {"local": {}, "external": {}}
    for i, name in enumerate(TARGETS):
        both = []
        for suffix in ("txt", "local"):
            path = work / f"{name}.{suffix}"
            names = read(path).splitlines()
            require(names and name in names and "sorryAx" not in names, f"Bad dependency list: {name}")
            require(names == sorted(set(names)) and all(n and "\t" not in n for n in names),
                    "Expected a sorted list of distinct declaration names")
            both.append(set(names))
            rows.append(f"{digest(path.read_bytes())}  {path.name}\n")
        full, local = both
        require(local <= full and set(AX) <= full, f"Wrong closure for {name}")
        for kind, part in (("local", local), ("external", full - local)):
            for n in part:
                members[kind].setdefault(n, set()).add(i)
    (out / "closures.sha256").write_text("".join(rows), encoding="utf-8")
    for kind, part in members.items():
        lines = ["\t".join(["declaration", *TARGETS])]
        lines.extend("\t".join([name, *("1" if i in indices else "0" for i in range(len(TARGETS)))])
                     for name, indices in sorted(part.items()))
        table = "\n".join(lines) + "\n"
        if kind == "local":
            (out / "local.tsv").write_text(table, encoding="utf-8")
        else:
            (out / "external.tsv.gz").write_bytes(gzip.compress(table.encode(), mtime=0))
    check_closures(out)


def check_closures(out):
    tables = [read(out / "local.tsv"),
              gzip.decompress((out / "external.tsv.gz").read_bytes()).decode("utf-8")]
    rows, sets, seen = [], [], set()
    for table in tables:
        cols = [set() for _ in TARGETS]
        header, *records = table.splitlines()
        require(header.split("\t") == ["declaration", *TARGETS], "Wrong dependency header")
        for line in records:
            name, *flags = line.split("\t")
            require(name not in seen and len(flags) == len(TARGETS)
                    and "1" in flags and set(flags) <= {"0", "1"}, "Bad dependency row")
            seen.add(name)
            for col, flag in zip(cols, flags):
                if flag == "1":
                    col.add(name)
        sets.append(cols)
    for goal, local, external in zip(TARGETS, *sets):
        require(goal in local and set(AX) <= external and "sorryAx" not in external,
                "Incomplete dependencies for " + goal)
        for suffix, ns in (("txt", local | external), ("local", local)):
            data = "".join(n + "\n" for n in sorted(ns)).encode()
            rows.append(f"{digest(data)}  {goal}.{suffix}\n")
    require(read(out / "closures.sha256") == "".join(rows), "Dependency hashes differ")
    print(f"Reconstructed all {2*len(TARGETS)} dependency lists from two tables.", flush=True)


def build(out, work, graph, prefix):
    lake = ["lake", "--no-cache", "--no-ansi", "build"]
    require(not Path(".lake/build").exists(), "The project output must start empty")
    warnings(timed(out, "challenge", [*lake, "Challenge"]), statements=True)
    warnings(timed(out, "solution", [*lake, "Solution"]))
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    project = Path(".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for mod in [*graph, "Challenge"]:
        obj = Path(*mod.split(".")).with_suffix(".olean")
        require([p for p in paths if (p / obj).exists()] == [project], f"Missing or shadowed {mod}")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
    (work / "Restated.lean").write_text(restate(), encoding="utf-8")
    (work / "modules.txt").write_text("".join(m + "\n" for m in sorted(graph)), encoding="utf-8")
    check_axioms(timed(out, "axioms", [*lean, "Axioms.lean"], env), TARGETS)
    # The extra elaboration of spiral_correction must unfold both copies of
    # the model. Limit the larger budget to this diagnostic, outside the project.
    restated = [*lean, "-DmaxHeartbeats=2000000", str(work / "Restated.lean")]
    check_axioms(timed(out, "restated", restated, env),
                 ["Restated." + n for n in ARGUMENTS])
    ext = "dylib" if sys.platform == "darwin" else "so"
    lib = prefix / "lib/lean" / ("libLake_shared." + ext)
    iface = timed(out, "interface", ["lean", "-j1", f"--load-dynlib={lib}", "--run",
                  "scripts/Interface.lean", "comparator.json", str(work / "modules.txt"),
                  str(work)], env)
    warnings(iface)
    require(f"Verified types and dependencies for all {len(TARGETS)} comparison targets." in iface,
            "Incomplete interface traversal")
    dependencies(out, work)
    return env


VERDICT = r"con-ron: accepted ([1-9]\d*) declarations \(--verified\)"


def kernel_verdict(log):
    for s in ["Local external checker: con-ron --jobs=2 --verified",
              "Running con-ron kernel on solution", "con-ron kernel accepts the solution",
              "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
              "Your solution is okay!"]:
        require(log.count(s) == 1, "Missing or duplicated checker record: " + s)
    accepted = re.findall(VERDICT, log)
    require(len(accepted) == 1, "Missing verified verdict")
    return accepted


def compare(out, work, prefix, env):
    log = timed(out, "comparator", ["scripts/compare.sh"])
    accepted = kernel_verdict(log)
    # Independently re-export the same roots and measure both kernels on one immutable file.
    exports = re.findall(r"^Exporting #\[([^\]]+)\] from (Challenge|Solution)$", log, re.M)
    require([m for _, m in exports] == ["Challenge", "Solution"] and exports[0][0] == exports[1][0],
            "Both ordinary builds and exports must be present")
    roots = exports[0][0].split(", ")
    require(roots[4:4+len(TARGETS)+3] == TARGETS + AX, "Incorrect exported roots")
    hashes = {}
    for _, module in exports:
        dest = work / (module + ".ndjson")
        timed(out, "export-" + module, [str(prefix / "bin/leanexport"), module, "--", *roots],
              env, binary=dest)
        require(dest.stat().st_size > 0, "Empty export")
        dest.chmod(0o444)
        hashes[module] = file_hash(dest)
        with open(dest, "rb") as fh:
            meta = json.loads(fh.readline())["meta"]
        require(meta["lean"]["githash"] == LEAN, "Wrong kernel version for export")
        print(module, meta, hashes[module], dest.stat().st_size, "bytes", flush=True)
    replay = timed(out, "comparator-replay", ["scripts/compare.sh", "--replay"])
    require(kernel_verdict(replay) == accepted, "Hash-bound comparison differs")
    for module, sha in hashes.items():
        require(file_hash(work / (module + ".ndjson")) == sha, "Export changed in Comparator")
    solution = work / "Solution.ndjson"
    direct = timed(out, "con-ron", [str(prefix / "bin/con-ron"), "--jobs=2", "--verified",
                   "--progress=1000000", str(solution)], env)
    require(re.findall(VERDICT, direct) == accepted, "Verified replay size differs")
    require(file_hash(solution) == hashes["Solution"], "Changed export before Lean")
    default = timed(out, "leanchecker", [str(prefix / "bin/leanchecker"),
                                         "--from-export", str(solution)], env)
    require(default.strip() == "Lean default kernel accepts the solution", "No Lean verdict")
    require(file_hash(solution) == hashes["Solution"], "Changed export after Lean")
    (out / "exports.sha256").write_text(
        "".join(f"{h}  {m}.ndjson\n" for m, h in hashes.items()), encoding="utf-8")
    print("Two explicit replays accepted the same Solution.ndjson", hashes["Solution"])


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for data in iter(lambda: fp.read(2**20), b""):
            h.update(data)
    return h.hexdigest()


def nanoda(out, work, prefix):
    """Advisory, separate from both mandatory kernels and the submitted configuration."""
    binary = prefix / "bin/nanoda_bin"
    solution = work / "Solution.ndjson"
    sha = file_hash(solution)
    require(f"{sha}  Solution.ndjson\n" in read(out / "exports.sha256"),
            "Incorrect advisory input")
    config = dict(use_stdin=False, export_file_path=str(solution), permitted_axioms=AX,
                  unpermitted_axiom_hard_error=True, num_threads=2,
                  nat_extension=True, string_extension=True, print_success_message=True,
                  pp_declars=TARGETS, pp_to_stdout=True, pp_options=dict(proofs=False, width=100))
    path = out / "nanoda.json"
    path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    print("Advisory only", capture(str(binary), "--help").splitlines()[0],
          file_hash(binary), sha, flush=True)
    result = timed(out, "nanoda", [str(binary), str(path)])
    require(result.strip() and file_hash(solution) == sha, "Check the advisory replay")
    check_advisory(result)


def check_advisory(output):
    require(re.findall(r"^theorem (\S+) ", output, re.M) == TARGETS,
            "NanoDa did not print the complete interface")
    require(sorted(re.findall(r"^axiom ([\w.]+?)(?:\.\{| )", output, re.M)) == sorted(AX),
            "NanoDa axiom list differs")
    require(re.search(r"^Checked [1-9]\d* declarations with no errors$", output, re.M),
            "Missing clean NanoDa advisory verdict")


def archived_checks(out):
    steps = ["dependencies", "challenge", "solution", "axioms", "restated", "interface",
             "comparator", "export-Challenge", "export-Solution", "comparator-replay",
             "con-ron", "leanchecker"]
    if (out / "nanoda.json").exists():
        steps.append("nanoda")
    rows = [line.split("\t") for line in read(out / "times.tsv").splitlines()[1:]]
    require([row[0] for row in rows] == steps, "Unexpected audit sequence")
    for step, start, stop, seconds, peak, code in rows:
        require(start <= stop and float(seconds) >= 0 and int(peak) > 0 and code == "0",
                f"Invalid measurements or error at {step}")
    logs = {step: read(out / (step + ".log")) for step in steps}
    warnings(logs["challenge"], statements=True)
    warnings(logs["solution"])
    check_axioms(logs["axioms"], TARGETS)
    check_axioms(logs["restated"], ["Restated." + n for n in ARGUMENTS])
    require("44 model declarations match" in logs["interface"] and
            f"Verified types and dependencies for all {len(TARGETS)}" in logs["interface"],
            "Missing model or dependency check")
    primary = logs["comparator"]
    for module in ("Challenge", "Solution"):
        require("Building " + module in primary and
                re.search(r"^Exporting #\[.*" + re.escape(", ".join(TARGETS + AX)) +
                          r".*\] from " + module + "$", primary, re.M),
                "No full build and export of " + module)
    require(kernel_verdict(primary) == kernel_verdict(logs["comparator-replay"]) ==
            re.findall(VERDICT, logs["con-ron"]), "Replays do not match")
    require(logs["leanchecker"].strip() == "Lean default kernel accepts the solution",
            "Missing standard replay acceptance")
    check_closures(out)
    expected = steps + ["times.tsv", "binaries.sha256", "sources.sha256", "closures.sha256",
                        "local.tsv", "external.tsv.gz", "exports.sha256"]
    files = [out / (name + ".log" if name in steps else name) for name in expected]
    if "nanoda" in steps:
        check_advisory(logs["nanoda"])
        files.append(out / "nanoda.json")
    return "".join(f"{file_hash(p)}  {p.name}\n" for p in sorted(files))


def clean_run(graph, hashes, advisory=False):
    require(sys.platform in ("darwin", "linux"), "Expected Darwin or Linux for wait4 units")
    require(not os.environ.get("LEAN_PATH") and os.environ.get("LEAN_NUM_THREADS") == "1",
            "Use scripts/verify.sh to start in an isolated environment")
    pinned()
    prefix = Path(capture("lean", "--print-prefix"))
    run = Path(tempfile.mkdtemp(prefix="verification-", dir=ROOT / ".lake")).resolve()
    print(f"Fresh run {run.name}", flush=True)
    out, tree = run / "evidence", run / "project"
    out.mkdir()
    (out / "times.tsv").write_text("step\tstart_utc\tend_utc\tseconds\tmax_rss_bytes\texit\n")
    (out / "sources.sha256").write_text(hashes, encoding="utf-8")
    bins = ["lean", "lake", "leanexport", "leanchecker", "con-ron"]
    (out / "binaries.sha256").write_text(
        "".join(f"{file_hash(prefix / 'bin' / b)}  bin/{b}\n" for b in bins), encoding="utf-8")
    print("Binaries relative to the pinned toolchain:\n" + read(out / "binaries.sha256"), flush=True)
    for p in files():
        (tree / p.parent).mkdir(parents=True, exist_ok=True)
        shutil.copy2(p, tree / p)
    # Copy only the packages. No project object, trace or earlier export is reused.
    (tree / ".lake").mkdir()
    cp = ["cp", "-cR"] if sys.platform == "darwin" else ["cp", "-a", "--reflink=auto"]
    timed(out, "dependencies", [*cp, ".lake/packages", str(tree / ".lake")])
    os.chdir(tree)
    require(audit() == (graph, hashes), "Fresh project differs from source")
    pinned()
    work = Path(".lake/inspection")
    work.mkdir()
    env = build(out, work, graph, prefix)
    require(audit() == (graph, hashes), "Input changed in the build")
    compare(out, work, prefix, env)
    if advisory:
        nanoda(out, work, prefix)
    (out / "evidence.sha256").write_text(archived_checks(out), encoding="utf-8")
    pinned()
    require(audit() == (graph, hashes), "Input changed in the comparison")
    os.chdir(ROOT)
    require(audit() == (graph, hashes), "Original inputs changed during verification")
    print(f"{utc()} All local checks accepted. See .lake/{run.name}/evidence", flush=True)


def main():
    print(utc(), sys.platform, platform.release(), platform.machine(),
          "Python", platform.python_version(), flush=True)
    args = sys.argv[1:]
    require(args in ([], ["--sources"], ["--manifest"], ["--nanoda"]),
            "Expected --sources, --manifest or --nanoda")
    graph, hashes = audit()
    if args == ["--manifest"]:
        require(read("docs/verification/sources.sha256") == hashes, "Input hash mismatch")
        out = Path("docs/verification")
        require(archived_checks(out) == read(out / "evidence.sha256"), "Archived evidence differs")
        print("Input and verification manifests match.")
    elif args != ["--sources"]:
        clean_run(graph, hashes, advisory=(args == ["--nanoda"]))


if __name__ == "__main__":
    main()
