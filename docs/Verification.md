# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Comparator log](verification/comparator.log) ·
[Interface audit](verification/interface.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on this standalone
repository on 2026-12-23 UTC (`03:27:03` to `03:38:07` UTC) on an arm64 macOS
host. A single invocation of [`scripts/verify.sh --nanoda`](../scripts/verify.sh)
created an isolated project copy with an empty `.lake/build` directory, ran a
clean single-threaded Lean build and full declaration audit, verified all ten
targets through Lake Comparator with both Lean's default kernel and
`con-ron --jobs=2 --verified`, replayed the hashed exports directly through
both mandatory kernels, and performed a separate advisory check with `nanoda`.

## Observed timings and resource usage

All thirteen stages completed with exit status `0`, for a combined step runtime
of `656.247` seconds (end-to-end wall time `11` minutes `04` seconds including
pre- and post-run manifest checks) and a single-process peak resident set size
(RSS) of `3,104,980,992` bytes (`2.89 GiB`). Timings use a monotonic clock and
peak RSS records each child process's `wait4` `ru_maxrss` in bytes (a
single-process high-water mark rather than a sum across concurrent processes or
a Linux cgroup peak). See [times.tsv](verification/times.tsv) for exact UTC
timestamps.

| Stage | Log | Elapsed (s) | Peak RSS (bytes) | Exit |
| --- | --- | ---: | ---: | ---: |
| Clone pinned `.lake/packages` | [dependencies.log](verification/dependencies.log) | 30.316 | 1,949,696 | 0 |
| Clean `Challenge` build | [challenge.log](verification/challenge.log) | 13.811 | 1,443,643,392 | 0 |
| Clean `Solution` build (51 modules) | [solution.log](verification/solution.log) | 134.545 | 1,543,880,704 | 0 |
| Public axiom audit (`Axioms.lean`) | [axioms.log](verification/axioms.log) | 4.176 | 1,598,177,280 | 0 |
| Independent `Restated` axiom audit | [restated.log](verification/restated.log) | 44.753 | 1,624,899,584 | 0 |
| Module, declaration, and model audit | [interface.log](verification/interface.log) | 63.844 | 2,311,536,640 | 0 |
| Lake Comparator (`con-ron` + Lean) | [comparator.log](verification/comparator.log) | 186.401 | 3,041,001,472 | 0 |
| Export `Challenge.ndjson` | [export-Challenge.log](verification/export-Challenge.log) | 18.625 | 2,920,890,368 | 0 |
| Export `Solution.ndjson` | [export-Solution.log](verification/export-Solution.log) | 12.272 | 3,104,980,992 | 0 |
| Lake Comparator export replay | [comparator-replay.log](verification/comparator-replay.log) | 73.831 | 560,087,040 | 0 |
| Direct `con-ron --jobs=2 --verified` | [con-ron.log](verification/con-ron.log) | 32.608 | 508,608,512 | 0 |
| Direct `leanchecker --from-export` | [leanchecker.log](verification/leanchecker.log) | 32.061 | 321,568,768 | 0 |
| Advisory `nanoda` check | [nanoda.log](verification/nanoda.log) | 9.004 | 241,483,776 | 0 |

The three empty (`0`-byte) logs (`dependencies.log`, `export-Challenge.log`,
and `export-Solution.log`) reflect silent standard error output on exit status
`0`. The exported NDJSON files hashed in
[exports.sha256](verification/exports.sha256) remained byte-for-byte unchanged
across every replay:

| Export file | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `Challenge.ndjson` | 77,910,129 | `3528cca252816ffb39251971f5a6adde2903af3846431dfc7426489ca359f581` |
| `Solution.ndjson` | 178,526,053 | `b7db0fd30127f74207e67eec96aa3acca14d5aeccefc4e3f093560f8890bf6f6` |

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) checks the Lean toolchain and
   Mathlib revision pins, canonical Apache-2.0 license text,
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff) consistency,
   [`comparator.json`](../comparator.json) exactness (ten targets, three
   standard axioms, and no `external_kernels`), file-size and line-count
   limits, `module` headers, prohibited tokens (`sorry`, `axiom`,
   `native_decide`, `unsafe`, `partial`, `implemented_by`, etc.) outside the
   ten intentional placeholders in `Challenge.lean`, and acyclicity and
   reachability of the 51-module solution import graph. The manifest
   [sources.sha256](verification/sources.sha256) covers all 65 verification
   inputs (54 Lean files plus 11 support, metadata, workflow, and script
   files); documentation and archived log updates do not alter this digest.
2. **Clean isolated build.**
   After confirming that all nine pinned dependency repositories under
   `.lake/packages` match their exact commits in
   [`lake-manifest.json`](../lake-manifest.json) with clean working trees,
   `scripts/verify.sh` copies only the repository sources and pinned dependency
   trees into a temporary directory under `.lake/` with no pre-existing
   `.lake/build`, and builds `Challenge` and `Solution` cleanly with
   `lake --no-cache --no-ansi build`. Only the ten expected `sorry` warnings at
   the target theorem lines in `Challenge.lean` are permitted; `Solution`
   builds with zero warnings.
3. **Axiom audit and independent restatement.**
   `Axioms.lean` checks all ten public theorems in `Solution.lean`. In
   addition, `scripts/check.py` duplicates the complete model and all ten
   theorem statements from `Challenge.lean` into a fresh `Restated` namespace
   importing only `Solution`, fills every statement directly with the
   corresponding theorem from `Nagaoka`, and checks all ten restated axiom
   reports (limiting `-DmaxHeartbeats=2000000` exclusively to this external
   restatement diagnostic, which unfolds both copies of the spiral definitions
   simultaneously). Every public and restated declaration depends strictly on
   `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and model audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same Mathlib import
   state, audits all 1,035 local kernel declarations across the 51 proof modules
   (864 theorems and 159 definitions) and all 46 non-placeholder declarations
   in `Challenge`, compares all 44 model definitions body-for-body via
   `Lake.Check.compareAt`, and walks the transitive dependency closure of every
   target theorem.
5. **Dual-kernel Lake Comparator and direct export replays.**
   [`scripts/compare.sh`](../scripts/compare.sh) confirms that the committed
   `comparator.json` omits `external_kernels`, writes a temporary configuration
   adding only `con-ron --jobs=2 --verified`, and runs `lake comparator`. Both
   the ordinary comparison ([comparator.log](verification/comparator.log)) and
   the hash-bound export replay
   ([comparator-replay.log](verification/comparator-replay.log)) were accepted
   by both kernels (`Your solution is okay!`). Direct replays of the immutable
   `Solution.ndjson` through `con-ron --jobs=2 --verified`
   ([con-ron.log](verification/con-ron.log)) and `leanchecker --from-export`
   ([leanchecker.log](verification/leanchecker.log)) accepted all **29,481**
   declarations (`con-ron` additionally notes 30 in-process `Lean.Syntax`
   records checked as declarations) and matched the Lake Comparator verdict
   identically.
6. **Advisory NanoDa check.**
   Using the separate configuration [nanoda.json](verification/nanoda.json)
   with unpermitted axioms configured as hard errors (`proofs: false` folds
   proof terms only in the pretty-printed output, while typechecking the full
   export), `nanoda_bin 0.4.17` checked **31,066** declarations with zero
   errors and printed all ten theorem types and three permitted axioms in
   [nanoda.log](verification/nanoda.log).

## Per-theorem dependency inventory

The table below summarizes the transitive dependency closure of each target
theorem recorded in [interface.log](verification/interface.log) (each count
includes the theorem itself). All ten declarations depend exclusively on
`propext`, `Classical.choice`, and `Quot.sound`.

| Target declaration | Total transitive dependencies | Project-local declarations |
| --- | ---: | ---: |
| `Nagaoka.zero_mode` | 12,544 | 18 |
| `Nagaoka.microscopic_model` | 15,642 | 96 |
| `Nagaoka.finite_spectrum` | 17,372 | 202 |
| `Nagaoka.highest_weight` | 15,951 | 101 |
| `Nagaoka.spiral_correction` | 29,550 | 376 |
| `Nagaoka.energy_window` | 29,558 | 384 |
| `Nagaoka.electron_spectrum` | 17,095 | 180 |
| `Nagaoka.sharp_pauli` | 29,573 | 481 |
| `Nagaoka.all_ground_spins` | 30,397 | 834 |
| `Nagaoka.macroscopic_spin_drop` | 30,409 | 846 |

The complete sorted declaration lists are archived as two compact union tables,
[local.tsv](verification/local.tsv) and
[external.tsv.gz](verification/external.tsv.gz), whose 20 reconstructed
per-theorem SHA-256 digests are verified against
[closures.sha256](verification/closures.sha256) by
`python3 -B scripts/check.py --manifest`. For example, the project-local
dependencies of `Nagaoka.macroscopic_spin_drop` can be listed via:

```sh
awk -F '\t' 'NR>1 && $11 == "1" {print $1}' docs/verification/local.tsv
```

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), Darwin 27.2.0, arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 (standard library only for `scripts/check.py`) |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `nanoda_bin` SHA-256 (advisory) | `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c` (`0.4.17`) |
| `Lean SHA256` (54 Lean files) | `d7ac001f979c065ede6ec0b29f3c510dbc74349f484d996f476cafb0f105a971` |
| `Inputs SHA256` (65 verification inputs) | `ba96e8323a8847a6d26d46a5451d02ec0703b58b89307bab571682c6b97afc69` |
| Lean source inventory | 54 files, all starting with `module`, longest file 264 physical lines |
| `Challenge.lean` | 264 physical lines, 11,283 bytes; six targeted `Mathlib.*` imports |

All toolchain binary digests are recorded in
[binaries.sha256](verification/binaries.sha256), and the archived evidence
digests are recorded in [evidence.sha256](verification/evidence.sha256).

## Reproducing the verification

Start from a clean checkout of this repository with Git, Bash, `elan`, and
Python 3.9 or newer installed, and run all commands from the repository root:

```sh
python3 -B scripts/check.py --manifest
shasum -a 256 -c docs/verification/sources.sha256
(cd docs/verification && shasum -a 256 -c evidence.sha256)
lake exe cache get
./scripts/verify.sh --nanoda
```

On Linux, substitute `sha256sum -c` if `shasum` is not installed. Omitting
`--nanoda` runs all mandatory build, audit, and dual-kernel (`con-ron` and
Lean) stages without the advisory checker. To run Lake Comparator alone on a
prepared checkout, invoke `./scripts/compare.sh`.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/7bed2344ec58b90a2dd1e6afc738daaee4c937f5)
at commit `7bed2344ec58b90a2dd1e6afc738daaee4c937f5`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/scripts/submission_contract.py#L1080),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/scripts/verify_submission.py#L1442)
locally against this standalone repository. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID checksum
extraction (`0009-0002-7439-7066`), arXiv and MSC2020 classifications, ten
targets with three permitted axioms and no `external_kernels`, verbatim
Apache-2.0 `LICENSE` matching `CITATION.cff` and `formalization.yaml`, nine
pinned packages, and 54 `module` Lean files with `Challenge.lean` importing
only `Mathlib.*` modules within both the 1,000-line / 100 KiB hard cap and the
300-line / 32 KiB preferred bound.

<details>
<summary>Reproducing the PalomarSubmission static check</summary>

Set `PALOMAR` to a local checkout of `PalomarRegistry/PalomarSubmission` at
commit `7bed2344ec58b90a2dd1e6afc738daaee4c937f5` with Python 3.11+ and PyYAML
installed, and run from the repository root:

```sh
python3 -B - <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path
root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
import yaml
from scripts import submission_contract as sc, source_requirements as sr, verify_submission as vs
rev = subprocess.check_output(["git", "-C", str(pal), "rev-parse", "HEAD"], text=True).strip()
assert rev == "7bed2344ec58b90a2dd1e6afc738daaee4c937f5"
assert vs.ROOT == pal
print("PalomarSubmission", rev, "PyYAML", yaml.__version__)
m = sc.load_formalization_metadata(root / "formalization.yaml")
p = sc.normalized_provenance(m)
print(m["version"], p["result_origin"], p["repository_role"], m["classification"])
assert sc.declared_orcids(m, p) == ["0009-0002-7439-7066"]
c = vs.load_comparator_config(root / "comparator.json")
assert c["theorem_names"] == m["alignment"]["targets"] and "external_kernels" not in c
print(len(c["theorem_names"]), "targets and", len(c["permitted_axioms"]), "axioms")
lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == m["project"]["license"] == "Apache-2.0"
print(lic.name, hashlib.sha256(lic.read_bytes()).hexdigest())
t = (root / "lean-toolchain").read_text().strip()
rc = json.loads((pal / "checker-revisions.json").read_text())["checkers"][t]
print("Lean", vs.supported_toolchain(t), "Registry con-ron", rc["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
e, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert all(i.startswith("Mathlib.") for i in headers[q].imports)
assert q.stat().st_size <= vs.MAX_CHALLENGE_BYTES
assert sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES
print(e["files_checked"], "Lean modules. Challenge imports:", ", ".join(headers[q].imports))
print("Static checks passed.")
PY
```

</details>

## Platform differences and limitations

On Linux, Lake Comparator isolates builds using `bubblewrap` and unprivileged
user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the entire process tree in
macOS Seatbelt (`sandbox-exec`) with a fresh temporary `HOME`, disabled network
access, and writes restricted to `.lake/`, the temporary directory, and
`/dev/null`, passing `--inadvisably-no-sandbox` to Lake (which prints the
`WARNING: Sandbox disabled` line at the top of
[comparator.log](verification/comparator.log)). Local scripts should only be
executed on trusted checkouts.

The pinned Palomar
[checker table](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/checker-revisions.json#L52-L59)
pairs Lean 4.36.0 with a `con-ron` build tagged `v4.37.0-rc2`, whereas the
local run used the `con-ron` binary bundled with Lean 4.36.0. Hosted Linux
GitHub Actions execution (e.g., on `palomar-standard-v1` or
`palomar-namespace-16x32-v1`), live ORCID lookup, Verso HTML rendering, Palomar
Registry acceptance, and independent peer review are outside the scope of this
local verification record.
