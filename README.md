# Macroscopic Spin Reduction from Two Holes in the Infinite-U Hubbard Model on the Square Torus

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves ten closed
theorems establishing that removing exactly two electrons from the half-filled,
single-orbital, infinite-repulsion ($U = \infty$) Hubbard model on a periodic
square torus reduces the total spin by a positive fraction of the system volume
in **every** ground multiplet, even though the total energy advantage over the
fully polarized ferromagnetic state vanishes as $O(L^{-2})$. The result holds
uniformly over the entire ground space, including any accidental degeneracies
between distinct total-spin sectors. All ten theorems are proved from first
principles using only Lean's three standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`) and are independently verified by both
Lean's default kernel and `con-ron`.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Model and main theorem

Consider spin-$1/2$ electrons on the periodic two-dimensional square torus
$X = (\mathbb Z / L\mathbb Z)^2$ with $V = L^2$ sites, one orbital per site,
zero magnetic flux, and $N_e = L^2 - 2$ electrons (exactly two holes). Double
occupancy is strictly excluded ($U = \infty$) in every finite box, leaving a
singly occupied spin-$1/2$ electron at each of the $V - 2$ occupied sites and
maximum total spin $S_{\max} = N_e / 2 = (L^2 - 2)/2$.

With nearest-neighbor electron hopping $+1$ in both lattice directions (which
on every even-$L$ bipartite torus is unitarily equivalent to the standard
electron hopping $-1$ via the staggered sublattice unitary
$\prod_x (-1)^{(x_1 + x_2) n_x}$),
let $E_0$ denote the lowest total energy of the projected two-hole Hamiltonian,
let $E_S$ denote the infimum of the energy expectation over normalized physical
states with total-spin Casimir eigenvalue $S^2 = S(S + 1)$, and let
$E_F = E_{S_{\max}}$ denote the minimum energy in the fully spin-polarized
sector.

The main theorem [`Nagaoka.macroscopic_spin_drop`](Challenge.lean#L256)
establishes the existence of universal positive constants $c, c_1, c_2 > 0$ and
a threshold $L_0 \ge 4$ such that for every even $L \ge L_0$,

```math
\frac{c_1}{L^2} \le E_F - E_0 \le \frac{c_2}{L^2},
\qquad
\exists S \ge 0,\quad E_S = E_0 \text{ (nonempty sector)},
\qquad
\forall S,\quad E_S = E_0 \implies S_{\max} - S \ge c L^2.
```

The formalization witnesses these constants explicitly with
$c = 10^{-120}$, $c_1 = 1/8$, $c_2 = 64$, and $L_0 = 10^{50}$. These constants
are deliberately conservative existence witnesses rather than optimal numerical
bounds. In fact, for the hopping-$+1$ Hamiltonian directly, the two-sided
energy window [`Nagaoka.energy_window`](Challenge.lean#L220) already holds for
every integer $L \ge 4$, and the explicit spin-deficit bounds in
[`Nagaoka.all_ground_spins`](Challenge.lean#L244) hold for every integer
$L \ge 10^{50}$ (without requiring $L$ to be even).

## Why a variational instability alone is not enough

Write $w_L = 4 \sin^2(\pi / L)$ and let $K = H + 8$ be the nonnegative shifted
Hamiltonian. The exact minimum energy in the fully polarized sector is
$E_F = -8 + w_L$, achieved by an antisymmetric two-hole Slater determinant.
Introducing a planar spiral spin texture yields a state whose energy
expectation equals $E_F$, and a single orthogonal descent step
$\Phi = \Psi - \frac{1}{16}(H - E_F)\Psi$ lowers the shifted ground-state
energy strictly below $w_L$:

```math
E_0 + 8 \le \left(1 - \frac{1}{128}\right) w_L.
```

Because $E_F - E_0 = O(L^{-2})$ vanishes as $L \to \infty$, constructing a
single trial state below $E_F$ shows only that full polarization is unstable;
it does not prevent a ground state from having $o(L^2)$ down spins. To rule out
all sub-macroscopic spin deficits uniformly across every ground multiplet,
[`Nagaoka.sharp_pauli`](Challenge.lean#L236) proves a sharp finite-volume
exclusion lower bound: for every $\varepsilon > 0$, there exist $\delta > 0$
and $L_0 \in \mathbb N$ such that every physical state $g$ of fixed down-spin
number $m \le \delta L^2$ (`Weight m g`) on any torus of side $L \ge L_0$
satisfies

```math
\mathrm{kinetic}(g) = \langle g, (H + 8) g \rangle \ge (1 - \varepsilon) w_L \lVert g \rVert^2.
```

Taking $\varepsilon = 1/256$ yields $\langle g, K g \rangle \ge (1 - 1/256) w_L
\lVert g \rVert^2$ whenever $L \ge 10^{50}$ and $m \le 10^{-120} L^2$. For any
ground multiplet of total spin $S \ge 0$, the highest-weight reduction
[`Nagaoka.highest_weight`](Challenge.lean#L193) constructs a nonzero ground
eigenstate with exactly $m = S_{\max} - S$ down spins, which would violate one
of the two inequalities if $S_{\max} - S \le 10^{-120} L^2$.

To preserve the sharp leading coefficient $1$ in the exclusion estimate, the
proof pairs each row with an adjacent auxiliary row to restore the spin
background along arbitrary hole displacements, sums displacement weights at the
arrival configuration (avoiding any logarithmic factor in $L$), controls the
probability mass on exceptional high-density sites by two successive
displacement averages, and subtracts a one-dimensional periodic zero-mean
primitive of the exceptional gradient before invoking the cyclic Poincaré
inequality.

## Reading the formal specification

The independent specification [Challenge.lean](Challenge.lean) imports only six
targeted `Mathlib` modules, defines all 44 model constants, and places one
intentional `by sorry` placeholder at each of the ten target theorems.

* **Ordered-hole and electron representations.** A configuration is indexed by
  two hole coordinates $x, y \in (\mathbb Z / L\mathbb Z)^2$ and the finite set
  $D$ of sites carrying down-spin electrons. The predicate
  [`Legal x y D`](Challenge.lean#L25) requires $x \ne y$ and $x, y \notin D$;
  all other sites carry up-spin electrons, and illegal amplitudes vanish
  (including at hole collisions $x = y$). In the electron representation
  [`Electron`](Challenge.lean#L91), coefficients $F(x, y, D)$ are symmetric in
  $(x, y)$ so each unordered vacancy pair appears twice, and the physical
  electron squared norm is [`mass F / 2`](Challenge.lean#L174). In the
  ordered-hole representation [`Physical`](Challenge.lean#L31), amplitudes
  $g(x, y, D)$ are antisymmetric in $(x, y)$, and the factor $1/\sqrt{2}$ is
  absorbed into the unitary sign gauge transform
  [`ordered`](Challenge.lean#L108) built from any site ordering
  `ρ : OrderingOf (Site L)`.
* **Spin sectors and Lean infima.** [`Weight m`](Challenge.lean#L34) fixes the
  number of down spins to $|D| = m$, whereas [`Spin S`](Challenge.lean#L148)
  enforces the Casimir eigenvalue equation
  $S^2 g = (S^- S^+ + S^z(S^z + 1)) g = S(S + 1) g$ for real $S$; physical
  total spins correspond to $S \ge 0$. In Lean's real-number library, the
  infimum `sInf ∅` of the empty set equals $0$; because $E_0 < 0$ is proved for
  all $L \ge 3$, no empty sector can ever satisfy $E_S = E_0$. The typeclass
  `[NeZero L]` equips `ZMod L` with its finite cyclic group structure and
  follows immediately from $L \ge 4$.

## Verified theorems

All ten comparison targets specified in [comparator.json](comparator.json) are
closed theorems in the `Nagaoka` namespace. The proof development in `Nagaoka/`
and [Solution.lean](Solution.lean) is built from an independent copy of the 44
model definitions and never imports `Challenge.lean`.

| Theorem | Specification | Proof | Verified content |
| --- | --- | --- | --- |
| `Nagaoka.zero_mode` | [Challenge](Challenge.lean#L163) | [Solution](Solution.lean#L12) | Antisymmetry restricts any normalized physical two-hole state to put at most one hole in the spatially constant mode, $\lVert p_1 g \rVert^2 + \lVert p_2 g \rVert^2 \le 1$. |
| `Nagaoka.microscopic_model` | [Challenge](Challenge.lean#L168) | [Solution](Solution.lean#L17) | For $L \ge 4$, the torus has $L^2$ sites and four distinct nonzero nearest-neighbor steps; for every site ordering $\rho$, the canonical anticommutation sign gauge map is an invertible isometry ($\mathrm{mass}(\mathrm{ordered}_\rho F) = \mathrm{mass}(F)/2$) intertwining `electronH ρ` with `H` and preserving every `Spin S` eigenspace. |
| `Nagaoka.finite_spectrum` | [Challenge](Challenge.lean#L181) | [Solution](Solution.lean#L34) | For $L \ge 4$, `H` preserves `Physical`, is symmetric under `pair`, and satisfies the Dirichlet identity $\mathrm{kinetic}(g) = \mathrm{energy}(g) + 8 \mathrm{mass}(g) \in [0, 16 \mathrm{mass}(g)]$; the ground energy $E_0$ is attained by a normalized eigenstate, the saturated sector and at least one nonnegative ground spin sector are nonempty, and every nonempty spin-sector minimum $E_S$ is attained by an eigenstate. |
| `Nagaoka.highest_weight` | [Challenge](Challenge.lean#L193) | [Solution](Solution.lean#L48) | Any nonzero physical energy eigenstate $g$ yields, via projection onto a magnetization sector and iterated raising $S^+$, a nonzero highest-weight eigenstate of the same energy with fixed down-spin count $m$, total spin $S_{\max} - m \ge 0$, and $S = S_{\max} - m$ whenever `Spin S g` holds with $S \ge 0$. |
| `Nagaoka.spiral_correction` | [Challenge](Challenge.lean#L203) | [Solution](Solution.lean#L58) | For $L \ge 4$, the spiral trial state $\Psi$ has exact norm squared $2^{L^2 - 2} \cdot 2L^4$ and energy expectation $E_F \lVert \Psi \rVert^2$; its residual $R = (H - E_F)\Psi$ is fiberwise orthogonal to the spin texture and to $\Psi$, satisfies $w_L \lVert \Psi \rVert^2 \le 8 \lVert R \rVert^2$, and yields $\Phi = \Psi - \frac{1}{16} R$ with $\lVert \Phi \rVert^2 = \lVert \Psi \rVert^2 + \lVert R \rVert^2 / 256 > 0$ and $\mathrm{kinetic}(\Phi) \le (1 - 1/128) w_L \lVert \Phi \rVert^2$. |
| `Nagaoka.energy_window` | [Challenge](Challenge.lean#L220) | [Solution](Solution.lean#L80) | For every $L \ge 4$, $E_F + 8 = 4\sin^2(\pi/L)$, $0 \le E_0 + 8 \le (1 - 1/128)(E_F + 8)$, and $1/8 \le (E_F - E_0)L^2 \le 64$. |
| `Nagaoka.electron_spectrum` | [Challenge](Challenge.lean#L227) | [Solution](Solution.lean#L91) | For every $L \ge 4$ and site ordering $\rho$, `electronH ρ` has a normalized ground eigenstate ($\mathrm{mass}(F) = 2$) of energy $E_0$, and both the full and spin-restricted Rayleigh expectation sets coincide exactly with those of `H`. |
| `Nagaoka.sharp_pauli` | [Challenge](Challenge.lean#L236) | [Solution](Solution.lean#L101) | For every $\varepsilon > 0$, there exist $\delta > 0$ and $L_0 \in \mathbb N$ such that every physical state of fixed down-spin number $m \le \delta L^2$ (`Weight m g`) on any torus of side $L \ge L_0$ satisfies $(1 - \varepsilon) \cdot 4\sin^2(\pi/L) \mathrm{mass}(g) \le \mathrm{kinetic}(g)$. |
| `Nagaoka.all_ground_spins` | [Challenge](Challenge.lean#L244) | [Solution](Solution.lean#L109) | For every integer $L \ge 10^{50}$, every ground spin sector ($E_S = E_0$) and every nonzero ground eigenstate of definite spin (in either ordered-hole or electron representation) satisfies $S_{\max} - S \ge 10^{-120} L^2$, and every nonzero ordered-hole ground eigenstate of fixed down-spin count satisfies $m > 10^{-120} L^2$. |
| `Nagaoka.macroscopic_spin_drop` | [Challenge](Challenge.lean#L256) | [Solution](Solution.lean#L123) | Existence of universal constants $c, c_1, c_2 > 0$ and $L_0 \ge 4$ such that for all even $L \ge L_0$, $c_1 / L^2 \le E_F - E_0 \le c_2 / L^2$, a nonnegative ground spin sector exists, and every minimizing spin sector satisfies $S_{\max} - S \ge c L^2$. |

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical guide
mapping every stage of the proof to the fifty Lean implementation modules under
`Nagaoka/` and discussing the related physics literature.

## Scope and limitations

All bounds are derived analytically over Mathlib and checked directly by the
Lean kernel; no floating-point diagonalization, numerical extrapolation, or
external table enters any proof. The formalization leaves the following
questions outside its scope:

* **Ground-state spin value and excitations:** the theorems prove a uniform
  positive spin deficit $S_{\max} - S \ge c L^2$ in every ground multiplet, but
  do not determine whether the ground state is a spin singlet ($S = 0$), the
  exact limiting spin density, the total ground-state momentum, or the first
  excitation gap above $E_0$.
* **Optimality of constants:** the witnesses $c = 10^{-120}$, $c_1 = 1/8$,
  $c_2 = 64$, and $L_0 = 10^{50}$ establish unconditional existence rather than
  tight numerical thresholds.
* **Other parameter regimes:** the energy comparison fixes $U = \infty$ in each
  finite box and compares spin sectors at fixed particle number $N_e = L^2 - 2$.
  No extrapolation is made to finite repulsion $U < \infty$, two-hole binding
  energies across different particle numbers, three-dimensional or non-square
  lattices, arbitrary hole counts, or fixed positive hole densities.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.9 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the offline manifest check
and full local verification protocol:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
./scripts/verify.sh --nanoda
```

The offline command `python3 -B scripts/check.py --manifest` checks the
recorded SHA-256 digests of all 65 verification inputs and all archived
evidence files without invoking Lean. [`scripts/verify.sh`](scripts/verify.sh)
creates a fresh isolated project copy with an empty `.lake/build` directory
(cloning only the pinned dependency checkouts and Mathlib cache), audits all
metadata, license text, `module` headers, prohibited tokens, and import-graph
structure, performs a clean build of `Challenge` and `Solution`, verifies the
three permitted axioms on both `Axioms.lean` and an independently restated copy
of `Challenge.lean` in a fresh namespace, audits every local kernel declaration
and compares all 44 model definitions body-for-body via
[`scripts/Interface.lean`](scripts/Interface.lean), runs
[`scripts/compare.sh`](scripts/compare.sh) with both Lean's default kernel and
`con-ron --jobs=2 --verified`, and replays the hashed NDJSON exports directly
with both kernels. The optional `--nanoda` flag adds a separate advisory check
that also prints all ten theorem types and axioms. To run Lake Comparator alone
on an existing checkout, invoke `./scripts/compare.sh`.

See [docs/Verification.md](docs/Verification.md) for measured timings, memory
usage, per-theorem dependency counts, platform isolation details, and
`PalomarSubmission` static validation records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex developed and
implemented the Lean proofs, verification scripts, and documentation. No
theorem from any background paper is assumed as an external dependency, and the
checks recorded here constitute a local self-assessment rather than independent
peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
