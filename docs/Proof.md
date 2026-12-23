# Proof Guide: Macroscopic Spin Reduction from Two Holes on the Square Torus

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md)

This guide outlines the complete mathematical proof formalized in Lean 4 and
maps each stage to the fifty implementation modules under `Nagaoka/`. We follow
the notation of the [overview](../README.md): $X = (\mathbb Z / L\mathbb Z)^2$
is the periodic square torus of side $L$, $V = L^2$, $N_e = V - 2$,
$S_{\max} = (L^2 - 2)/2$, and $w_L = 4 \sin^2(\pi / L)$. All estimates are
finite sums with explicit constants independent of $L$, the down-spin number
$m$, and the trial state; no numerical diagonalization, floating-point
arithmetic, or external theorem is assumed anywhere in the development.

## Module architecture

The fifty implementation modules under `Nagaoka/` organize the proof into the
following dependency stages:

| Mathematical stage | Lean modules |
| --- | --- |
| Lattice geometry, ordered-hole & electron representations, and hopping | [`Model.lean`](../Nagaoka/Model.lean) $\to$ [`Hopping.lean`](../Nagaoka/Hopping.lean) $\to$ [`Electrons.lean`](../Nagaoka/Electrons.lean) $\to$ [`SpinModel.lean`](../Nagaoka/SpinModel.lean) |
| Quadratic forms, Dirichlet identity, and fermionic sign gauge equivalence | [`Forms.lean`](../Nagaoka/Forms.lean), [`Transport.lean`](../Nagaoka/Transport.lean) $\to$ [`Dirichlet.lean`](../Nagaoka/Dirichlet.lean) $\to$ [`Fermion.lean`](../Nagaoka/Fermion.lean) |
| Compactness, variational attainment, $SU(2)$ Casimir, and highest-weight reduction | [`Compact.lean`](../Nagaoka/Compact.lean) $\to$ [`Variational.lean`](../Nagaoka/Variational.lean); [`Ladder.lean`](../Nagaoka/Ladder.lean) $\to$ [`Casimir.lean`](../Nagaoka/Casimir.lean) $\to$ [`Symmetry.lean`](../Nagaoka/Symmetry.lean) $\to$ [`Highest.lean`](../Nagaoka/Highest.lean) |
| Zero-mode exclusion, cyclic Poincaré inequality, and exact saturated energy | [`Zero.lean`](../Nagaoka/Zero.lean) $\to$ [`Character.lean`](../Nagaoka/Character.lean) $\to$ [`Poincare.lean`](../Nagaoka/Poincare.lean); [`Rows.lean`](../Nagaoka/Rows.lean) $\to$ [`Saturation.lean`](../Nagaoka/Saturation.lean) |
| Spiral trial state, single-spin-toggle residual lower bound, and energy window | [`Spiral.lean`](../Nagaoka/Spiral.lean) $\to$ [`SpiralMean.lean`](../Nagaoka/SpiralMean.lean) $\to$ [`Residual.lean`](../Nagaoka/Residual.lean) $\to$ [`Gain.lean`](../Nagaoka/Gain.lean) $\to$ [`Bridge.lean`](../Nagaoka/Bridge.lean) |
| Plaquette loop bounds, two-row spin-restoring paths, and arrival-indexed scale sum | [`Squares.lean`](../Nagaoka/Squares.lean) $\to$ [`Plaquette.lean`](../Nagaoka/Plaquette.lean) $\to$ [`Slide.lean`](../Nagaoka/Slide.lean) $\to$ [`Strip.lean`](../Nagaoka/Strip.lean) $\to$ [`Path.lean`](../Nagaoka/Path.lean); [`Arc.lean`](../Nagaoka/Arc.lean) $\to$ [`Radius.lean`](../Nagaoka/Radius.lean) $\to$ [`Travel.lean`](../Nagaoka/Travel.lean) $\to$ [`Scale.lean`](../Nagaoka/Scale.lean) |
| Variable-radius tent interpolation and gradient energy control | [`Tent.lean`](../Nagaoka/Tent.lean) $\to$ [`Gradient.lean`](../Nagaoka/Gradient.lean) $\to$ [`Overlap.lean`](../Nagaoka/Overlap.lean) $\to$ [`Pairs.lean`](../Nagaoka/Pairs.lean) |
| Periodic zero-mean primitive and sharp single-row variance estimate | [`Primitive.lean`](../Nagaoka/Primitive.lean) $\to$ [`Sharp.lean`](../Nagaoka/Sharp.lean) |
| Two-stage displacement averaging for exceptional-set probability mass | [`Average.lean`](../Nagaoka/Average.lean) $\to$ [`Field.lean`](../Nagaoka/Field.lean) $\to$ [`Column.lean`](../Nagaoka/Column.lean) $\to$ [`Heavy.lean`](../Nagaoka/Heavy.lean) |
| Assembly of sharp Pauli exclusion, macroscopic spin drop, and electron spectrum | [`Loss.lean`](../Nagaoka/Loss.lean) $\to$ [`FieldSharp.lean`](../Nagaoka/FieldSharp.lean) $\to$ [`Lengths.lean`](../Nagaoka/Lengths.lean) $\to$ [`Pauli.lean`](../Nagaoka/Pauli.lean) $\to$ [`Dilute.lean`](../Nagaoka/Dilute.lean) $\to$ [`Drop.lean`](../Nagaoka/Drop.lean) $\to$ [`ElectronGround.lean`](../Nagaoka/ElectronGround.lean) $\to$ [`Solution.lean`](../Solution.lean) |

## 1. Microscopic electron model and ordered-hole gauge

In [`Nagaoka/Model.lean`](../Nagaoka/Model.lean),
[`Nagaoka/Hopping.lean`](../Nagaoka/Hopping.lean),
[`Nagaoka/Electrons.lean`](../Nagaoka/Electrons.lean), and
[`Nagaoka/Fermion.lean`](../Nagaoka/Fermion.lean), we relate the projected
two-hole electron Hamiltonian to the ordered-hole representation. Choose any
bijection $\rho : X \to \lbrace 0, \ldots, V - 1 \rbrace$ fixing a total ordering of the
lattice sites, and place the $N_e = V - 2$ electron creation operators in
increasing $\rho$-order. A Fock basis state is uniquely determined by the
unordered pair of empty sites $\lbrace x, y \rbrace$ and the subset
$D \subseteq X \setminus \lbrace x, y \rbrace$ of sites holding down-spin electrons (the predicate `Legal x y D`);
all remaining occupied sites hold up-spin electrons.

In the electron representation `Electron`, amplitudes $F(x, y, D)$ are symmetric
in $(x, y)$ and vanish outside `Legal`, so each unordered basis vector is listed
twice and its physical squared norm equals `mass F / 2`. When an electron hops
from $z$ to a neighboring empty site $x$ (with the other hole fixed at $y$),
annihilating at $z$ and creating at $x$ produces the canonical anticommutation
sign `carSign ρ x y z = (-1)^(before ρ z x y + before ρ x z y)`, where
`before ρ t a b` counts occupied sites preceding $t$ in $\rho$-order, and the
down-spin set updates to $\tau_{xz}(D)$ (`exchange x z D`).

Defining the site-ordering phase and ordered-hole transform by

```math
\eta_\rho(x, y) = (-1)^{\rho(x) + \rho(y) + [\rho(y) < \rho(x)]},
\qquad
(\mathrm{ordered}_\rho F)(x, y, D) = \frac{\eta_\rho(x, y)}{\sqrt{2}} F(x, y, D),
```

lemma [`fermion_phase`](../Nagaoka/Fermion.lean#L97) proves the exact identity

```math
\eta_\rho(x, y) \mathrm{carSign}_\rho(x, y, z) = -\eta_\rho(z, y)
```

for all pairwise distinct $x, y, z \in X$, including hops wrapping across
periodic torus boundaries. Together with
[`ordered_mass`](../Nagaoka/Fermion.lean#L51) and
[`gauge_intertwines`](../Nagaoka/Fermion.lean#L139), this yields an invertible
isometry from `Electron` onto `Physical`, antisymmetric in $(x, y)$, that
intertwines `electronH ρ` with `H` and commutes with spin flips (which never
cross sites in the site-ordered basis). When $L \ge 4$,
[`four_distinct`](../Nagaoka/Bridge.lean#L51) verifies that the four nearest
neighbors $\lbrace \pm e_1, \pm e_2 \rbrace$ are distinct and nonzero. On even $L$ tori,
the bipartite sublattice sign $(-1)^{x_1 + x_2}$ makes bare electron hopping
$+1$ unitarily equivalent to standard electron hopping $-1$.

## 2. Dirichlet form, finite-box attainment, and highest-weight reduction

In [`Nagaoka/Dirichlet.lean`](../Nagaoka/Dirichlet.lean), for each positive
lattice step $a \in \lbrace e_1, e_2 \rbrace$, define the unitary transport operator
$(T_a g)(x, y, D) = g(x + a, y, \tau_{x, x+a} D)$ on the extended space (with
illegal amplitudes zero). Because $T_{-a} = T_a^{-1}$ and blocked hops into a
hole collision $x + a = y$ cancel between forward and backward endpoints,
[`dirichlet`](../Nagaoka/Dirichlet.lean#L102) and
[`kinetic_bounds`](../Nagaoka/Dirichlet.lean#L106) establish

```math
\mathrm{kinetic}(g)
  := \sum_{a \in \lbrace e_1, e_2 \rbrace} \Bigl(
       \lVert (T_a - 1) g \rVert^2 + \lVert (T_a - 1)(\mathrm{turn}(g)) \rVert^2
     \Bigr)
   = \langle g, H g \rangle + 8 \lVert g \rVert^2,
\qquad
0 \le \mathrm{kinetic}(g) \le 16 \lVert g \rVert^2,
```

for every physical $g$, where `pair` denotes the real part of the complex inner
product and `H` is symmetric ([`adj_H`](../Nagaoka/Dirichlet.lean#L68)).
Compactness of the unit sphere in each closed finite-dimensional subspace
([`minimum`](../Nagaoka/Compact.lean#L93)) and a single variational step
$g - \frac{1}{16}(H - E_0) g$ prove that the infimum $E_0$ and every nonempty
spin-sector infimum $E_S$ are attained by actual eigenstates
([`ground_exists`](../Nagaoka/Variational.lean#L102),
[`ES_eigen`](../Nagaoka/Highest.lean#L115)). Because $E_0 < 0$ for all $L \ge 3$
([`ground_nonzero`](../Nagaoka/Bridge.lean#L61)), Lean's convention `sInf ∅ = 0`
never produces spurious ground sectors
([`ground_has_sector`](../Nagaoka/Bridge.lean#L64)).

In [`Nagaoka/Ladder.lean`](../Nagaoka/Ladder.lean),
[`Nagaoka/Casimir.lean`](../Nagaoka/Casimir.lean),
[`Nagaoka/Symmetry.lean`](../Nagaoka/Symmetry.lean), and
[`Nagaoka/Highest.lean`](../Nagaoka/Highest.lean), the spin raising and
lowering operators $S^+$ (`raise`) and $S^-$ (`lower`) are proved mutually
adjoint on `Physical` ([`adj_raise`](../Nagaoka/Ladder.lean#L155)), satisfy
$[S^+, S^-] = 2 Z_m$ with $Z_m = S_{\max} - m$ on states of fixed down-spin
count $|D| = m$ ([`comm_spin`](../Nagaoka/Casimir.lean#L13)), and commute with
`H`, so the Casimir operator $S^2 = S^- S^+ + S^z(S^z + 1)$ commutes with `H`
([`H_casimir`](../Nagaoka/Symmetry.lean#L80)) and with magnetization projection
`block` ([`Spin.block`](../Nagaoka/Casimir.lean#L114)). Starting from any
nonzero energy eigenstate $g$, selecting a nonzero magnetization block
`block i g` and iterating $S^+$ until the final nonzero iterate $f$ satisfies
$S^+ f = 0$ yields a highest-weight eigenstate of the same energy with
$Z_m \ge 0$ (since $\lVert S^- f \rVert^2 = 2 Z_m \lVert f \rVert^2$) and
$S^2 f = Z_m(Z_m + 1) f$; whenever `Spin S g` holds with $S \ge 0$, this forces
$S = S_{\max} - m$ ([`top_representative`](../Nagaoka/Highest.lean#L63),
[`top_of_spin`](../Nagaoka/Highest.lean#L78),
[`ground_sector`](../Nagaoka/Highest.lean#L141)).

## 3. Zero-mode exclusion and the exact saturated ground energy

For any physical state $g$, projecting successively onto the constant mode in
each hole coordinate and using $p_1 p_2 g = 0$, which follows from antisymmetry
$g(y, x, D) = -g(x, y, D)$, gives
[`zero_mode_bound`](../Nagaoka/Zero.lean#L61):
$\lVert p_1 g \rVert^2 + \lVert p_2 g \rVert^2 \le \lVert g \rVert^2$.
Decomposing each hole coordinate along rows and columns via orthogonal
projections yields [`two_row_bound`](../Nagaoka/Rows.lean#L100):

```math
\sum_{i=1}^{2} \sum_{b=1}^{2} V_{i, b}(g)
  \ge 2 \lVert g \rVert^2 - \lVert p_1 g \rVert^2 - \lVert p_2 g \rVert^2
  \ge \lVert g \rVert^2,
```

where $V_{i, b}(g)$ sums the row variances
$\mathrm{dev}(f) = \sum_{x \in \mathbb Z / L\mathbb Z} |f(x) - \mathrm{avg}(f)|^2$
along lines in direction $b$ for hole $i$. On $\mathbb Z / L\mathbb Z$,
orthogonality of cyclic characters yields Parseval's identity and the sharp
cyclic Poincaré inequality
[`poincare`](../Nagaoka/Poincare.lean#L68):
$w_L \mathrm{dev}(f) \le \sum_x |f(x + 1) - f(x)|^2$, with
$16 \le L^2 w_L \le 64$ ([`w_bounds`](../Nagaoka/Character.lean#L94)).

In the fully polarized sector ($m = 0$, $D = \varnothing$), spin transport
acts trivially, so [`up_lower`](../Nagaoka/Saturation.lean#L40) gives
$\mathrm{kinetic}(g) \ge w_L \lVert g \rVert^2$. Equality is attained by the
Slater determinant $f(x, y) = \chi(x) - \chi(y)$ with
$\chi(x) = e^{2\pi i x_1 / L}$ on $D = \varnothing$
([`polar_eigen`](../Nagaoka/Saturation.lean#L114)), proving the exact saturated
energy $E_F + 8 = w_L$ ([`saturated_energy`](../Nagaoka/Saturation.lean#L127)).

## 4. Spiral trial state, single-spin-toggle residual, and energy window

Define $\Psi(x, y, D) = (\chi(x) - \chi(y)) \prod_{t \in D} \chi(t)$ on legal
configurations and $0$ otherwise ([`spiral`](../Nagaoka/Spiral.lean#L65)),
averaging uniformly over all $2^{V - 2}$ spin assignments $D$ at each hole
pair. Factoring out the spin-texture product $T(D) = \prod_{t \in D} \chi(t)$,
a hop $x \to x + a$ contributes
$f(x + a, y)(1 + [\chi(-a) - 1] \mathbf 1_{x + a \in D})$. Averaging over $D$
produces [`mean_local`](../Nagaoka/Spiral.lean#L138),
[`spiral_norm`](../Nagaoka/SpiralMean.lean#L121),
[`spiral_energy`](../Nagaoka/SpiralMean.lean#L140), and the fiberwise
orthogonality identity [`spiral_H_texture`](../Nagaoka/SpiralMean.lean#L86):

```math
\lVert \Psi \rVert^2 = 2^{V - 2} \cdot 2L^4,
\qquad
\langle \Psi, H \Psi \rangle = E_F \lVert \Psi \rVert^2,
\qquad
\sum_D (H \Psi - E_F \Psi)(x, y, D) \overline{T(D)} = 0 \quad (\forall x, y).
```

To lower-bound the residual $R_e = (H - e)\Psi$ for any $e \in \mathbb R$ when
$L \ge 3$, consider any pair $(x, y)$ with $x_2 \ne y_2$, so that
$z = x + e_1$ is necessarily occupied. After dividing out $T(D)$, flipping the
single spin bit at $z$ changes **only** the rightward hop term from $x$ to $z$:
vertical hops carry $\chi(\pm e_2) = 1$, hops of the second hole occur on a
different row, and the leftward hop from $x$ reaches $x - e_1 \ne x + e_1$
since $L \ge 3$. Lemma [`residual_diff`](../Nagaoka/Residual.lean#L85) shows
that the squared magnitude of this single-bit difference equals
$w_L |f(z, y)|^2$. Summing over the involution toggling $z \in D$ yields
$w_L \cdot 2^{V - 2} |f(z, y)|^2 \le 4 \sum_D |R_e(x, y, D)|^2$. Pairs with
$x_2 = y_2$ are handled by shifting $x$ vertically by one step (leaving
$|f(x + e_1, y)|^2$ unchanged and covering each site at most twice), proving
[`residual_lower`](../Nagaoka/Gain.lean#L58):
$w_L \lVert \Psi \rVert^2 \le 8 \lVert R_e \rVert^2$.

Setting $R = (H - E_F)\Psi$ and $\Phi = \Psi - \frac{1}{16} R$, fiberwise
orthogonality ([`rem_texture`](../Nagaoka/Gain.lean#L70),
[`rem_orthogonal`](../Nagaoka/Gain.lean#L76)) and
$\langle R, (H + 8) R \rangle \le 16 \lVert R \rVert^2$ yield

```math
\lVert \Phi \rVert^2 = \lVert \Psi \rVert^2 + \frac{\lVert R \rVert^2}{256},
\qquad
\mathrm{kinetic}(\Phi)
  \le w_L \lVert \Psi \rVert^2 - \frac{\lVert R \rVert^2}{16}
  \le \left(1 - \frac{1}{128}\right) w_L \lVert \Phi \rVert^2
```

([`improved_norm`](../Nagaoka/Gain.lean#L91),
[`improved_bound`](../Nagaoka/Gain.lean#L101)). Dividing by
$\lVert \Phi \rVert^2$ and combining with $0 \le E_0 + 8$ and
$16 \le L^2 w_L \le 64$ gives $E_0 + 8 \le (1 - 1/128) w_L$ and
$1/8 \le (E_F - E_0) L^2 \le 64$ for all $L \ge 4$
([`strict_gain`](../Nagaoka/Gain.lean#L115),
[`total_gain`](../Nagaoka/Gain.lean#L121)).

## 5. Two-row spin-restoring paths and arrival-indexed scale summation

To prove the sharp lower bound [`sharp_pauli`](../Solution.lean#L101), fix the
second hole $y$ and a lattice direction $b$, writing $F(x, D) = g(x, y, D)$,
$e(a, b'; D) = |F(b', \tau_{ab'} D) - F(a, D)|^2$, $E_b = \sum_{x, D} e(x, x + e_b; D)$,
and $E = E_b + E_\perp$. Along a main row $u_i$ with adjacent auxiliary row
$v_i$ and down-spin index set $A = \lbrace i : u_i \in D \rbrace$, we bound the cost of
comparing $F(u_i, D)$ and $F(u_{i + n}, D)$ without changing $D$.

### Plaquette exchange bound

Around a single unit square $(h, a, b', c) = (v_i, u_i, u_{i+1}, v_{i+1})$, a
closed hole circuit induces the three-cycle $\tau_{ab'}\tau_{ac}$ fixing $h$.
Whenever the spins at $a$ and $b'$ differ, the binary spin at $c$ matches one
of them, so the transposition $\tau_{ab'}$ is realized by a four-step plaquette
loop from either $D$ or $\tau_{ab'} D$. Composing with the auxiliary-row step
$h \to c$ yields [`paired_sum`](../Nagaoka/Plaquette.lean#L119), which bounds
the paired-step cost $p_i(D) = |F(c, \tau_{hc}\tau_{ab'} D) - F(h, D)|^2$
summed over $D$ by $18$ times the four-bond kinetic energy. Defining
$G(i, D) = e(a, b'; D) + e(a, h; D) + e(h, c; D) + p_i(D)$ and
$\mathcal B = \sum_{i, D} G(i, D)$, summing over all rows gives
$\sum_{\mathrm{rows}} \mathcal B \le 40 E$
([`sum_band`](../Nagaoka/Field.lean#L70)).

### Spin-restoring paths for arbitrary offsets

For $0 \le n < L$ with both endpoints $i, i + n \notin A$ (spin-up, including
the dummy up spin at the hole), let $P_k$ and $Q_k$ denote the $k$-step
adjacent-swap permutations along $u$ and $v$ starting at $i$, and set
$U_k = Q_k Q_n^{-1} T_{\ast}$ where $T_{\ast}$ is the vertical swap at column $i + n$.
Telescoping along
$F(u_i, D) = A_0 \to A_n \to C_n \to C_0 = B_0 \to B_n \to F(u_{i + n}, D)$
(where $A_k$ sits at $u_{i+k}$ with spins $P_k D$, $B_k$ at $v_{i+k}$ with
spins $U_k D$, and $C_k$ at $v_{i+k}$ with spins $U_k P_k D$) restores the
exact down-spin configuration $D$ at $u_{i + n}$. At every fixed stage, the
reindexing map on $(i, D)$ is bijective; hence for any nonnegative weights
$W, W'$ satisfying the stage-domination condition `Covers`,
[`long_jump`](../Nagaoka/Path.lean#L100) proves

```math
\sum_{i, D} W(i, D) |F(u_{i + n}, D) - F(u_i, D)|^2
  \le 100 (n + 1)^2 \sum_{i, D} W'(i, D) G(i, D).
```

The local plaquette decomposition `paired_sum` is invoked only afterward, once
all weights have been stripped.

### Adaptive radius and logarithm-free scale summation

On $\mathbb Z / L\mathbb Z$, let $d(i, j)$ be the cyclic distance and
$N(i, t)$ the number of down spins within distance $t$ of $i$. Define

```math
H_A(i) = \max_{0 \le t \le L} (1024 N(i, t) - t)_+,
\qquad
R_i = 1 + \lfloor H_A(i) / 64 \rfloor,
\qquad
B(A) = \lbrace i : H_A(i) > 0 \rbrace.
```

Then $H_A$ is $1$-Lipschitz, $1 \le R_i \le 1 + 16|A|$, $8 N(i, R_i) \le R_i$,
$R_i / 3 \le R_j \le 3 R_i$ whenever $d(i, j) \le 2 R_i$
([`rad_close`](../Nagaoka/Radius.lean#L87)), while $R_i > 1$ and
$d(i, j) \le 2 R_i$ imply $j \in B(A)$
([`bad_near`](../Nagaoka/Radius.lean#L104)), and a greedy Vitali covering bound
gives $|B(A)| \le 4096 |A|$ ([`bad_card`](../Nagaoka/Radius.lean#L147)). Along
a restoring path of length $n \le 16 R_i$, the slide $P_\ell$ shifts each down
spin by at most one step and the auxiliary permutation edits at most one
main-row site, so the reindexed arrival radius $R'$ satisfies
$R_i / 32 \le R' \le 32 R_i$ ([`rad_travel`](../Nagaoka/Travel.lean#L72)).
Choosing $W(i, D) = R_i^{-3} \mathbf 1_{i, i + n \notin A} \mathbf 1_{n \le 16 R_i}$
([`jumpWeight`](../Nagaoka/Travel.lean#L97)) and
$W'(i', D') = 10^5 (R')^{-3} \mathbf 1_{n \le 512 R'}$
([`stageWeight`](../Nagaoka/Travel.lean#L101),
[`jump_cover`](../Nagaoka/Travel.lean#L105)), and summing over $0 \le n < L$
**at the fixed arrival configuration** $(i', D')$ produces a uniform constant
$\sum_{n \le 512 R'} 100(n + 1)^2 \cdot 10^5 / (R')^3 \le 10^{16}$ with no
$\log L$ factor ([`jump_sum`](../Nagaoka/Scale.lean#L77)):
$\sum_D J(A, f) \le 10^{16} \mathcal B$.

## 6. Variable-radius tent interpolation and periodic gradient primitive

On any row where all radii satisfy $R_x \le L$ (`Fits`), define the up-spin
tent average

```math
a_x(j) = \mathbf 1_{j \notin A} (R_x - d(x, j))_+,
\qquad
Z_x = \sum_j a_x(j) \ge \frac{R_x^2}{8},
\qquad
v(x) = Z_x^{-1} \sum_j a_x(j) f(j)
```

([`total_lower`](../Nagaoka/Tent.lean#L85)). Wherever $R_x = 1$, $v(x) = f(x)$
exactly ([`interp_exact`](../Nagaoka/Tent.lean#L82)); on every good site
$x \notin B(A)$, both endpoints $x$ and $x + 1$ have radius $1$ and spin up, so
$v(x + 1) - v(x) = F(u_{x+1}, \tau_{u_x u_{x+1}} D) - F(u_x, D)$ matches the
true hopping difference verbatim ([`good_edge`](../Nagaoka/Sharp.lean#L83)).
Using the bounded-overlap counting lemma
[`hood_overlap`](../Nagaoka/Overlap.lean#L14) gives the $L^2$ approximation
bound $\sum_x |v(x) - f(x)|^2 \le 40000 \sum_{j \in B(A)} |f(j)|^2$
([`interp_error`](../Nagaoka/Overlap.lean#L55)) and, via
[`gradient_pairs`](../Nagaoka/Gradient.lean#L63) and
[`interp_gradient`](../Nagaoka/Pairs.lean#L73), controls the interpolated
gradient by $\sum_{D : \mathrm{Fits}(A)} \lVert \nabla v \rVert^2 \le 10^{27} \mathcal B$
([`Strip.interp_sum`](../Nagaoka/Pairs.lean#L91)).

To keep the coefficient $1$ on the good edges without losing a large factor on
the exceptional edges $B(A)$, set $h = \mathbf 1_{B(A)} \nabla v$ and,
identifying $x \in \mathbb Z / L\mathbb Z$ with its canonical representative in
$\lbrace 0, \ldots, L - 1 \rbrace$, subtract its periodic zero-mean primitive
$q(x) = \sum_{0 \le i < x} (h(i) - \overline h)$. Then
$\nabla(v - q) = d_0 - \overline{d_0}$ where $d_0 = \nabla v - h$ is supported
entirely outside $B(A)$, and Cauchy–Schwarz gives
$\lVert q \rVert^2 \le 4 L |B(A)| \lVert h \rVert^2$
([`primitive_bound`](../Nagaoka/Primitive.lean#L75)). Applying the cyclic
Poincaré inequality to $v - q$ gives

```math
w_L \mathrm{dev}(v - q)
  \le \lVert \nabla(v - q) \rVert^2
  \le \lVert d_0 \rVert^2
  \le \sum_i e(u_i, u_{i + 1}; D),
```

with exact coefficient $1$. Applying Young's inequality with parameter $a > 0$
to decompose $f = (v - q) + (f - v) + q$ produces
[`sharp_row`](../Nagaoka/Sharp.lean#L102):

```math
w_L \mathrm{dev}(f)
  \le (1 + a) \sum_i e(u_i, u_{i + 1}; D)
    + (1 + a^{-1}) w_L \left(
        80000 \sum_{i \in B(A)} |f(i)|^2 + 32768 L |A| \lVert \nabla v \rVert^2
      \right).
```

## 7. Two-stage displacement averaging and uniform spin reduction

For any integer scale $1 \le r \le L$, set $B_r(A) = B(A)$ on sparse rows
$|A| \le r$ and $B_r(A) = \mathbb Z / L\mathbb Z$ on dense rows $|A| > r$, and
let $\mathcal M_r = \sum_{j, D} \sum_{i \in B_r(A_j)} |F(u_i^j, D)|^2$ be the
total exceptional probability mass. Rather than estimating $\mathcal M_r$ from
configuration counting alone, [`portion_bound`](../Nagaoka/Column.lean#L88)
proves a general transport-averaging lemma: moving a hole $n$ steps along a
line via actual spin transport $W_n$ is a bijection with
$\sum_z |F(W_n z) - F(z)|^2 \le n^2 E_{\mathrm{line}}$; for any departure
weight $0 \le p \le B_{\ast}$ dominated by arrival weights $v_n$ with
$\sum_{0 \le n < r} v_n \le q$, one has
$r P(p) \le 2(B_{\ast} r^3 E_{\mathrm{line}} + P(q))$.

1. **Horizontal stage.** Starting at $i \in B_r(A)$, $n$ rightward hole steps
   slide each down spin by at most one site, so $A \subseteq A' \cup (A' + 1)$
   ([`widened_slide`](../Nagaoka/Average.lean#L33)) and monotonicity of $B_r$
   ([`marked_mono`](../Nagaoka/Average.lean#L18)) bounds the number of
   contributing offsets by $q = 8192 \min(r, |A'|)$
   ([`marked_offsets`](../Nagaoka/Average.lean#L48)).
2. **Vertical stage.** Applying the same averaging vertically along columns
   with departure weight $\min(r, |A_j|)$ and $B_{\ast} = r$, vertical steps leave
   every existing down spin on the departure row intact
   ([`walk_row`](../Nagaoka/Column.lean#L48)), and distinct lagged rows sum to
   at most the total down-spin count $m$
   ([`back_sum`](../Nagaoka/Average.lean#L64),
   [`spin_count`](../Nagaoka/Field.lean#L93)).

Chaining both stages proves [`exceptional_mass`](../Nagaoka/Heavy.lean#L83):

```math
\mathcal M_r \le 32768 \left(r^2 E + \frac{m}{r^2} M_F\right).
```

When $1 + 16 r \le L$, sparse rows satisfy `Fits`, while dense rows are
absorbed directly into $\mathcal M_r$ via $\mathrm{dev}(f) \le \lVert f \rVert^2$.
Summing over all rows, configurations, directions, and both holes yields
[`field_sharp`](../Nagaoka/FieldSharp.lean#L13) and, setting
$r = \lfloor L / T \rfloor$ for $32 \le T \le L$ and
$\eta = 10^{40}/T + 4 \cdot 10^{10} T^2 m / L^2$, proves
[`quantitative_pauli`](../Nagaoka/Pauli.lean#L62):

```math
w_L \lVert g \rVert^2
  \le (1 + a) \mathrm{kinetic}(g)
    + (1 + a^{-1}) \eta \bigl(4 w_L \lVert g \rVert^2 + 2 \mathrm{kinetic}(g)\bigr).
```

For any $\varepsilon > 0$, choosing $a = \varepsilon / 2$, an integer $T \ge 32$
with $12(1 + a^{-1}) 10^{40} \le a T$, and
$\delta = a / [48 \cdot 10^{10}(1 + a^{-1}) T^2]$ yields
$(1 - \varepsilon) w_L \lVert g \rVert^2 \le \mathrm{kinetic}(g)$ whenever
$L \ge T$ and $m \le \delta L^2$ ([`dilute_bound`](../Nagaoka/Dilute.lean#L42),
[`pauli_limit`](../Nagaoka/Dilute.lean#L57)). Specializing to $a = 1/512$ and
$T = 10^{50}$ gives $\delta \ge 10^{-120}$ and
$\mathrm{kinetic}(g) \ge (1 - 1/256) w_L \lVert g \rVert^2$
([`explicit_pauli`](../Nagaoka/Drop.lean#L14)). Combining this lower bound with
$E_0 + 8 \le (1 - 1/128) w_L$ rules out every nonzero ground eigenstate with
$m \le 10^{-120} L^2$ ([`ground_weight`](../Nagaoka/Drop.lean#L24)), and
applying the highest-weight reduction for $S \ge 0$ (while negative real
arguments satisfy $S_{\max} - S > L^2 / 4$ directly) establishes
$S_{\max} - S \ge 10^{-120} L^2$
for every ground spin sector and every ground eigenstate of definite spin in
either representation ([`ground_spin`](../Nagaoka/Drop.lean#L34),
[`sector_drop`](../Nagaoka/Drop.lean#L46),
[`electron_drop`](../Nagaoka/ElectronGround.lean#L74),
[`electron_ranges`](../Nagaoka/ElectronGround.lean#L39)).

## 8. Background literature and scope comparison

No theorem or bound from any external paper is assumed in the Lean proofs. The
following works provide the physical context for the two-hole problem:

* **Y. Nagaoka (1966)**, *Ferromagnetism in a Narrow, Almost Half-Filled s
  Band*, Phys. Rev. **147**, 392–405
  ([DOI](https://doi.org/10.1103/PhysRev.147.392)): establishes saturated
  ferromagnetism for a single hole in the infinite-U Hubbard model.
* **B. Douçot and X. G. Wen (1989)**, *Instability of the Nagaoka state with
  more than one hole*, Phys. Rev. B **40**, 2719–2722
  ([DOI](https://doi.org/10.1103/PhysRevB.40.2719), consulted via the publisher
  abstract): reports that the fully polarized Nagaoka state is unstable when
  two or more holes are present.
* **Y. Fang, A. E. Ruckenstein, E. Dagotto, and S. Schmitt-Rink (1989)**,
  *Holes in the infinite-U Hubbard model: Instability of the Nagaoka state*,
  Phys. Rev. B **40**, 7406–7409
  ([DOI](https://doi.org/10.1103/PhysRevB.40.7406), consulted via the publisher
  abstract): studies two holes with a single spin flip, asymptotic energy
  degeneracy with saturation, and small-lattice spectra.
* **G.-S. Tian (1991)**, *The Nagaoka state in the one-band Hubbard model with
  two and more holes*, J. Phys. A: Math. Gen. **24**, 513–521
  ([DOI](https://doi.org/10.1088/0305-4470/24/2/023), equations (32)–(33)):
  proves that the total energy difference between the ground state and the
  saturated state vanishes in the thermodynamic limit. The present
  formalization determines the exact saturated energy $E_F = -8 + 4\sin^2(\pi/L)$,
  proves the two-sided $O(L^{-2})$ energy window, and establishes a uniform
  macroscopic spin reduction $S_{\max} - S \ge c L^2$ across all ground
  multiplets.
* **D. Goel (2026)**, *Two Holes Bind and Magnetic Phases Coexist in the
  Repulsive Hubbard Model*
  ([HexagonMath 2612.05912v1](https://hexagonmath.org/2612.05912v1), Theorems
  1.1–1.3; independent Palomar entry `PALOMAR-2026-12-22-000105`): studies the
  repulsive Hubbard and projected $t\text{--}J$ models at large finite $U$, comparing
  different particle numbers to establish two-hole binding ($2 G_1 - G_2 - G_0$)
  and magnetic phase coexistence in the scaling regime $R = (U/4)^{1/(d+2)}$
  with $L/R \to \infty$ (and pinned-droplet magnetism for one hole). By
  contrast, the present formalization enforces $U = \infty$ directly in every
  finite torus and compares total-spin sectors at fixed particle number
  $N_e = L^2 - 2$.
