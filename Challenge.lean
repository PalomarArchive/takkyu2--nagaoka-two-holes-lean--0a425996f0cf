module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Ordered two-hole representation. Both orders occur in the squared norm. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

abbrev Site (L : ℕ) := ZMod L × ZMod L
abbrev Wave (X : Type) := X → X → Finset X → ℂ

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The two empty sites carry dummy up spins. D lists just the down electrons. -/
def Legal (x y : X) (D : Finset X) : Prop := x ≠ y ∧ x ∉ D ∧ y ∉ D

instance (x y : X) (D : Finset X) : Decidable (Legal x y D) := by
  unfold Legal
  infer_instance

def Physical (g : Wave X) : Prop :=
  (∀ x y D, g y x D = -g x y D) ∧ (∀ x y D, ¬ Legal x y D → g x y D = 0)

def Weight (m : ℕ) (g : Wave X) : Prop := ∀ x y D, D.card ≠ m → g x y D = 0

def mass (g : Wave X) : ℝ := ∑ D, ∑ y, ∑ x, normSq (g x y D)

def avg (f : X → ℂ) : ℂ := (∑ x, f x) / Fintype.card X

def p₁ (g : Wave X) : Wave X := fun _ y D => avg (fun z => g z y D)
def p₂ (g : Wave X) : Wave X := fun x _ D => avg (fun z => g x z D)

end

section
variable {X : Type} [DecidableEq X]

/-- Spin transport including the fictitious spin at the hole. -/
def exchange (x z : X) : Equiv.Perm (Finset X) := (Equiv.swap x z).finsetCongr

def turn (g : Wave X) : Wave X := fun x y D => g y x D

def restrict (g : Wave X) : Wave X :=
  fun x y D => if Legal x y D then g x y D else 0

def shift [Add X] (a : X) (g : Wave X) : Wave X :=
  fun x y D => g (x + a) y (exchange x (x + a) D)

def pair [Fintype X] (f g : Wave X) : ℝ :=
  ∑ D, ∑ y, ∑ x, (f x y D * conj (g x y D)).re

variable {L : ℕ}

def east : Site L := (1, 0)
def north : Site L := (0, 1)

/-- One hole moves along the four directed bonds. -/
def around (g : Wave (Site L)) : Wave (Site L) :=
  (shift east g + shift (-east) g) + (shift north g + shift (-north) g)

/-- Projected hopping in the ordered-hole gauge. -/
def H (g : Wave (Site L)) : Wave (Site L) :=
  restrict (-(around g + turn (around (turn g))))

variable [NeZero L]

def energy (g : Wave (Site L)) : ℝ := pair (H g) g

def cost (a : Site L) (g : Wave (Site L)) : ℝ := mass (shift a g - g)

def oneCost (g : Wave (Site L)) : ℝ := cost east g + cost north g

def kinetic (g : Wave (Site L)) : ℝ := oneCost g + oneCost (turn g)
end

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Coefficients in the electron basis, written twice, once in each order
of the two vacancies. All other sites are singly occupied. -/
def Electron (F : Wave X) : Prop :=
  (∀ x y D, F y x D = F x y D) ∧ (∀ x y D, ¬ Legal x y D → F x y D = 0)

abbrev OrderingOf (X : Type) [Fintype X] := X ≃ Fin (Fintype.card X)

/-- Number of occupied sites preceding t in the ordered creation string. -/
def before (ρ : OrderingOf X) (t a b : X) : ℕ :=
  (((univ.filter fun i => ρ i < ρ t).erase a).erase b).card

/-- The two CAR signs of annihilation at z and creation at x, where y is the
other vacancy. The bare hopping matrix element is +1. -/
def carSign (ρ : OrderingOf X) (x y z : X) : ℂ :=
  (-1) ^ (before ρ z x y + before ρ x z y)

def phase (ρ : OrderingOf X) (x y : X) : ℂ :=
  (-1) ^ ((ρ x).val + (ρ y).val + if ρ y < ρ x then 1 else 0)

def ordered (ρ : OrderingOf X) (F : Wave X) : Wave X :=
  fun x y D => phase ρ x y * F x y D / (Real.sqrt 2 : ℂ)

def unordered (ρ : OrderingOf X) (g : Wave X) : Wave X :=
  fun x y D => phase ρ x y * g x y D * (Real.sqrt 2 : ℂ)

variable {L : ℕ} [NeZero L]

def electronStep (ρ : OrderingOf (Site L)) (a : Site L)
    (F : Wave (Site L)) : Wave (Site L) :=
  fun x y D => carSign ρ x y (x+a) * F (x+a) y (exchange x (x+a) D)

def electronAround (ρ : OrderingOf (Site L)) (F : Wave (Site L)) : Wave (Site L) :=
  (electronStep ρ east F + electronStep ρ (-east) F) +
  (electronStep ρ north F + electronStep ρ (-north) F)

/-- Site-ordered projected electron hopping with no magnetic phases. -/
def electronH (ρ : OrderingOf (Site L)) (F : Wave (Site L)) : Wave (Site L) :=
  restrict (electronAround ρ F + turn (electronAround ρ F))
end

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Raising removes one down spin. A down spin added at a vacancy in
the input contributes zero by the support condition. -/
def raise (g : Wave X) : Wave X :=
  fun x y D => ∑ i, if i ∈ D then 0 else g x y (insert i D)

/-- Lowering adds one down spin, always on an occupied site. -/
def lower (g : Wave X) : Wave X :=
  restrict fun x y D => ∑ i, if i ∈ D then g x y (D.erase i) else 0

def zValue (X : Type) [Fintype X] (m : ℕ) : ℝ :=
  ((Fintype.card X : ℝ) - 2) / 2 - m

/-- S² = S⁻ S⁺ + Sz (Sz + 1). -/
def casimir (g : Wave X) : Wave X := fun x y D =>
  lower (raise g) x y D + (zValue X D.card * (zValue X D.card + 1)) • g x y D

def Spin (S : ℝ) (g : Wave X) : Prop := casimir g = (S * (S + 1)) • g

def sMax (L : ℕ) : ℝ := ((L : ℝ)^2 - 2) / 2
def units (X : Type) [Fintype X] : Set (Wave X) := {g | Physical g ∧ mass g = 1}
def sector (X : Type) [Fintype X] [DecidableEq X] (S : ℝ) : Set (Wave X) :=
  {g | g ∈ units X ∧ Spin S g}

def E₀ (L : ℕ) [NeZero L] : ℝ := sInf (energy '' units (Site L))
def ES (L : ℕ) [NeZero L] (S : ℝ) : ℝ := sInf (energy '' sector (Site L) S)
def EF (L : ℕ) [NeZero L] : ℝ := ES L (sMax L)
end

def block {X : Type} (m : ℕ) (g : Wave X) : Wave X := fun x y D => if D.card = m then g x y D else 0

/-- A normalized physical state puts at most one hole in the zero mode. -/
theorem zero_mode (L : ℕ) [NeZero L] (g : Wave (Site L))
    (hg : Physical g) (hu : mass g = 1) : mass (p₁ g) + mass (p₂ g) ≤ 1 := by
  sorry

/-- The electron representation, counting and signs for any order of the sites. -/
theorem microscopic_model (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    Fintype.card (Site L) = L^2 ∧
    ({east, -east, north, -north} : Finset (Site L)).card = 4 ∧
    (0 : Site L) ∉ ({east, -east, north, -north} : Finset (Site L)) ∧
    ∀ ρ : OrderingOf (Site L),
      (∀ F, Electron F → Physical (ordered ρ F) ∧ unordered ρ (ordered ρ F) = F ∧
        mass (ordered ρ F) = mass F / 2 ∧ Electron (electronH ρ F) ∧
        ordered ρ (electronH ρ F) = H (ordered ρ F) ∧
        ∀ S, Spin S (ordered ρ F) ↔ Spin S F) ∧
      (∀ g, Physical g → Electron (unordered ρ g) ∧ ordered ρ (unordered ρ g) = g) := by
  sorry

/-- Attainment, symmetry, the shifted quadratic form and actual ground sectors. -/
theorem finite_spectrum (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    (∀ g : Wave (Site L), Physical g →
      Physical (H g) ∧ (∀ f, Physical f → pair (H g) f = pair g (H f)) ∧
      kinetic g = energy g + 8 * mass g ∧ 0 ≤ kinetic g ∧ kinetic g ≤ 16 * mass g) ∧
    (∃ g ∈ units (Site L), H g = E₀ L • g) ∧
    (∃ S : ℝ, 0 ≤ S ∧ (sector (Site L) S).Nonempty ∧ ES L S = E₀ L) ∧
    (sector (Site L) (sMax L)).Nonempty ∧
    (∀ S, (sector (Site L) S).Nonempty →
      ∃ g ∈ sector (Site L) S, H g = ES L S • g) := by
  sorry

/-- The representative is obtained by projecting the given eigenstate and raising it. -/
theorem highest_weight (L : ℕ) [NeZero L] (g : Wave (Site L)) (E : ℝ)
    (hp : Physical g) (hn : g ≠ 0) (he : H g = E • g) :
    ∃ i j m : ℕ, j + m = i ∧
      let f := raise^[j] (block i g)
      Physical f ∧ f ≠ 0 ∧ H f = E • f ∧ Weight m f ∧ raise f = 0 ∧
        0 ≤ sMax L - m ∧ Spin (sMax L - m) f ∧
        ∀ S : ℝ, 0 ≤ S → Spin S g → S = sMax L - m := by
  sorry

/-- The bare spiral has the saturated energy. An orthogonal correction lowers it. -/
theorem spiral_correction (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    let χ := fun x : Site L => ZMod.stdAddChar x.1
    let ψ : Wave (Site L) := fun x y D =>
      if Legal x y D then (χ x - χ y) * ∏ t ∈ D, χ t else 0
    let R := H ψ - EF L • ψ
    let Φ := ψ - (1/16:ℝ) • R
    let wL := 4 * Real.sin (Real.pi / L)^2
    Physical ψ ∧ mass ψ = (2:ℝ)^(L^2-2) * (2 * (L:ℝ)^4) ∧
    energy ψ = EF L * mass ψ ∧
    (∀ x y, ∑ D, R x y D * conj (∏ t ∈ D, χ t) = 0) ∧
    (∀ x y, ∑ D, R x y D * conj (ψ x y D) = 0) ∧
    wL * mass ψ ≤ 8 * mass R ∧
    Physical Φ ∧ 0 < mass Φ ∧ mass Φ = mass ψ + mass R / 256 ∧
    kinetic Φ ≤ (1-1/128) * wL * mass Φ := by
  sorry

/-- Total energies in hopping units. The difference goes to zero as L⁻². -/
theorem energy_window (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    EF L + 8 = 4 * Real.sin (Real.pi / L)^2 ∧
    0 ≤ E₀ L + 8 ∧ E₀ L + 8 ≤ (1 - 1/128) * (EF L + 8) ∧
    1/8 ≤ (EF L - E₀ L) * (L:ℝ)^2 ∧ (EF L - E₀ L) * (L:ℝ)^2 ≤ 64 := by
  sorry

/-- Both full and fixed-spin Rayleigh sets are the ones for projected electron hopping. -/
theorem electron_spectrum (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ρ : OrderingOf (Site L)) :
    (∃ F, Electron F ∧ mass F = 2 ∧ electronH ρ F = E₀ L • F) ∧
    (fun F => pair (electronH ρ F) F / 2) '' {F | Electron F ∧ mass F = 2} =
      energy '' units (Site L) ∧
    ∀ S : ℝ, (fun F => pair (electronH ρ F) F / 2) ''
      {F | (Electron F ∧ mass F = 2) ∧ Spin S F} = energy '' sector (Site L) S := by
  sorry

/-- Uniform sharp lower bound at vanishing density of down spins. -/
theorem sharp_pauli (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L →
      ∀ m : ℕ, (m:ℝ) ≤ δ * (L:ℝ)^2 → ∀ g : Wave (Site L),
        Physical g → Weight m g →
          (1-ε) * (4 * Real.sin (Real.pi / L)^2) * mass g ≤ kinetic g := by
  sorry

/-- Explicit bounds for every ground sector and each ground vector of definite spin. -/
theorem all_ground_spins (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hl : 10^50 ≤ L) :
    (∀ S : ℝ, ES L S = E₀ L → 1/10^120 * (L:ℝ)^2 ≤ sMax L - S) ∧
    (∀ g : Wave (Site L), Physical g → g ≠ 0 → H g = E₀ L • g →
      (∀ m : ℕ, Weight m g → 1/10^120 * (L:ℝ)^2 < (m:ℝ)) ∧
      ∀ S : ℝ, Spin S g → 1/10^120 * (L:ℝ)^2 ≤ sMax L - S) ∧
    ∀ (ρ : OrderingOf (Site L)) (F : Wave (Site L)),
      Electron F → F ≠ 0 → electronH ρ F = E₀ L • F →
      ∀ S : ℝ, Spin S F → 1/10^120 * (L:ℝ)^2 ≤ sMax L - S := by
  sorry

/-- Two holes on the even square torus. The gain concerns total energy.
The constants are chosen before the box and before any choice of ground multiplet. -/
theorem macroscopic_spin_drop :
    ∃ c c₁ c₂ : ℝ, 0 < c ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L → Even L →
      c₁ / (L:ℝ)^2 ≤ EF L - E₀ L ∧ EF L - E₀ L ≤ c₂ / (L:ℝ)^2 ∧
      (∃ S : ℝ, 0 ≤ S ∧ (sector (Site L) S).Nonempty ∧ ES L S = E₀ L) ∧
      ∀ S : ℝ, ES L S = E₀ L → c * (L:ℝ)^2 ≤ sMax L - S := by
  sorry

end Nagaoka
