module

public import Nagaoka.Electrons

/-! Total angular momentum and Rayleigh minima. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X] [DecidableEq X]

def ordered (ρ : OrderingOf X) (F : Wave X) : Wave X :=
  fun x y D => phase ρ x y * F x y D / (Real.sqrt 2 : ℂ)

def unordered (ρ : OrderingOf X) (g : Wave X) : Wave X :=
  fun x y D => phase ρ x y * g x y D * (Real.sqrt 2 : ℂ)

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

end Nagaoka
