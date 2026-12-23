module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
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

end Nagaoka
