module

public import Nagaoka.Hopping

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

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

end Nagaoka
