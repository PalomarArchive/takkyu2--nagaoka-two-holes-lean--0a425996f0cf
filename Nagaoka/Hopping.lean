module

public import Nagaoka.Model

/-! Hopping and Dirichlet forms on the square torus. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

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

end Nagaoka
