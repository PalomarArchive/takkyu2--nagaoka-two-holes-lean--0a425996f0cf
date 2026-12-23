module

public import Nagaoka.Hopping

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [DecidableEq X]

@[simp] theorem mem_exchange {x z t : X} {D : Finset X} :
    t ∈ exchange x z D ↔ Equiv.swap x z t ∈ D := by
  rw [exchange, Equiv.finsetCongr_apply, mem_map_equiv]
  rfl

theorem exchange_comm (x z : X) : exchange x z = exchange z x := by
  rw [exchange, Equiv.swap_comm]
  rfl

@[simp] theorem exchange_exchange (x z : X) (D : Finset X) :
    exchange x z (exchange x z D) = D := by
  ext t
  simp

@[simp] theorem exchange_card (x z : X) (D : Finset X) :
    (exchange x z D).card = D.card := card_map _

theorem exchange_of_same {x z : X} {D : Finset X} (h : x ∈ D ↔ z ∈ D) :
    exchange x z D = D := by
  ext t
  rw [mem_exchange]
  by_cases ht : t = x
  · rw [ht, Equiv.swap_apply_left, h]
  by_cases ht' : t = z
  · rw [ht', Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne ht ht']

theorem exchange_up {x z : X} {D : Finset X} (hx : x ∉ D) (hz : z ∉ D) :
    exchange x z D = D := exchange_of_same (iff_of_false hx hz)

omit [DecidableEq X] in
theorem Legal.symm {x y : X} {D : Finset X} (h : Legal x y D) :
    Legal y x D := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem Legal.move {x y : X} {D : Finset X} (h : Legal x y D) {z : X} (hz : z ≠ y) :
    Legal z y (exchange x z D) :=
  ⟨hz, fun he => h.2.1 (by simpa using he), fun he => h.2.2 (by
    rwa [mem_exchange, Equiv.swap_apply_of_ne_of_ne h.1.symm hz.symm] at he)⟩

omit [DecidableEq X] in
theorem Physical.collision {g : Wave X} (hg : Physical g) (x : X) (D : Finset X) :
    g x x D = 0 := hg.2 x x D (fun h => h.1 rfl)

omit [DecidableEq X] in
theorem Physical.onDown {g : Wave X} (hg : Physical g) (x y : X) (D : Finset X)
    (hx : x ∈ D) : g x y D = 0 := hg.2 x y D (fun h => h.2.1 hx)

omit [DecidableEq X] in
theorem Physical.turn {g : Wave X} (hg : Physical g) : Physical (turn g) :=
  ⟨fun x y D => hg.1 y x D, fun x y D h => hg.2 y x D (fun ht => h ht.symm)⟩

omit [DecidableEq X] in
theorem Weight.turn {g : Wave X} {m : ℕ} (hg : Weight m g) : Weight m (turn g) :=
  fun x y => hg y x

omit [DecidableEq X] in
theorem Physical.legal_of_ne {g : Wave X} (hg : Physical g) {x y : X} {D : Finset X}
    (h : g x y D ≠ 0) : Legal x y D := Classical.byContradiction fun hn => h (hg.2 x y D hn)

variable [Fintype X] [AddCommGroup X]

theorem sum_shift {A : Type} [AddCommMonoid A] (a : X) (f : X → Finset X → A) :
    ∑ x, ∑ D, f (x+a) (exchange x (x+a) D) = ∑ x, ∑ D, f x D := by
  calc
    _ = ∑ x, ∑ D, f (x+a) D := sum_congr rfl fun x _ =>
      Equiv.sum_comp (exchange x (x+a)) (f (x+a))
    _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun x => ∑ D, f x D)

theorem sum_shift₃ {A : Type} [AddCommMonoid A] (a : X) (f : X → X → Finset X → A) :
    ∑ D, ∑ y, ∑ x, f (x+a) y (exchange x (x+a) D) = ∑ D, ∑ y, ∑ x, f x y D := by
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_shift a (fun x D => f x y D)

omit [Fintype X] in
@[simp] theorem shift_back (a : X) (f : Wave X) : shift a (shift (-a) f) = f := by
  funext x y D
  simp only [shift, add_neg_cancel_right, exchange_comm (x+a) x, exchange_exchange]

@[simp] theorem mass_shift (a : X) (f : Wave X) : mass (shift a f) = mass f :=
  sum_shift₃ a (fun x y D => normSq (f x y D))

theorem pair_shift (a : X) (f g : Wave X) :
    pair (shift a f) (shift a g) = pair f g :=
  sum_shift₃ a (fun x y D => (f x y D * conj (g x y D)).re)

theorem adj_shift (a : X) (f g : Wave X) : pair (shift a f) g = pair f (shift (-a) g) := by
  have h := pair_shift a f (shift (-a) g)
  rwa [shift_back] at h

end Nagaoka
