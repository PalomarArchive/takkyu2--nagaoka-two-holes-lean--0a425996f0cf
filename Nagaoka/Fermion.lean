module

public import Nagaoka.SpinModel
public import Nagaoka.Dirichlet
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X] (ρ : OrderingOf X)

private theorem parity_flip {a b : ℕ} (h : (a+b)%2 = 1) :
    (-1 : ℂ)^a = -(-1)^b := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> first | omega | simp

private theorem val_ne {x y : X} (h : x ≠ y) : (ρ x).val ≠ (ρ y).val :=
  fun e => h (ρ.injective (Fin.ext e))

theorem phase_flip {x y : X} (h : x ≠ y) : phase ρ y x = -phase ρ x y := by
  apply parity_flip
  have hxy := val_ne ρ h
  simp only [Fin.lt_def]
  split_ifs <;> omega

theorem phase_self (x y : X) : phase ρ x y * phase ρ x y = 1 := by
  unfold phase
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  simp

theorem phase_norm (x y : X) : normSq (phase ρ x y) = 1 := by
  simp [phase, map_pow]

theorem sqrt_two_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero]
  exact (Real.sqrt_pos_of_pos (by norm_num)).ne'

theorem ordered_inv (g : Wave X) : ordered ρ (unordered ρ g) = g := by
  funext x y D
  simp only [ordered, unordered, ← mul_assoc, phase_self, one_mul, mul_div_cancel_right₀ _ sqrt_two_ne]

theorem unordered_inv (F : Wave X) : unordered ρ (ordered ρ F) = F := by
  funext x y D
  rw [unordered, ordered, ← mul_div_assoc, ← mul_assoc, phase_self, one_mul,
    div_mul_cancel₀ _ sqrt_two_ne]

theorem ordered_mass (F : Wave X) : mass (ordered ρ F) = mass F / 2 := by
  simp only [mass, ordered, normSq_div, normSq_mul, phase_norm, one_mul, normSq_ofReal,
    Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [div_eq_mul_inv, sum_mul]

theorem ordered_physical {F : Wave X} (h : Electron F) : Physical (ordered ρ F) := by
  constructor
  · intro x y D
    by_cases hx : x = y
    · subst y
      have he := h.2 x x D (fun e => e.1 rfl)
      simp [ordered, he]
    · rw [ordered, ordered, h.1 x y, phase_flip ρ hx, neg_mul, neg_div]
  · intro x y D h'
    simp [ordered, h.2 x y D h']

theorem unordered_electron {g : Wave X} (h : Physical g) : Electron (unordered ρ g) := by
  constructor
  · intro x y D
    by_cases hx : x = y
    · subst y; rfl
    · rw [unordered, unordered, h.1 x y, phase_flip ρ hx, neg_mul_neg]
  · intro x y D h'
    simp [unordered, h.2 x y D h']

variable [DecidableEq X]

theorem before_count (t a b : X) (hab : a ≠ b) :
    before ρ t a b =
      (ρ t).val - (if ρ a < ρ t then 1 else 0) - (if ρ b < ρ t then 1 else 0) := by
  let s := univ.filter fun i => ρ i < ρ t
  have hs : s.card = (ρ t).val := by
    have hm : s.map ρ.toEmbedding = Iio (ρ t) := by
      ext i
      simp [s]
    rw [← card_map ρ.toEmbedding, hm, Fin.card_Iio]
  have ha : (s.erase a).card = (ρ t).val - (if ρ a < ρ t then 1 else 0) := by
    split_ifs with h
    · rw [card_erase_of_mem (show a ∈ s by simp [s,h]), hs]
    · rw [erase_eq_of_notMem (show a ∉ s by simp [s,h]), hs, Nat.sub_zero]
  change ((s.erase a).erase b).card = _
  rw [← ha]
  split_ifs with h
  · rw [card_erase_of_mem (show b ∈ s.erase a by simp [s,h, hab.symm])]
  · rw [erase_eq_of_notMem (show b ∉ s.erase a by simp [s,h]), Nat.sub_zero]

theorem fermion_phase {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) :
    phase ρ x y * carSign ρ x y z = -phase ρ z y := by
  unfold phase carSign
  rw [← pow_add, before_count _ _ _ _ hxy, before_count _ _ _ _ hzy]
  apply parity_flip
  have h1 := val_ne ρ hxy
  have h2 := val_ne ρ hxz
  have h3 := val_ne ρ hzy
  simp only [Fin.lt_def]
  split_ifs <;> omega

variable {L : ℕ} [NeZero L] {F : Wave (Site L)}

omit [NeZero L] in
theorem east_ne (hL : 2 ≤ L) : (east : Site L) ≠ 0 := by
  let _ : Fact (1 < L) := ⟨hL⟩
  exact fun h => one_ne_zero (α := ZMod L) (congrArg Prod.fst h)

omit [NeZero L] in
theorem north_ne (hL : 2 ≤ L) : (north : Site L) ≠ 0 := by
  let _ : Fact (1 < L) := ⟨hL⟩
  exact fun h => one_ne_zero (α := ZMod L) (congrArg Prod.snd h)

theorem gauge_step (r : OrderingOf (Site L)) {a : Site L} (ha : a ≠ 0)
    (hF : Electron F) {x y : Site L} {D : Finset (Site L)} (h : Legal x y D) :
    phase r x y * electronStep r a F x y D / (Real.sqrt 2 : ℂ) =
    -(shift a (ordered r F) x y D) := by
  unfold electronStep shift ordered
  have hx : x ≠ x + a := fun he => ha (add_left_cancel (he.symm.trans (add_zero x).symm))
  by_cases hy : x + a = y
  · have h0 := hF.2 (x+a) y (exchange x (x+a) D) (fun e => e.1 hy)
    simp [h0]
  · rw [← mul_assoc, fermion_phase _ h.1 hx hy, neg_mul, neg_div]

theorem gauge_around (r : OrderingOf (Site L)) (hL : 2 ≤ L)
    (hF : Electron F) {x y : Site L} {D : Finset (Site L)} (h : Legal x y D) :
    phase r x y * electronAround r F x y D / (Real.sqrt 2 : ℂ) =
    -(around (ordered r F) x y D) := by
  simp only [electronAround, around, Pi.add_apply, mul_add, add_div, neg_add,
    gauge_step r (east_ne hL) hF h, gauge_step r (neg_ne_zero.mpr (east_ne hL)) hF h,
    gauge_step r (north_ne hL) hF h, gauge_step r (neg_ne_zero.mpr (north_ne hL)) hF h]

theorem gauge_intertwines (r : OrderingOf (Site L)) (hL : 2 ≤ L) (hF : Electron F) :
    ordered r (electronH r F) = H (ordered r F) := by
  funext x y D
  by_cases h : Legal x y D
  · rw [H_antisymm (ordered_physical r hF) h]
    change phase r x y * electronH r F x y D / _ = _
    simp only [electronH, restrict, h, ite_true, Pi.add_apply, turn, mul_add, add_div]
    have ht := gauge_around r hL hF h.symm
    rw [phase_flip r h.1, neg_mul, neg_div, neg_inj] at ht
    rw [gauge_around r hL hF h, ht]
    ring
  · rw [H_blocked _ h]
    simp [ordered, electronH, restrict, h]

end Nagaoka
