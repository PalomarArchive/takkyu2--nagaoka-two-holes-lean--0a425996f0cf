module
public import Nagaoka.Model

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka
variable {X : Type} [Fintype X] [Nonempty X]

theorem sum_avg (f : X → ℂ) : ∑ _ : X, avg f = ∑ x, f x := by
  have hc : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul, avg]
  exact mul_div_cancel₀ _ hc

theorem variance (f : X → ℂ) :
    (∑ _ : X, normSq (avg f)) + (∑ x, normSq (f x - avg f)) =
      ∑ x, normSq (f x) := by
  have h : (∑ x, (f x * conj (avg f)).re) = ∑ _ : X, normSq (avg f) := by
    rw [← Complex.re_sum, ← sum_mul, ← sum_avg f, sum_mul, Complex.re_sum]
    exact sum_congr rfl fun _ _ => by rw [Complex.mul_conj, Complex.ofReal_re]
  simp only [normSq_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [h]
  ring

theorem avg_contract (f : X → ℂ) :
    (∑ _ : X, normSq (avg f)) ≤ ∑ x, normSq (f x) :=
  le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => normSq_nonneg _))
    (variance f).le

omit [Nonempty X] in
theorem avg_antisymm (a : X → X → ℂ) (ha : ∀ x y, a y x = -a x y) :
    ∑ y, avg (fun x => a x y) = 0 := by
  have h : (∑ y, ∑ x, a x y) = -(∑ y, ∑ x, a x y) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => ha j i
  have hh : (∑ y, ∑ x, a x y) = 0 := by
    have ht : 2 * (∑ y, ∑ x, a x y) = 0 := by
      rw [two_mul, ← sub_neg_eq_add, sub_eq_zero.mpr h]
    exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
  simp only [avg, div_eq_mul_inv, ← sum_mul, hh, zero_mul]

theorem bessel_pair (a : X → X → ℂ) (ha : ∀ x y, a y x = -a x y) :
    (∑ y, ∑ _ : X, normSq (avg (fun x => a x y))) +
    (∑ _ : X, ∑ x, normSq (avg (a x))) ≤ ∑ y, ∑ x, normSq (a x y) := by
  let b := fun y => avg (fun x => a x y)
  have hb : ∑ y, b y = 0 := avg_antisymm a ha
  have hd : (∑ _ : X, ∑ x, normSq (avg (a x))) ≤
      ∑ y, ∑ x, normSq (a x y - b y) := by
    rw [sum_comm, sum_comm (f := fun y x => normSq (a x y - b y))]
    refine sum_le_sum fun x _ => ?_
    have hc := avg_contract (fun y => a x y - b y)
    simp only [avg, sum_sub_distrib, hb, sub_zero] at hc
    exact hc
  refine (add_le_add le_rfl hd).trans_eq ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => variance (fun x => a x y)

/-- Occupation of the spatially constant one-hole orbital. -/
theorem zero_mode_bound (g : Wave X) (hg : Physical g) :
    mass (p₁ g) + mass (p₂ g) ≤ mass g := by
  unfold mass p₁ p₂
  rw [← sum_add_distrib]
  exact sum_le_sum fun D _ => bessel_pair (fun x y => g x y D) fun x y => hg.1 x y D

end Nagaoka
