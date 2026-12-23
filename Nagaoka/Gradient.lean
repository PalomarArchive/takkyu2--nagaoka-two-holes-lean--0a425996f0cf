module

public import Nagaoka.Tent

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {D : Finset (ZMod L)}

def localPairs (D : Finset (ZMod L)) (f : ZMod L → ℂ) (x : ZMod L) : ℝ :=
  ∑ j ∈ hood D x, ∑ k ∈ hood D x, normSq (f j - f k)

theorem centered (h : Fits D) (f : ZMod L → ℂ) (x : ZMod L) (c : ℂ) :
    (total D x : ℂ) * (interp D f x - c) = ∑ j, (tent D x j : ℂ) * (f j - c) := by
  have hp : (total D x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (total_pos h x).ne'
  rw [mul_sub,interp,mul_div_cancel₀ _ hp]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total,ofReal_sum]

theorem centered_step (h : Fits D) (f : ZMod L → ℂ) (x : ZMod L) :
    (total D (x+1) : ℂ) * (interp D f (x+1) - interp D f x) =
      ∑ j, ((tent D (x+1) j - tent D x j : ℝ) : ℂ) * (f j - interp D f x) := by
  simp only [ofReal_sub,sub_mul,sum_sub_distrib,← centered h,sub_self,mul_zero,sub_zero]

theorem weighted_cauchy (s : Finset (ZMod L)) (a : ZMod L → ℝ) (f : ZMod L → ℂ)
    (b : ℝ) (hs : ∀ j ∉ s, a j = 0) (ha : ∀ j, (a j)^2 ≤ b) :
    normSq (∑ j, (a j:ℂ) * f j) ≤ s.card * (b * ∑ j ∈ s, normSq (f j)) := by
  rw [← sum_subset (f := fun j => (a j:ℂ) * f j) (subset_univ s)
    (fun j _ hj => by rw [hs j hj,ofReal_zero,zero_mul]),mul_sum]
  apply (cauchy_sum _ _).trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [normSq_mul,normSq_ofReal,← sq]
  exact mul_le_mul_of_nonneg_right (ha _) (normSq_nonneg _)

theorem mean_error (h : Fits D) (f : ZMod L → ℂ) (x : ZMod L) (c : ℂ) :
    (rad D x:ℝ) * normSq (interp D f x - c) ≤
      384 * ∑ j ∈ hood D x, normSq (f j - c) := by
  have hw := weighted_cauchy (hood D x) (tent D x) (fun j => f j - c)
    ((rad D x : ℝ)^2) (fun _ hj => (tent_off hj).1)
    (fun j => pow_le_pow_left₀ (tent_nonneg _ _ _) (tent_bound _ _ _) 2)
  rw [← centered h,normSq_mul,normSq_ofReal,← sq] at hw
  have hr := rad_pos D x
  have hc : ((hood D x).card:ℝ) ≤ 6 * (rad D x:ℝ) := by exact_mod_cast hood_card D x
  have hb := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sq_nonneg (rad D x : ℝ)) (sum_nonneg
      (s := hood D x) (fun j _ => normSq_nonneg (f j - c))))
  have ha := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) (total_lower h x) 2) (normSq_nonneg (interp D f x - c))
  apply (mul_le_mul_iff_right₀ (show 0 < (rad D x:ℝ)^3 by positivity)).mp
  linarith only [ha,hw,hb]

theorem mean_pairs (h : Fits D) (f : ZMod L → ℂ) (x : ZMod L) :
    (rad D x:ℝ) * (∑ j ∈ hood D x, normSq (f j - interp D f x)) ≤
      384 * localPairs D f x := by
  rw [localPairs,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [flip_sq]
  have hj := mean_error h f x (f j)
  simpa only [flip_sq _ (f j)] using hj

theorem gradient_pairs (h : Fits D) (f : ZMod L → ℂ) (x : ZMod L) :
    (rad D x:ℝ)^4 * normSq (interp D f (x+1) - interp D f x) ≤
      9437184 * localPairs D f x := by
  have hw := weighted_cauchy (hood D x) (fun j => tent D (x+1) j - tent D x j)
    (fun j => f j - interp D f x) 4 (fun _ hj => by rw [(tent_off hj).2,(tent_off hj).1,sub_zero])
    (tent_next D x)
  rw [← centered_step h,normSq_mul,normSq_ofReal,← sq] at hw
  have hc : ((hood D x).card:ℝ) ≤ 6 * (rad D x:ℝ) := by exact_mod_cast hood_card D x
  have hb := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sum_nonneg
      (s := hood D x) (fun j _ => normSq_nonneg (f j - interp D f x))))
  have hrad : (rad D x:ℝ) ≤ 2 * (rad D (x+1):ℝ) := by
    have h1 := rad_next D x
    have h2 := rad_pos D (x+1)
    exact_mod_cast (show rad D x ≤ 2 * rad D (x+1) by omega)
  have ht : (rad D x:ℝ)^2 ≤ 32 * total D (x+1) := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hrad 2,total_lower h (x+1)]
  have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ht 2)
    (normSq_nonneg (interp D f (x+1) - interp D f x))
  linarith only [ha,hw,hb,mean_pairs h f x]

end Nagaoka
