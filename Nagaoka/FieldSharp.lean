module

public import Nagaoka.Loss

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L r m : ℕ} [NeZero L] {a : ℝ} {F : FieldAt (Site L)}

theorem field_sharp (hL : 2 ≤ L) (ha : 0 < a) (hd : 1+16*r ≤ L)
    (hp : 0 < r) (b : Bool) (hf : FieldUp F) (hw : FieldWeight m F) :
    w L * fieldDev b F ≤ (1+a)*flow b F + (1+a⁻¹)*w L *
      (10^10 * ((m:ℝ)/(r:ℝ)^2) * bulk F +
      10^36 * ((r:ℝ)^2+L*r) * (flow b F+flow (!b) F)) := by
  have ht := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun D _ =>
    row_total hL ha hd (rail b j) F D
  simp only [sum_add_distrib,← mul_sum] at ht
  have he : (∑ j, ∑ D, rowEnergy (rail b j) F D) = flow b F := stripEnergy_sum b F
  rw [he] at ht
  apply ht.trans
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (w_nonneg _)))
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (exceptional_mass b (show r ≤ L by omega) hp hf hw) (by norm_num : (0:ℝ) ≤ 80000))
    (mul_le_mul_of_nonneg_left (smooth_sum hL b F) (by positivity : (0:ℝ) ≤ 32768 * L * r))).trans
  have h1 := add_nonneg (flow_nonneg b F) (flow_nonneg (!b) F)
  have h2 := mul_nonneg (sq_nonneg (r:ℝ)) h1
  have h3 := mul_nonneg (show (0:ℝ) ≤ (L:ℝ)*r by positivity) h1
  have h4 := mul_nonneg (show (0:ℝ) ≤ (m:ℝ)/(r:ℝ)^2 by positivity) (bulk_nonneg F)
  linarith only [h2,h3,h4]

end Nagaoka
