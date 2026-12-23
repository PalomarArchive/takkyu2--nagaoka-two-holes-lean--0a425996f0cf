module

public import Nagaoka.Heavy

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L r : ℕ} [NeZero L] {a : ℝ} {X : Type} [DecidableEq X]
open scoped Classical

def smoothCost (u : ZMod L → X) (F : FieldAt X) (D : Finset X) := if Fits (spinRow u D)
  then gradient (interp (spinRow u D) (line u F D)) else 0

theorem smooth_nonneg (u : ZMod L → X) (F : FieldAt X) (D : Finset X) :
    0 ≤ smoothCost u F D := by
  unfold smoothCost
  split
  · exact sum_nonneg fun _ _ => normSq_nonneg _
  · exact le_rfl

theorem row_total (hL : 2 ≤ L) (ha : 0 < a) (hd : 1+16*r ≤ L)
    (u : ZMod L → Site L) (F : FieldAt (Site L)) (D : Finset (Site L)) :
    w L * dev (line u F D) ≤ (1+a) * rowEnergy u F D + (1+a⁻¹) * w L *
    (80000 * markedMass r u F D + 32768 * L * r * smoothCost u F D) := by
  by_cases h : r < (spinRow u D).card
  · have hn : 0 ≤ rowEnergy u F D := sum_nonneg fun _ _ => normSq_nonneg _
    have hm := (dev_le (line u F D)).trans
      (show l2 (line u F D) ≤ 80000 * markedMass r u F D by
        rw [markedMass,marked,ite_eq_left h,← l2]
        linarith only [l2_nonneg (line u F D)])
    have hw := w_nonneg L
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) hn)
    have hc := smooth_nonneg u F D
    exact mul_le_mul
      (le_mul_of_one_le_left hw (le_add_of_nonneg_right (by positivity)))
      (hm.trans (le_add_of_nonneg_right (by positivity))) (sum_nonneg fun _ _ => normSq_nonneg _) (by positivity)
  have hi := Nat.le_of_not_gt h
  have ht : Fits (spinRow u D) := fun x => (rad_bound _ x).trans (by omega)
  apply (sharp_row hL ha u F D ht).trans
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (w_nonneg _)))
  rw [markedMass,marked,ite_eq_right h,smoothCost,ite_eq_left ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity))
    (sum_nonneg fun _ _ => normSq_nonneg _))

theorem smooth_sum (hL : 2 ≤ L) (b : Bool) (F : FieldAt (Site L)) :
    (∑ j, ∑ D, smoothCost (rail b j) F D) ≤ 4*10^28 * (flow b F + flow (!b) F) := by
  have h := sum_le_sum (s:=univ) fun j _ => (band hL b j).interp_sum F
  rw [← mul_sum] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (sum_band hL b F) (by norm_num : (0:ℝ) ≤ 10^27)).trans_eq
  ring

end Nagaoka
