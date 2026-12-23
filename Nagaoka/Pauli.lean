module

public import Nagaoka.Lengths

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L T m : ℕ} [NeZero L] {a : ℝ} {g : Wave (Site L)}

theorem field_estimate (ht : 32 ≤ T) (hl : T ≤ L) (ha : 0 < a) (b : Bool)
    {F : FieldAt (Site L)} (hf : FieldUp F) (hw : FieldWeight m F) :
    w L * fieldDev b F ≤ (1+a)*flow b F +
      (1+a⁻¹)*err L T m * (w L * bulk F + (flow b F + flow (!b) F)) := by
  have hL : 2 ≤ L := by omega
  have h := choose_lengths ht hl
  apply (field_sharp hL ha h.large h.lo b hf hw).trans
  apply add_le_add le_rfl
  rw [mul_assoc,mul_assoc (1+a⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := mul_le_mul_of_nonneg_right (lengths_mass h m)
    (mul_nonneg (w_nonneg L) (bulk_nonneg F))
  have he := mul_le_mul_of_nonneg_right (lengths_flow hL ht h m)
    (add_nonneg (flow_nonneg b F) (flow_nonneg (!b) F))
  linarith only [hm,he]

def fixed (g : Wave (Site L)) (y : Site L) : FieldAt (Site L) := fun x D => g x y D

theorem fixed_bulk (g : Wave (Site L)) : ∑ y, bulk (fixed g y) = mass g := by
  unfold bulk mass
  conv_lhs => enter [2,y]; rw [sum_comm]
  exact sum_comm

theorem fixed_flow (b : Bool) (g : Wave (Site L)) :
    ∑ y, flow b (fixed g y) = cost (axis b) g := by
  unfold flow edgeSum cost mass
  conv_lhs => enter [2,y]; rw [sum_comm]
  exact sum_comm

theorem fixed_dev (b : Bool) (g : Wave (Site L)) :
    ∑ y, fieldDev b (fixed g y) = varianceSum b g := by
  unfold fieldDev varianceSum
  conv_lhs => enter [2,y]; rw [sum_comm]
  exact sum_comm

theorem direction_estimate (ht : 32 ≤ T) (hl : T ≤ L) (ha : 0 < a) (b : Bool)
    (hp : Physical g) (hw : Weight m g) :
    w L * varianceSum b g ≤ (1+a)*cost (axis b) g +
      (1+a⁻¹)*err L T m * (w L * mass g + oneCost g) := by
  have hs := sum_le_sum (s:=univ) fun y _ => field_estimate ht hl ha b (F:=fixed g y) (m:=m)
    (fun x D => hp.onDown x y D) (fun x => hw x y)
  simp only [sum_add_distrib,← mul_sum,fixed_dev,fixed_flow,fixed_bulk] at hs
  have he : cost (axis b) g + cost (axis (!b)) g = oneCost g := by
    cases b
    · rfl
    · exact add_comm _ _
  rwa [he] at hs

/-- Finite-volume form of sharp Pauli exclusion, without an energy cutoff. -/
theorem quantitative_pauli (ht : 32 ≤ T) (hl : T ≤ L) (ha : 0 < a)
    (hp : Physical g) (hw : Weight m g) :
    w L * mass g ≤ (1+a)*kinetic g +
      (1+a⁻¹)*err L T m * (4 * w L * mass g + 2 * kinetic g) := by
  have h1 := direction_estimate ht hl ha false hp hw
  have h2 := direction_estimate ht hl ha true hp hw
  have h3 := direction_estimate ht hl ha false hp.turn hw.turn
  have h4 := direction_estimate ht hl ha true hp.turn hw.turn
  simp only [axis_false,axis_true,mass_turn] at h1 h2 h3 h4
  have he := mul_le_mul_of_nonneg_left (two_row_bound g hp) (w_nonneg L)
  unfold kinetic
  unfold oneCost at *
  linarith only [he,h1,h2,h3,h4]

end Nagaoka
