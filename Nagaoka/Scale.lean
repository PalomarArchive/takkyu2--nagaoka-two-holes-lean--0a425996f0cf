module

public import Nagaoka.Travel

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {X : Type} [DecidableEq X]

def jumpTerm (D : Finset (ZMod L)) (f : ZMod L → ℂ) (i : ZMod L) (n : ℕ) : ℝ :=
  if i ∉ D ∧ i+n ∉ D ∧ n ≤ 16 * rad D i then normSq (f (i+n)-f i) / (rad D i : ℝ)^3 else 0

def jumps (D : Finset (ZMod L)) (f : ZMod L → ℂ) : ℝ :=
  ∑ i, ∑ n ∈ range L, jumpTerm D f i n

theorem jump_nonneg (D : Finset (ZMod L)) (f : ZMod L → ℂ) (i : ZMod L) (n : ℕ) :
    0 ≤ jumpTerm D f i n := by
  unfold jumpTerm
  split
  · exact div_nonneg (normSq_nonneg _) (by positivity)
  · exact le_rfl

theorem jumps_nonneg (D : Finset (ZMod L)) (f : ZMod L → ℂ) : 0 ≤ jumps D f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => jump_nonneg _ _ _ _

omit [NeZero L] in
theorem scale_sum (L r : ℕ) (hr : 0 < r) :
    (∑ n ∈ range L, 100 * ((n:ℝ)+1)^2 *
      (if n ≤ 512*r then 100000 / (r:ℝ)^3 else 0)) ≤ 10^16 := by
  let C := 100 * (513 * (r:ℝ))^2 * (100000 / (r:ℝ)^3)
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ n ∈ range L, if n < 513*r then C else 0 := by
      refine sum_le_sum fun n _ => ?_
      split
      next hn =>
        rw [ite_eq_left (show n < 513*r by omega)]
        have h : (n:ℝ)+1 ≤ 513*(r:ℝ) := by exact_mod_cast (show n+1 ≤ 513*r by omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h 2) (by norm_num)) (by positivity)
      next =>
        rw [mul_zero]
        split <;> first | exact hc | exact le_rfl
    _ ≤ (513*(r:ℝ)) * C := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hc
      have h : ((range L).filter fun n => n < 513*r).card ≤ (range (513*r)).card :=
        card_le_card fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      rw [card_range] at h
      exact_mod_cast h
    _ = 1350056970000000 := by unfold C; field_simp; ring
    _ ≤ _ := by norm_num

variable [Fintype X]

namespace Strip
variable (t : Strip L X) (F : FieldAt X)

def bill : ℝ := ∑ i, ∑ D, t.charge F (i,D)

theorem bill_nonneg : 0 ≤ t.bill F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => t.charge_nonneg F _

theorem bill_flat : ∑ z, t.charge F z = t.bill F := Fintype.sum_prod_type _

theorem jump_eq (n : ℕ) : diff (jumpWeight t.u n) (t.endpoint F n) (t.endpoint F 0) =
    ∑ D, ∑ i, jumpTerm (spinRow t.u D) (fun j => F (t.u j) D) i n := by
  rw [diff,ws,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun i _ => ?_
  simp only [jumpTerm,jumpWeight,mem_spinRow,endpoint,Nat.cast_zero,add_zero]
  split <;> simp [div_eq_mul_inv,mul_comm]

/-- Sum over displacements *after* reindexing at the point where the cost is paid. -/
theorem jump_sum :
    (∑ D, jumps (spinRow t.u D) (fun j => F (t.u j) D)) ≤ 10^16 * t.bill F := by
  calc
    _ = ∑ n ∈ range L, diff (jumpWeight t.u n) (t.endpoint F n) (t.endpoint F 0) := by
      simp only [jumps,t.jump_eq]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun D _ => sum_comm
    _ ≤ ∑ n ∈ range L, 100 * ((n:ℝ)+1)^2 * ws (stageWeight t.u n) (t.charge F) :=
      sum_le_sum fun n hn => t.long_jump F (mem_range.mp hn) (jump_cover t.iu (mem_range.mp hn))
    _ ≤ _ := by
      simp only [ws,mul_sum,← mul_assoc]
      rw [sum_comm,← t.bill_flat,mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (scale_sum L _ (rad_pos (spinRow t.u z.2) z.1))
        (t.charge_nonneg F z)

end Strip

end Nagaoka
