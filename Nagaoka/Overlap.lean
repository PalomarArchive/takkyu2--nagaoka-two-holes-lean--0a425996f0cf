module

public import Nagaoka.Gradient

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {D : Finset (ZMod L)}

/-- Charge a local average to its samples. Each sample has only O(its radius) centers. -/
theorem hood_overlap (D : Finset (ZMod L)) (a b : ZMod L → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ x, (rad D x:ℝ) * a x ≤ c * ∑ j ∈ hood D x, b j) :
    ∑ x, a x ≤ (42*c) * ∑ j, b j := by
  let cost := fun x j => if j ∈ hood D x then c * b j / (rad D x:ℝ) else 0
  calc
    _ ≤ ∑ x, ∑ j, cost x j := by
      refine sum_le_sum fun x _ => ?_
      have hr := rad_pos D x
      simp only [cost,sum_ite_mem,univ_inter,div_eq_mul_inv,← sum_mul,← mul_sum]
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀' (by positivity)).mpr (h x)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun j _ => ?_
      let A := disk j (6 * rad D j)
      have hp := rad_pos D j
      have hd : (A.card:ℝ) ≤ 14 * (rad D j:ℝ) := by
        have := disk_card j (6 * rad D j)
        exact_mod_cast (show (disk j (6 * rad D j)).card ≤ 14 * rad D j by omega)
      have hv := hb j
      calc
        _ ≤ ∑ x, if x ∈ A then 3 * (c * b j) / (rad D j:ℝ) else 0 := by
          refine sum_le_sum fun x _ => ?_
          unfold cost
          split
          next hx =>
            have he := (mem_hood.mp hx).1
            obtain ⟨hl,hu⟩ := rad_close he
            have hx' : x ∈ A := mem_disk.mpr (by rw [arc_symm]; omega)
            have hr := rad_pos D x
            rw [ite_eq_left hx']
            have hh : (rad D j:ℝ) ≤ 3 * (rad D x:ℝ) := by exact_mod_cast hu
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hc hv)).trans_eq (by ring)
          next => split <;> positivity
        _ ≤ _ := by
          rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
          apply (mul_le_mul_of_nonneg_right hd (by positivity)).trans
          exact le_of_eq (by field_simp; ring)

theorem interp_error (h : Fits D) (f : ZMod L → ℂ) :
    ∑ x, normSq (interp D f x - f x) ≤ 40000 * ∑ x ∈ bad D, normSq (f x) := by
  let b := fun j => if j ∈ bad D then normSq (f j) else 0
  have hb (j) : 0 ≤ b j := by unfold b; split <;> first | exact normSq_nonneg _ | exact le_rfl
  have he : ∑ j, b j = ∑ j ∈ bad D, normSq (f j) := by simp only [b,sum_ite_mem,univ_inter]
  let a := fun x => if rad D x = 1 then 0 else normSq (interp D f x)
  have ha (x) : (rad D x:ℝ) * a x ≤ 384 * ∑ j ∈ hood D x, b j := by
    unfold a
    split
    next => rw [mul_zero]; exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => hb j)
    next hx =>
      have hm := mean_error h f x 0
      simp only [sub_zero] at hm
      have heq : ∑ j ∈ hood D x, b j = ∑ j ∈ hood D x, normSq (f j) :=
        sum_congr rfl fun _ hj => ite_eq_left (bad_near hx (mem_hood.mp hj).1)
      rw [heq]
      exact hm
  have hl := hood_overlap D a b (c:=384) (by norm_num) hb ha
  have hs : ∑ x, normSq (interp D f x - f x) ≤ ∑ x, 2 * (a x + b x) := by
    apply sum_le_sum
    intro x _
    by_cases hx : rad D x = 1
    · simp only [interp_exact hx,sub_self,map_zero,a,hx,ite_true,zero_add]
      exact mul_nonneg (by norm_num) (hb x)
    have ht := compare_three (interp D f x) 0 (f x)
    have hx' := bad_near hx (show arc x x ≤ 2 * rad D x by simp)
    rw [sub_zero,zero_sub,normSq_neg] at ht
    simp only [a,b,ite_eq_right hx,ite_eq_left hx']
    exact ht
  rw [← mul_sum,sum_add_distrib] at hs
  rw [← he]
  linarith only [hl,hs,sum_nonneg (s:=univ) fun j _ => hb j]

end Nagaoka
