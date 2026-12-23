module

public import Nagaoka.Overlap

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {D : Finset (ZMod L)} {x j k : ZMod L}

theorem directed_pair (f : ZMod L → ℂ) (hj : j ∈ hood D x) (hk : k ∈ hood D x)
    (h : (k-j).val ≤ 4 * rad D x) :
    normSq (f j - f k) ≤ 27 * (rad D x:ℝ)^3 * jumpTerm D f j (k-j).val := by
  have h1 := mem_hood.mp hj
  have h2 := mem_hood.mp hk
  obtain ⟨h3,h4⟩ := rad_close h1.1
  have hr := rad_pos D j
  have hc : (rad D j:ℝ) ≤ 3 * (rad D x:ℝ) := by exact_mod_cast h4
  have hp : (rad D j:ℝ)^3 ≤ 27 * (rad D x:ℝ)^3 := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3).trans_eq
    ring
  rw [jumpTerm,ZMod.natCast_zmod_val,add_sub_cancel,
    ite_eq_left (show j ∉ D ∧ k ∉ D ∧ (k-j).val ≤ 16 * rad D j from ⟨h1.2,h2.2,by omega⟩),
    flip_sq,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hp (normSq_nonneg _)

theorem compare_pair (f : ZMod L → ℂ) (hj : j ∈ hood D x) (hk : k ∈ hood D x) :
    normSq (f j - f k) ≤ 27 * (rad D x:ℝ)^3 *
      (jumpTerm D f j (k-j).val + jumpTerm D f k (j-k).val) := by
  have h : arc j k ≤ 4 * rad D x := by
    have ha := arc_tri j x k
    rw [arc_symm j x] at ha
    have hb := (mem_hood.mp hj).1
    have hc := (mem_hood.mp hk).1
    omega
  rw [mul_add]
  rcases min_le_iff.mp h with h|h
  · rw [flip_sq]
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (jump_nonneg _ _ _ _))
      (directed_pair f hk hj h)
  · exact le_add_of_le_of_nonneg (directed_pair f hj hk h)
      (mul_nonneg (by positivity) (jump_nonneg _ _ _ _))

theorem forward_sum (D : Finset (ZMod L)) (f : ZMod L → ℂ) (x j : ZMod L) :
    ∑ k ∈ hood D x, jumpTerm D f j (k-j).val ≤ ∑ n ∈ range L, jumpTerm D f j n := by
  apply sum_le_sum_of_injOn (fun k => (k-j).val)
  · exact fun _ _ _ _ he => sub_left_inj.mp (ZMod.val_injective L he)
  · intro n hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (ZMod.val_lt _)
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => jump_nonneg _ _ _ _

theorem local_sum (D : Finset (ZMod L)) (f : ZMod L → ℂ) (x : ZMod L) :
    localPairs D f x ≤ 54 * (rad D x:ℝ)^3 *
      ∑ j ∈ hood D x, ∑ n ∈ range L, jumpTerm D f j n := by
  have ht := sum_le_sum (s:=hood D x) fun _ hj =>
    sum_le_sum (s:=hood D x) fun _ hk => compare_pair f hj hk
  simp only [← mul_sum,sum_add_distrib] at ht
  have he : (∑ j ∈ hood D x, ∑ k ∈ hood D x, jumpTerm D f k (j-k).val) =
      ∑ j ∈ hood D x, ∑ k ∈ hood D x, jumpTerm D f j (k-j).val := sum_comm
  rw [he,← two_mul] at ht
  have h := sum_le_sum (s:=hood D x) fun j _ => forward_sum D f x j
  exact ht.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left h (show 0 ≤ 54 * (rad D x:ℝ)^3 by positivity)))

def gradient (f : ZMod L → ℂ) : ℝ := ∑ x, normSq (f (x+1)-f x)

theorem interp_gradient (h : Fits D) (f : ZMod L → ℂ) :
    gradient (interp D f) ≤ 30000000000 * jumps D f := by
  let b := fun j => ∑ n ∈ range L, jumpTerm D f j n
  have hb (j) : 0 ≤ b j := sum_nonneg fun _ _ => jump_nonneg _ _ _ _
  have loc (x : ZMod L) :
      (rad D x:ℝ) * normSq (interp D f (x+1)-interp D f x) ≤
        600000000 * ∑ j ∈ hood D x, b j := by
    have hr := rad_pos D x
    apply (mul_le_mul_iff_right₀ (show 0 < (rad D x:ℝ)^3 by positivity)).mp
    have hc := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (rad D x)) 3)
      (sum_nonneg (s:=hood D x) fun j _ => hb j)
    unfold b at *
    linarith only [hc,gradient_pairs h f x,local_sum D f x]
  have hl := hood_overlap D _ b (c:=600000000) (by norm_num) hb loc
  change _ ≤ 42 * 600000000 * jumps D f at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (by norm_num) (jumps_nonneg _ _))

open scoped Classical in
theorem Strip.interp_sum {X : Type} [DecidableEq X] [Fintype X] (t : Strip L X) (F : FieldAt X) :
    (∑ D, if Fits (spinRow t.u D) then
      gradient (interp (spinRow t.u D) (fun j => F (t.u j) D)) else 0) ≤ 10^27 * t.bill F := by
  classical
  have ht : (∑ D, if Fits (spinRow t.u D) then
      gradient (interp (spinRow t.u D) (fun j => F (t.u j) D)) else 0) ≤
      30000000000 * ∑ D, jumps (spinRow t.u D) (fun j => F (t.u j) D) := by
    rw [mul_sum]
    refine sum_le_sum fun D _ => ?_
    split
    next h => exact interp_gradient h _
    next => exact mul_nonneg (by norm_num) (jumps_nonneg _ _)
  linarith only [ht,t.jump_sum F,t.bill_nonneg F]

end Nagaoka
