module

public import Nagaoka.Field

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {X : Type} [DecidableEq X]

def walk (u : ZMod L → X) (k : ℕ) := relocate k (fun i => slide u i k)
def atNode (u : ZMod L → X) (F : FieldAt X) (z : Node L X) := F (u z.1) z.2

omit [NeZero L] in
theorem walk_step (u : ZMod L → X) (F : FieldAt X) (k : ℕ) (z : Node L X) :
    normSq (atNode u F (walk u (k+1) z) - atNode u F (walk u k z)) =
      bondCost F (u (walk u k z).1) (u ((walk u k z).1+1)) (walk u k z).2 := by
  simp only [atNode,walk,relocate,Equiv.coe_fn_mk,move_step,Nat.cast_succ,← add_assoc,bondCost]

theorem walk_cost [Fintype X] (u : ZMod L → X) (F : FieldAt X) (n : ℕ) :
    (∑ z, normSq (atNode u F (walk u n z) - atNode u F z)) ≤
      (n:ℝ)^2 * stripEnergy u F := by
  have hs (k : ℕ) (_ : k < n) : diff (fun _ => 1)
      (fun z => atNode u F (walk u (k+1) z)) (fun z => atNode u F (walk u k z)) ≤
        stripEnergy u F := by
    simp only [diff,ws,one_mul,walk_step]
    refine le_of_eq ((Equiv.sum_comp (walk u k) (fun z => bondCost F (u z.1) (u (z.1+1)) z.2)).trans ?_)
    rw [Fintype.sum_prod_type,stripEnergy_eq]
    rfl
  have he (z : Node L X) : walk u 0 z = z := by
    simp only [walk,relocate,Equiv.coe_fn_mk,slide_zero,move_one,Nat.cast_zero,add_zero,Prod.mk.eta]
  simpa only [diff,ws,one_mul,he] using
    diff_chain (W:=fun _ => 1) (fun _ => zero_le_one)
      (fun k z => atNode u F (walk u k z)) n hs

omit [NeZero L] in
/-- Columns are indexed in the frame b. The walk affects just one site of each row. -/
theorem walk_off (b : Bool) (i : ZMod L) (z : Node L (Site L)) (n : ℕ) :
    FixOff (rail b z.1) i (slide (rail (!b) i) z.1 n) := by
  intro j hj
  apply slide_fixed
  intro k he
  rw [rail_switch] at he
  exact hj (congrArg Prod.fst ((grid b).injective he))

theorem walk_row (b : Bool) (i : ZMod L) (z : Node L (Site L)) (n : ℕ)
    (hi : rail (!b) i z.1 ∉ z.2) :
    spinRow (rail b z.1) z.2 ⊆ spinRow (rail b z.1) (walk (rail (!b) i) n z).2 := by
  intro j hj
  have he : j ≠ i := by
    intro h
    rw [h,mem_spinRow,← rail_switch] at hj
    exact hi hj
  exact (spinRow_fixed (walk_off b i z n) z.2 j he).mp hj

variable [Fintype X]

def portion (u : ZMod L → X) (F : FieldAt X) (p : Node L X → ℕ) :=
  ∑ z, (p z:ℝ) * normSq (atNode u F z)

theorem portion_step (u : ZMod L → X) (F : FieldAt X) {p q : Node L X → ℕ}
    {B : ℕ} (hb : ∀ z, p z ≤ B) (n : ℕ)
    (hp : ∀ z, atNode u F z ≠ 0 → p z ≤ q (walk u n z)) :
    portion u F p ≤ 2 * (B * ((n:ℝ)^2 * stripEnergy u F) + portion u F q) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (walk_cost u F n) (Nat.cast_nonneg B)) le_rfl) (by norm_num))
  unfold portion
  conv_rhs => enter [2,2]; rw [← Equiv.sum_comp (walk u n)]
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : atNode u F z = 0
  · rw [hz,map_zero,mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _)))
  have ht := compare_three (atNode u F z) (atNode u F (walk u n z)) 0
  rw [sub_zero,sub_zero,flip_sq (atNode u F z)] at ht
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (p z))).trans
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb z)) (normSq_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp z hz)) (normSq_nonneg _))) (by norm_num)

/-- Average a bounded multiplicity over r displacements. The arrival count is
only needed where the arrival amplitude is nonzero, and similarly at departure. -/
theorem portion_bound (u : ZMod L → X) (F : FieldAt X) {p q : Node L X → ℕ}
    {B r : ℕ} (hb : ∀ z, p z ≤ B) (v : ℕ → Node L X → ℕ)
    (hp : ∀ n < r, ∀ z, atNode u F z ≠ 0 → p z ≤ v n (walk u n z))
    (hq : ∀ z, atNode u F z ≠ 0 → ∑ n ∈ range r, v n z ≤ q z) :
    (r:ℝ) * portion u F p ≤ 2 * (B * (r:ℝ)^3 * stripEnergy u F + portion u F q) := by
  have ha : (∑ n ∈ range r, portion u F (v n)) ≤ portion u F q := by
    unfold portion
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_mul,← Nat.cast_sum]
    by_cases hz : atNode u F z = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hq z hz)) (normSq_nonneg _)
  have he : 0 ≤ stripEnergy u F := by
    rw [stripEnergy_eq]
    exact sum_nonneg fun _ _ => edgeSum_nonneg _ _ _
  have hs : (∑ _ ∈ range r, portion u F p) ≤
      ∑ n ∈ range r, 2 * (B * ((r:ℝ)^2 * stripEnergy u F) + portion u F (v n)) := by
    refine sum_le_sum fun n hn => (portion_step u F hb n (hp n (mem_range.mp hn))).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Nat.cast_nonneg n) (Nat.cast_le.mpr (mem_range.mp hn).le) 2) he)
        (Nat.cast_nonneg B)) le_rfl) (by norm_num)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul] at hs
  linarith only [ha,hs]

end Nagaoka
