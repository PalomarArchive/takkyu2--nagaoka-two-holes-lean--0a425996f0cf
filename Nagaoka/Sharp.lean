module

public import Nagaoka.Primitive

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L]

theorem dev_compare {a : ℝ} (ha : 0 < a) (f g : ZMod L → ℂ) :
    dev f ≤ (1+a) * dev g + (1+a⁻¹) * l2 (f-g) := by
  have he : avg (f-g) = avg f - avg g := by simp only [avg,Pi.sub_apply,sum_sub_distrib,sub_div]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (dev_le (f-g))
    (show 0 ≤ 1+a⁻¹ by positivity)))
  rw [dev,dev,dev,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := young_sq ha (g x-avg g) ((f-g) x-avg (f-g))
  rw [show g x-avg g+((f-g) x-avg (f-g)) = f x-avg f by rw [he,Pi.sub_apply]; abel] at h
  exact h

theorem sharp_part (hL : 2 ≤ L) (u h : ZMod L → ℂ) :
    w L * dev (u-primitive h) ≤ ∑ i, normSq (u (i+1)-u i-h i) := by
  let d := fun i => u (i+1)-u i-h i
  have he : avg d = -avg h := by
    have ht : (∑ i, u (i+1)) = ∑ i, u i := Equiv.sum_comp (Equiv.addRight (1:ZMod L)) u
    simp only [d,avg,sum_sub_distrib,ht,sub_self,zero_sub,neg_div]
  apply (poincare hL (u-primitive h)).trans
  apply le_trans _ (dev_le d)
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [Pi.sub_apply,Pi.sub_apply,he]
    apply congrArg normSq
    unfold d
    rw [show u (i+1)-primitive h (i+1)-(u i-primitive h i) =
      u (i+1)-u i-(primitive h (i+1)-primitive h i) by abel,primitive_step]; abel)

/-- The part of the gradient off S is paid for with coefficient one.
The price on S involves its size times L, before multiplication by the cyclic gap. -/
theorem sparse_poincare (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (f u : ZMod L → ℂ) (S : Finset (ZMod L)) (E : ZMod L → ℝ)
    (he : ∀ i, 0 ≤ E i) (hg : ∀ i ∉ S, normSq (u (i+1)-u i) ≤ E i) :
    w L * dev f ≤ (1+a) * ∑ i, E i +
      (1+a⁻¹) * w L * (2 * l2 (f-u) + 8 * L * S.card * gradient u) := by
  let h := fun i => if i ∈ S then u (i+1)-u i else 0
  have hh : ∀ i ∉ S, h i = 0 := fun _ hi => ite_eq_right hi
  have hc : w L * dev (u-primitive h) ≤ ∑ i, E i := by
    apply (sharp_part hL u h).trans
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · simpa only [h,ite_eq_left hi,sub_self,map_zero] using he i
    · simpa only [hh i hi,sub_zero] using hg i hi
  have hb : l2 h ≤ gradient u := by
    refine sum_le_sum fun i _ => ?_
    unfold h
    split
    · exact le_rfl
    · rw [map_zero]; exact normSq_nonneg _
  have hp := (primitive_bound h S hh).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hd : l2 (f-(u-primitive h)) ≤ 2 * (l2 (f-u) + l2 (primitive h)) := by
    simp only [l2,← sum_add_distrib,mul_sum,Pi.sub_apply]
    refine sum_le_sum fun i _ => ?_
    have ht := compare_three (f i) (u i) (u i-primitive h i)
    rwa [sub_sub_cancel] at ht
  have hl : l2 (f-(u-primitive h)) ≤ 2 * l2 (f-u) + 8 * L * S.card * gradient u := by
    linarith only [hp,hd]
  have h1 := mul_le_mul_of_nonneg_left (dev_compare ha f (u-primitive h)) (w_nonneg L)
  have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+a by positivity)
  have h3 := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (show 0 ≤ 1+a⁻¹ by positivity) (w_nonneg L))
  linarith only [h1,h2,h3]

variable {X : Type} [DecidableEq X]

def line (u : ZMod L → X) (F : FieldAt X) (D : Finset X) (i : ZMod L) := F (u i) D
def rowEnergy (u : ZMod L → X) (F : FieldAt X) (D : Finset X) :=
  ∑ i, bondCost F (u i) (u (i+1)) D
def badMass (u : ZMod L → X) (F : FieldAt X) (D : Finset X) :=
  ∑ i ∈ bad (spinRow u D), normSq (line u F D i)

theorem good_edge (u : ZMod L → X) (F : FieldAt X) (D : Finset X) (x : ZMod L)
    (hx : x ∉ bad (spinRow u D)) :
    let v := interp (spinRow u D) (line u F D)
    normSq (v (x+1)-v x) = bondCost F (u x) (u (x+1)) D := by
  let A := spinRow u D
  have ht : excess A x = 0 := by
    by_contra he
    exact hx (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero he⟩)
  have hp : rad A (x+1) = 1 := by
    have h1 := excess_lip A (x+1) x
    have h2 := arc_one x
    unfold rad; omega
  have hq : rad A x = 1 := by simp [rad,ht]
  have hg := exchange_up (mt mem_spinRow.mpr (rad_up hq)) (mt mem_spinRow.mpr (rad_up hp))
  dsimp only
  unfold A at hp hq
  rw [interp_exact hp,interp_exact hq,bondCost,hg]
  rfl

theorem sharp_row (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (u : ZMod L → X) (F : FieldAt X) (D : Finset X) (h : Fits (spinRow u D)) :
    w L * dev (line u F D) ≤ (1+a) * rowEnergy u F D +
    (1+a⁻¹) * w L * (80000 * badMass u F D + 32768 * L * (spinRow u D).card *
      gradient (interp (spinRow u D) (line u F D))) := by
  have hs := sparse_poincare hL ha (line u F D) (interp (spinRow u D) (line u F D))
    (bad (spinRow u D)) (fun i => bondCost F (u i) (u (i+1)) D)
    (fun _ => normSq_nonneg _) (fun i hi => (good_edge u F D i hi).le)
  apply hs.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (w_nonneg _))
  apply add_le_add
  · have he : l2 (line u F D-interp (spinRow u D) (line u F D)) ≤ 40000 * badMass u F D := by
      apply le_trans _ (interp_error h (line u F D))
      exact le_of_eq (sum_congr rfl fun _ _ => flip_sq _ _)
    linarith only [he]
  · apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => normSq_nonneg _)
    have hc : ((bad (spinRow u D)).card:ℝ) ≤ 4096 * ((spinRow u D).card:ℝ) :=
      by exact_mod_cast bad_card (spinRow u D)
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) L)]

end Nagaoka
