module

public import Nagaoka.SpiralMean

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {x y : Site L} {D : Finset (Site L)}

omit [NeZero L] in
theorem east_opp (hL : 3 ≤ L) : (east : Site L) ≠ -east := by
  have h : (1 : ZMod L) ≠ -1 := by
    let _ : Fact (1 < L) := ⟨by omega⟩
    have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
    let _ : NeZero (1 : ZMod L) := ⟨h1⟩
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one] at hv
    omega
  exact fun he => h (congrArg Prod.fst he)

omit [NeZero L] in
theorem mem_toggle_self (z : Site L) (D : Finset (Site L)) : z ∈ toggle z D ↔ z ∉ D := by
  by_cases h : z ∈ D <;> simp [toggle_apply,h]

omit [NeZero L] in
theorem mem_toggle_other {z u : Site L} (h : u ≠ z) (D : Finset (Site L)) :
    u ∈ toggle z D ↔ u ∈ D := by
  by_cases he : z ∈ D <;> simp [toggle_apply,h,he]

theorem hop_vertical (a : Site L) (ha : plane (-a) = 1)
    (x y : Site L) (D : Finset (Site L)) :
    bitHop a x y D = slater (x+a) y := by simp [bitHop,ha]

theorem bit_other {a z : Site L} (h : x+a ≠ z) (y : Site L) (D : Finset (Site L)) :
    bitHop a x y (toggle z D) = bitHop a x y D := by
  simp only [bitHop,mem_toggle_other h]

theorem local_toggle (hL : 3 ≤ L) (x y : Site L) (D : Finset (Site L)) :
    localSum x y (toggle (x+east) D) - localSum x y D =
      bitHop east x y (toggle (x+east) D) - bitHop east x y D := by
  have he : x + -east ≠ x + east := fun e => (east_opp hL).symm (add_left_cancel e)
  simp only [localSum,bit_other he,hop_vertical _ plane_south,
    hop_vertical (-north : Site L) (by rw [neg_neg,plane_north])]
  ring

theorem other_toggle (h : x.2 ≠ y.2) (D : Finset (Site L)) :
    localSum y x (toggle (x+east) D) = localSum y x D := by
  have h1 : y + east ≠ x + east := fun e => h (congrArg Prod.snd (add_right_cancel e).symm)
  have h2 : y + -east ≠ x + east := by
    intro e
    apply h
    simpa [east] using congrArg Prod.snd e.symm
  simp only [localSum,bit_other h1,bit_other h2,hop_vertical _ plane_south,
    hop_vertical (-north : Site L) (by rw [neg_neg,plane_north])]

theorem bit_difference (hL : 2 ≤ L) (x y : Site L) (D : Finset (Site L)) :
    normSq (bitHop east x y (toggle (x+east) D) - bitHop east x y D) =
    w L * normSq (slater (x+east) y) := by
  have hg : normSq (plane (-east : Site L) - 1) = w L := by
    rw [plane_neg,← map_one (starRingEnd ℂ), ← map_sub,normSq_conj]
    exact gap_one hL
  let f := slater (x+east) y
  have hh : normSq (f * plane (-east : Site L) - f) = w L * normSq f := by
    rw [← mul_sub_one, normSq_mul, hg,mul_comm]
  simp only [bitHop,mem_toggle_self]
  by_cases h : x+east ∈ D
  · simp only [h,ite_true,not_true_eq_false,ite_false]
    rw [← neg_sub, normSq_neg]
    exact hh
  · simpa only [h,ite_false,not_false_eq_true,ite_true] using hh

def residual (e : ℝ) (x y : Site L) (D : Finset (Site L)) : ℂ :=
  localSum y x D - localSum x y D - e * slater x y

theorem residual_at (e : ℝ) (hl : Legal x y D) :
    normSq ((H (spiral L) - e • spiral L) x y D) = normSq (residual e x y D) := by
  simp only [Pi.sub_apply,Pi.smul_apply,spiral_H hl,spiral_at hl,Complex.real_smul,← mul_assoc]
  rw [← sub_mul,normSq_mul,twist_norm,mul_one]
  rfl

theorem residual_diff (e : ℝ) (hL : 3 ≤ L) (h : x.2 ≠ y.2) (D : Finset (Site L)) :
    normSq (residual e x y (toggle (x+east) D) - residual e x y D) =
      w L * normSq (slater (x+east) y) := by
  rw [residual,residual,other_toggle h,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_left,← neg_sub,normSq_neg,local_toggle hL]
  exact bit_difference (by omega) x y D

theorem square_sub_bound (a b : ℂ) : normSq (a-b) ≤ 2 * (normSq a + normSq b) := by
  have h := normSq_nonneg (a+b)
  rw [normSq_add] at h
  rw [normSq_sub]
  linarith

end Nagaoka
