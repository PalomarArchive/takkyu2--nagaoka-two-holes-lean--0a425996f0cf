module

public import Nagaoka.Scale

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L]

def hood (D : Finset (ZMod L)) (x : ZMod L) := disk x (2 * rad D x) \ D
def tent (D : Finset (ZMod L)) (x j : ZMod L) : ℝ :=
  if j ∈ D then 0 else ((rad D x - arc x j : ℕ) : ℝ)
def total (D : Finset (ZMod L)) (x : ZMod L) : ℝ := ∑ j, tent D x j

def interp (D : Finset (ZMod L)) (f : ZMod L → ℂ) (x : ZMod L) : ℂ :=
  (∑ j, (tent D x j : ℂ) * f j) / (total D x : ℂ)

def Fits (D : Finset (ZMod L)) : Prop := ∀ x, rad D x ≤ L

variable {D : Finset (ZMod L)} {x j : ZMod L}

@[simp] theorem mem_hood : j ∈ hood D x ↔ arc x j ≤ 2 * rad D x ∧ j ∉ D := by
  simp [hood]

theorem hood_card (D : Finset (ZMod L)) (x : ZMod L) : (hood D x).card ≤ 6 * rad D x := by
  have h : (hood D x).card ≤ 2*(2*rad D x + 1) :=
    (card_le_card sdiff_subset).trans (disk_card _ _)
  have := rad_pos D x
  omega

theorem tent_nonneg (D : Finset (ZMod L)) (x j : ZMod L) : 0 ≤ tent D x j := by
  unfold tent
  split <;> positivity

theorem tent_bound (D : Finset (ZMod L)) (x j : ZMod L) : tent D x j ≤ rad D x := by
  unfold tent
  split
  · positivity
  · exact_mod_cast Nat.sub_le (rad D x) (arc x j)

theorem tent_off (h : j ∉ hood D x) : tent D x j = 0 ∧ tent D (x+1) j = 0 := by
  by_cases hj : j ∈ D
  · simp [tent,hj]
  have ho : ¬ arc x j ≤ 2 * rad D x := fun he => h (mem_hood.mpr ⟨he,hj⟩)
  have ha := arc_tri x (x+1) j
  rw [arc_symm x (x+1)] at ha
  have hb := arc_one x
  have hc := rad_next D x
  have hd := rad_pos D x
  simp only [tent,ite_eq_right hj,Nat.cast_eq_zero]
  omega

theorem tent_next (D : Finset (ZMod L)) (x j : ZMod L) :
    (tent D (x+1) j - tent D x j)^2 ≤ 4 := by
  by_cases hj : j ∈ D
  · norm_num [tent,hj]
  have ha := arc_tri x (x+1) j
  rw [arc_symm x (x+1)] at ha
  have hb := arc_tri (x+1) x j
  have hc := arc_one x
  have hd := rad_next D x
  have h1 : tent D (x+1) j ≤ tent D x j + 2 := by
    simp only [tent,ite_eq_right hj]
    exact_mod_cast (show rad D (x+1) - arc (x+1) j ≤ rad D x - arc x j + 2 by omega)
  have h2 : tent D x j ≤ tent D (x+1) j + 2 := by
    simp only [tent,ite_eq_right hj]
    exact_mod_cast (show rad D x - arc x j ≤ rad D (x+1) - arc (x+1) j + 2 by omega)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem tent_exact (h : rad D x = 1) (j : ZMod L) :
    tent D x j = if j = x then 1 else 0 := by
  by_cases he : j = x
  · simp [he,tent,rad_up h,h]
  have hh : 1 - arc x j = 0 := by
    have := mt (arc_zero x j).mp (Ne.symm he)
    omega
  simp [tent,he,h,hh]

theorem interp_exact (h : rad D x = 1) (f : ZMod L → ℂ) : interp D f x = f x := by
  simp [interp,total,tent_exact h,apply_ite Complex.ofReal,ite_mul]

theorem total_lower (h : Fits D) (x : ZMod L) : (rad D x : ℝ)^2 ≤ 8 * total D x := by
  let r := rad D x
  have hr : 0 < r := rad_pos _ _
  let A := offsets x (r/2+1)
  let B := A \ D
  have he : A.card = r/2+1 := offsets_card _ (by have : r ≤ L := h x; omega)
  have hc : (A ∩ D).card ≤ hits D x r := by
    apply card_le_card
    intro j hj
    obtain ⟨hj,hd⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨hd,mem_disk.mpr ((offsets_in hj).trans (Nat.div_le_self _ _))⟩
  have hf : 8 * hits D x r ≤ r := few_hits D x
  have hn : r ≤ 4 * B.card := by
    have he' : B.card + (A ∩ D).card = A.card := card_sdiff_add_card_inter _ _
    omega
  have hm : (r:ℝ) ≤ 4 * (B.card:ℝ) := by exact_mod_cast hn
  have hp : ∑ _ ∈ B, (r:ℝ) ≤ 2 * total D x := by
    rw [total,mul_sum]
    apply (sum_le_sum (g := fun j => 2 * tent D x j) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun j _ _ =>
        mul_nonneg (by norm_num) (tent_nonneg _ _ _))
    intro j hj
    obtain ⟨ha,hd⟩ := mem_sdiff.mp hj
    have hh : arc x j ≤ r/2 := offsets_in ha
    simp only [tent,ite_eq_right hd]
    exact_mod_cast (show r ≤ 2 * (r - arc x j) by omega)
  rw [sum_const,nsmul_eq_mul] at hp
  change (r:ℝ)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) r),hp]

theorem total_pos (h : Fits D) (x : ZMod L) : 0 < total D x := by
  have hr := rad_pos D x
  linarith only [total_lower h x,show 0 < (rad D x:ℝ)^2 by positivity]

end Nagaoka
