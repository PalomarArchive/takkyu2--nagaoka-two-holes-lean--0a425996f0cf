module

public import Nagaoka.Zero
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset hiding pi
open Complex
open scoped ComplexConjugate
namespace Nagaoka

open Real (pi)
open ZMod (stdAddChar)

def w (L : ℕ) : ℝ := 4 * Real.sin (pi / L) ^ 2

variable {L : ℕ} [NeZero L]

theorem char_norm (j : ZMod L) : normSq (stdAddChar j) = 1 := by
  rw [Complex.normSq_eq_norm_sq,ZMod.stdAddChar_apply,Circle.norm_coe,one_pow]

theorem char_ne (j : ZMod L) : stdAddChar j ≠ 0 := by
  exact normSq_pos.mp (zero_lt_one.trans_eq (char_norm j).symm)

theorem char_neg (j : ZMod L) : stdAddChar (-j) = conj (stdAddChar j) :=
  AddChar.map_neg_eq_conj _ _

theorem char_mul_neg (j : ZMod L) : stdAddChar j * stdAddChar (-j) = 1 := by
  rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

theorem char_gap_re (j : ZMod L) :
    normSq (stdAddChar j - 1) = 2 - 2 * (stdAddChar j).re := by
  rw [normSq_sub,char_norm,normSq_one,map_one,mul_one]
  ring

theorem char_gap (j : ZMod L) :
    normSq (stdAddChar j - 1) = 4 * Real.sin (pi * j.val / L) ^ 2 := by
  rw [char_gap_re, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : 2 * (pi : ℂ) * I * j.val / L =
      ((2 * (pi * j.val / L) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, exp_ofReal_mul_I_re, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (pi * j.val / L)]

theorem gap_one (hL : 2 ≤ L) : normSq (stdAddChar (1 : ZMod L) - 1) = w L := by
  let _ : Fact (1 < L) := ⟨hL⟩
  rw [char_gap,ZMod.val_one,Nat.cast_one,mul_one,w]

theorem char_pair (hL : 2 ≤ L) :
    stdAddChar (1 : ZMod L) + stdAddChar (-1 : ZMod L) = (2 : ℂ) - w L := by
  rw [char_neg, Complex.add_conj, ← gap_one hL, char_gap_re]
  push_cast
  ring

theorem gap_lower (hL : 2 ≤ L) {j : ZMod L} (hj : j ≠ 0) :
    w L ≤ normSq (stdAddChar j - 1) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hn : j.val ≠ 0 := by
    intro hn
    apply hj
    rw [← ZMod.natCast_zmod_val j, hn, Nat.cast_zero]
  have ha : (1 : ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val by omega)
  have hb : (j.val : ℝ) + 1 ≤ L := by exact_mod_cast (j.val_lt)
  have he : pi / L ≤ pi * j.val / L := by
    gcongr
    exact le_mul_of_one_le_right Real.pi_pos.le ha
  have hf : pi / L ≤ pi - pi * j.val / L := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  have h0 : 0 ≤ pi/L := (div_pos Real.pi_pos hpos).le
  have h1 : pi/L ≤ pi/2 := by gcongr
  have hm : Real.sin (pi/L) ≤ Real.sin (pi*j.val/L) := by
    rcases le_total (pi*j.val/L) (pi/2) with h|h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h he
    · rw [← Real.sin_pi_sub (pi*j.val/L)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hf
  rw [char_gap,w]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) hm 2) (by norm_num)

omit [NeZero L] in
theorem w_nonneg (L : ℕ) : 0 ≤ w L := mul_nonneg (by norm_num) (sq_nonneg _)

omit [NeZero L] in
theorem w_le_four (L : ℕ) : w L ≤ 4 := by
  unfold w
  linarith [Real.sin_sq_le_one (pi / L)]

omit [NeZero L] in
theorem w_bounds (hL : 2 ≤ L) :
    16 ≤ w L * (L : ℝ)^2 ∧ w L * (L : ℝ)^2 ≤ 64 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0:ℝ) < L := by linarith
  have hs : 2 / (L:ℝ) ≤ Real.sin (pi / L) := by
    have hh := Real.le_sin_mul (show 0 ≤ 2 / (L:ℝ) by positivity)
      (show 2 / (L:ℝ) ≤ 1 by rw [div_le_iff₀ h0,one_mul]; exact hl)
    convert hh using 2
    ring
  have hb : Real.sin (pi / L) ≤ 4 / (L:ℝ) :=
    (Real.sin_le (div_pos Real.pi_pos h0).le).trans
      (div_le_div_of_nonneg_right Real.pi_lt_four.le h0.le)
  rw [w,mul_assoc,← mul_pow]
  rw [div_le_iff₀ h0] at hs
  rw [le_div_iff₀ h0] at hb
  constructor <;> nlinarith

omit [NeZero L] in
theorem w_pos (hL : 2 ≤ L) : 0 < w L :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (w_bounds hL).1) (sq_nonneg _)

end Nagaoka
