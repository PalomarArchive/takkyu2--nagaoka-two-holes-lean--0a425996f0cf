module

public import Nagaoka.Character

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

open ZMod (stdAddChar)
variable {L : ℕ} [NeZero L]

def freq (f : ZMod L → ℂ) (k : ZMod L) : ℂ := ∑ x, f x * stdAddChar (x * k)

theorem char_orth (t : ZMod L) :
    ∑ k, stdAddChar (t * k) = if t = 0 then (L:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L h)

theorem invert_freq (f : ZMod L → ℂ) (x : ZMod L) :
    ∑ k, freq f k * conj (stdAddChar (x * k)) = L * f x := by
  simp only [freq,sum_mul, mul_assoc, ← char_neg, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul]
  rw [sum_comm]
  simp only [← mul_sum,char_orth,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

theorem parseval (f : ZMod L → ℂ) :
    ∑ k, normSq (freq f k) = L * ∑ x, normSq (f x) := by
  apply Complex.ofReal_injective
  simp only [ofReal_mul, ofReal_natCast, ofReal_sum, ← mul_conj]
  have h (k : ZMod L) :
      freq f k * conj (freq f k) = ∑ x, freq f k * conj (stdAddChar (x*k)) * conj (f x) := by
    conv_lhs => rhs; rw [freq, map_sum]
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul]; ring
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, invert_freq, mul_assoc]

theorem freq_gradient (f : ZMod L → ℂ) (k : ZMod L) :
    freq (fun x => f (x+1) - f x) k = (stdAddChar (-k) - 1) * freq f k := by
  have h : ∑ x, f (x+1) * stdAddChar (x*k) = stdAddChar (-k) * freq f k := by
    have he : (∑ x, f (x+1) * stdAddChar ((x+1)*k)) = freq f k :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun x => f x * stdAddChar (x*k))
    rw [← he,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm (stdAddChar (-k)),← AddChar.map_add_eq_mul,add_mul,one_mul,
      show -k + (x*k + k) = x*k by abel]
  simp only [freq,sub_mul,sum_sub_distrib,one_mul]
  exact congrArg (· - freq f k) h

theorem cycle_gap (hL : 2 ≤ L) (f : ZMod L → ℂ) (h : ∑ x, f x = 0) :
    w L * ∑ x, normSq (f x) ≤ ∑ x, normSq (f (x+1) - f x) := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_left_comm, ← parseval, ← parseval (fun x => f (x+1) - f x),mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [freq_gradient,normSq_mul]
  by_cases hk : k = 0
  · simp [freq,hk,h]
  · exact mul_le_mul_of_nonneg_right (gap_lower hL (neg_ne_zero.mpr hk)) (normSq_nonneg _)

theorem poincare (hL : 2 ≤ L) (f : ZMod L → ℂ) :
    w L * ∑ x, normSq (f x - avg f) ≤ ∑ x, normSq (f (x+1) - f x) := by
  have h : ∑ x, (f x - avg f) = 0 := by rw [sum_sub_distrib,sum_avg,sub_self]
  simpa only [sub_sub_sub_cancel_right] using cycle_gap hL _ h

end Nagaoka
