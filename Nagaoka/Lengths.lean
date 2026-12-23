module

public import Nagaoka.FieldSharp

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

/-- A single integer scale for both averaging steps and the dense-row cutoff. -/
structure Lengths (L T r : ℕ) : Prop where
  lo : 0 < r
  large : 1+16*r ≤ L
  ru : (r:ℝ)*T ≤ L
  rl : (L:ℝ) ≤ 2*r*T

variable {L T r m : ℕ}

theorem floor_twice {n T : ℕ} (ht : 0 < T) (hn : T ≤ n) :
    n ≤ 2 * (n/T) * T := by
  have h1 : 1 ≤ n/T := (Nat.le_div_iff_mul_le ht).mpr (by simpa)
  have h2 : T ≤ n/T*T := by simpa using Nat.mul_le_mul_right T h1
  have h3 := Nat.mod_add_div n T
  have h4 := Nat.mod_lt n ht
  rw [Nat.mul_comm T] at h3
  rw [Nat.mul_assoc]
  omega

theorem choose_lengths (ht : 32 ≤ T) (hl : T ≤ L) : Lengths L T (L/T) := by
  have htp : 0 < T := by omega
  have hr : 1 ≤ L/T := (Nat.le_div_iff_mul_le htp).mpr (by simpa)
  have hu := Nat.div_mul_le_self L T
  have hs : 32*(L/T) ≤ L :=
    (Nat.mul_le_mul_right _ ht).trans (by rwa [Nat.mul_comm])
  exact ⟨hr,by omega,by exact_mod_cast hu,by exact_mod_cast floor_twice htp hl⟩

variable [NeZero L]

omit [NeZero L] in
theorem lengths_upper (hL : 2 ≤ L) (ht : 32 ≤ T) (h : Lengths L T r) :
    w L * ((r:ℝ)^2 + L*r) ≤ 128 / (T:ℝ) := by
  have hp : 0 < T := by omega
  have hr : (r:ℝ) ≤ L := by exact_mod_cast (show r ≤ L by have := h.large; omega)
  have h1 := (mul_le_mul_of_nonneg_left h.ru (Nat.cast_nonneg (α:=ℝ) r)).trans
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) L))
  have h2 := mul_le_mul_of_nonneg_left h.ru (Nat.cast_nonneg (α:=ℝ) L)
  have he : ((r:ℝ)^2 + L*r)*T ≤ 2*(L:ℝ)^2 := by linarith only [h1,h2]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left he (w_nonneg L),(w_bounds hL).2]

def err (L T m : ℕ) : ℝ := 10^40 / (T:ℝ) + 4*10^10*(T:ℝ)^2*((m:ℝ)/(L:ℝ)^2)

theorem err_nonneg (L T m : ℕ) : 0 ≤ err L T m := by unfold err; positivity

theorem lengths_mass (h : Lengths L T r) (m : ℕ) :
    10^10 * ((m:ℝ)/(r:ℝ)^2) ≤ err L T m := by
  have hr := h.lo
  have hl := NeZero.pos L
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) h.rl 2
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)]

omit [NeZero L] in
theorem lengths_flow (hL : 2 ≤ L) (ht : 32 ≤ T) (h : Lengths L T r) (m : ℕ) :
    w L * (10^36 * ((r:ℝ)^2+L*r)) ≤ err L T m := by
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (lengths_upper hL ht h) (by norm_num)).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end Nagaoka
