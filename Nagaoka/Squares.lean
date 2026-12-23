module

public import Nagaoka.Rows
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

section
variable {I : Type}

theorem cauchy_sum (s : Finset I) (f : I → ℂ) :
    normSq (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, normSq (f i) := by
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Complex.sq_norm] at hc
  exact (Complex.normSq_eq_norm_sq _).trans_le
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans hc)

theorem cauchy_chain (n : ℕ) (u : ℕ → ℂ) :
    normSq (u n - u 0) ≤ n * ∑ i ∈ range n, normSq (u (i+1) - u i) := by
  have h := cauchy_sum (range n) (fun i => u (i+1) - u i)
  rwa [sum_range_sub,card_range] at h

theorem compare_three (x y z : ℂ) :
    normSq (x-z) ≤ 2 * (normSq (x-y) + normSq (y-z)) := by
  have h := normSq_nonneg ((x-y) - (y-z))
  rw [normSq_sub] at h
  have he := normSq_add (x-y) (y-z)
  rw [sub_add_sub_cancel] at he
  linarith

theorem flip_sq (x y : ℂ) : normSq (x-y) = normSq (y-x) := by rw [← neg_sub,normSq_neg]

theorem young_sq {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    normSq (x+y) ≤ (1+a) * normSq x + (1+a⁻¹) * normSq y := by
  have h := normSq_nonneg ((a:ℂ)*x-y)
  rw [normSq_sub,normSq_mul,normSq_ofReal,mul_assoc (a:ℂ) x,re_ofReal_mul] at h
  rw [normSq_add]
  apply (mul_le_mul_iff_right₀ ha).mp
  have hh := congrArg (· * normSq y) (mul_inv_cancel₀ ha.ne')
  linarith only [h,hh]

variable [Fintype I]

/-- Weighted sums are over starting configurations, with arbitrary nonnegative weights. -/
def ws (W f : I → ℝ) : ℝ := ∑ s, W s * f s

def diff (W : I → ℝ) (f g : I → ℂ) : ℝ := ws W (fun s => normSq (f s - g s))

theorem ws_pos {W f : I → ℝ} (hw : ∀ i, 0 ≤ W i) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ws W f :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

theorem ws_perm {W B : I → ℝ} {f g : I → ℝ} (p : Equiv.Perm I)
    (hw : ∀ i, 0 ≤ W i) (hb : ∀ i, 0 ≤ B i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, 0 < W i → W i ≤ B (p i) ∧ f i ≤ g (p i)) :
    ws W f ≤ ws B g := by
  rw [ws,ws,← Equiv.sum_comp p (fun i => B i * g i)]
  refine sum_le_sum fun i _ => ?_
  rcases (hw i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact mul_nonneg (hb _) (hg _)
  · exact (mul_le_mul_of_nonneg_left (h i hp).2 hp.le).trans
      (mul_le_mul_of_nonneg_right (h i hp).1 (hg _))

theorem diff_symm (W : I → ℝ) (f g : I → ℂ) : diff W f g = diff W g f := by
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (W i * ·) (flip_sq _ _)

theorem diff_tri {W : I → ℝ} (hw : ∀ i, 0 ≤ W i) (f g h : I → ℂ) :
    diff W f h ≤ 2 * (diff W f g + diff W g h) := by
  simp only [diff,ws,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (compare_three (f i) (g i) (h i)) (hw i)).trans_eq (by ring)

theorem diff_chain {W : I → ℝ} {C : ℝ} (hw : ∀ i, 0 ≤ W i)
    (u : ℕ → I → ℂ) (n : ℕ)
    (h : ∀ k < n, diff W (u (k+1)) (u k) ≤ C) :
    diff W (u n) (u 0) ≤ (n:ℝ)^2 * C := by
  calc
    _ ≤ (n:ℝ) * ∑ k ∈ range n, diff W (u (k+1)) (u k) := by
      unfold diff ws
      rw [sum_comm (s := range n),mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cauchy_chain n (fun k => u k i)) (hw i)
    _ ≤ (n:ℝ) * ∑ _ ∈ range n, C :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => h k (mem_range.mp hk)) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]

end

end Nagaoka
