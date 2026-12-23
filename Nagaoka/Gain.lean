module

public import Nagaoka.Residual

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {x y : Site L}

def remWave (L : ℕ) [NeZero L] (e : ℝ) : Wave (Site L) :=
  H (spiral L) - e • spiral L

theorem rem_physical (L : ℕ) [NeZero L] (e : ℝ) : Physical (remWave L e) :=
  (spiral_physical L).H.sub ((spiral_physical L).smul e)

theorem residual_fiber (e : ℝ) (hL : 3 ≤ L) (h : x.2 ≠ y.2) :
    w L * fiberMass (spiral L) (x+east) y ≤ 4 * fiberMass (remWave L e) x y := by
  have hn : x ≠ y := fun h' => h (congrArg Prod.snd h')
  have hm : x + east ∈ occupied x y := by
    rw [mem_occupied]
    refine ⟨?_, fun hh => east_ne (by omega) (add_left_cancel (hh.trans (add_zero x).symm))⟩
    exact fun hh => h (by simpa [east] using congrArg Prod.snd hh)
  let M := (occupied x y).powerset
  have hr : fiberMass (remWave L e) x y = ∑ D ∈ M, normSq (residual e x y D) := by
    rw [fiber_restrict (rem_physical L e)]
    exact sum_congr rfl fun D hd => residual_at e ((legal_iff hn).mpr hd)
  have hh :
      ∑ _ ∈ M, w L * normSq (slater (x+east) y) ≤
      ∑ D ∈ M, 2 * (normSq (residual e x y (toggle (x+east) D)) + normSq (residual e x y D)) := by
    refine sum_le_sum fun D _ => ?_
    rw [← residual_diff e hL h D]
    exact square_sub_bound _ _
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_toggle hm (fun D => normSq (residual e x y D)),
    ← hr,sum_const,nsmul_eq_mul,show M.card = _ from fiber_size hn] at hh
  rw [spiral_mass_at]
  push_cast at hh
  linarith only [hh]

theorem residual_cover (e : ℝ) (hL : 3 ≤ L) (x y : Site L) :
    w L * fiberMass (spiral L) (x+east) y ≤
    4 * (fiberMass (remWave L e) x y + fiberMass (remWave L e) (x+north) y) := by
  by_cases h : x.2 = y.2
  · have hn : (x+north).2 ≠ y.2 := by
      let _ : Fact (1 < L) := ⟨by omega⟩
      change x.2 + 1 ≠ _
      rw [h]
      exact fun he => one_ne_zero (α := ZMod L) (add_left_cancel (he.trans (add_zero _).symm))
    have ht := residual_fiber e hL hn
    have hf : fiberMass (spiral L) (x+north+east) y = fiberMass (spiral L) (x+east) y := by
      simp only [spiral_mass_at,slater,plane_add,plane_north,mul_one]
    rw [hf] at ht
    linarith only [ht,fiberMass_nonneg (remWave L e) x y]
  · linarith only [residual_fiber e hL h, fiberMass_nonneg (remWave L e) (x+north) y]

theorem residual_lower (e : ℝ) (hL : 3 ≤ L) :
    w L * mass (spiral L) ≤ 8 * mass (remWave L e) := by
  rw [mass_sum,mass_sum,mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := sum_le_sum (s := univ) (fun x _ => residual_cover e hL x y)
  rw [← mul_sum,← mul_sum,sum_add_distrib] at h
  have ht (a : Site L) (g : Wave (Site L)) :
      (∑ x, fiberMass g (x+a) y) = ∑ x, fiberMass g x y :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => fiberMass g x y)
  rw [ht,ht] at h
  linarith only [h]

theorem rem_texture (hL : 2 ≤ L) (x y : Site L) :
    ∑ D, remWave L (EF L) x y D * conj (twist D) = 0 := by
  simp only [remWave,Pi.sub_apply,Pi.smul_apply,Complex.real_smul,sub_mul,
    sum_sub_distrib,spiral_H_texture hL,mul_assoc,← mul_sum,spiral_texture]
  rw [show w L - 8 = EF L by linarith only [saturated_energy hL],sub_self]

theorem rem_orthogonal (hL : 2 ≤ L) (x y : Site L) :
    ∑ D, remWave L (EF L) x y D * conj (spiral L x y D) = 0 := by
  rw [texture_contract (rem_physical L _),rem_texture hL,zero_mul]

def improved (L : ℕ) [NeZero L] : Wave (Site L) :=
  spiral L - (1/16:ℝ) • remWave L (EF L)

theorem improved_physical (L : ℕ) [NeZero L] : Physical (improved L) :=
  (spiral_physical L).sub ((rem_physical L _).smul _)

theorem rem_pair (hL : 2 ≤ L) :
    pair (spiral L) (remWave L (EF L)) = 0 := by
  rw [pair_comm,pair_sum]
  simp only [fiberPair,← Complex.re_sum,rem_orthogonal hL,zero_re,sum_const_zero]

theorem improved_norm (hL : 2 ≤ L) :
    mass (improved L) = mass (spiral L) + mass (remWave L (EF L))/256 := by
  rw [improved,mass_sub,mass_smul,pair_smul',rem_pair hL]
  ring

theorem improved_pos (hL : 2 ≤ L) : 0 < mass (improved L) := by
  rw [improved_norm hL]
  exact add_pos_of_pos_of_nonneg (mass_pos.mpr (spiral_ne hL))
    (div_nonneg (mass_nonneg _) (by norm_num))

theorem improved_bound (hL : 3 ≤ L) :
    kinetic (improved L) ≤ (1-1/128) * w L * mass (improved L) := by
  have h2 : 2 ≤ L := by omega
  have he : pair (H (spiral L)) (remWave L (EF L)) = mass (remWave L (EF L)) := by
    have hx := pair_self (remWave L (EF L))
    conv_lhs at hx => lhs; rw [remWave]
    rwa [pair_sub,pair_smul,rem_pair h2,mul_zero,sub_zero] at hx
  have hb := (energy_bounds (rem_physical L (EF L))).2
  have hn := mul_nonneg (w_nonneg L) (mass_nonneg (remWave L (EF L)))
  rw [dirichlet (improved_physical L),improved_norm h2,improved,
    energy_sub (spiral_physical L) ((rem_physical L _).smul _),energy_smul,
    pair_smul',he,spiral_energy h2]
  linarith only [hb,hn,residual_lower (EF L) hL]

theorem strict_gain (hL : 3 ≤ L) : E₀ L + 8 ≤ (1 - 1/128) * w L := by
  have ht := improved_bound hL
  rw [dirichlet (improved_physical L)] at ht
  apply le_of_mul_le_mul_right _ (improved_pos (show 2 ≤ L by omega))
  linarith only [ht,variational (improved_physical L)]

theorem total_gain (hL : 3 ≤ L) :
    1/8 ≤ (EF L - E₀ L) * (L:ℝ)^2 ∧ (EF L - E₀ L) * (L:ℝ)^2 ≤ 64 := by
  have hl : 2 ≤ L := by omega
  have he := saturated_energy hl
  obtain ⟨ha,hb⟩ := w_bounds hl
  have h1 : w L / 128 ≤ EF L - E₀ L := by linarith [strict_gain hL]
  have h2 : EF L - E₀ L ≤ w L := by linarith [(ground_bounds hl).1]
  constructor
  · exact (show 1/8 ≤ w L / 128 * (L:ℝ)^2 by linarith only [ha]).trans
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  · exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans hb

end Nagaoka
