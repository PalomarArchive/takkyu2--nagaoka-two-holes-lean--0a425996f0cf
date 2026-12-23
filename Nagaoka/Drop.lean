module

public import Nagaoka.Bridge
public import Nagaoka.Dilute

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L m : ℕ} [NeZero L] {g : Wave (Site L)} {S : ℝ}

theorem explicit_pauli (hl : 10^50 ≤ L) (hp : Physical g) (hw : Weight m g)
    (hm : (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2) : (1-1/256)*w L*mass g ≤ kinetic g := by
  have ht : 32 ≤ (10:ℕ)^50 := by norm_num
  have ha : (0:ℝ) < 1/512 := by norm_num
  have hs : 12*(1+((1:ℝ)/512)⁻¹)*10^40 ≤ 1/512*(((10:ℕ)^50:ℕ):ℝ) := by norm_num
  have hc : (1:ℝ)/10^120 ≤ cutoff (1/512) (10^50) := by norm_num [cutoff]
  have he := dilute_bound ha ht hl hs hp hw (hm.trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
  rwa [show (1:ℝ)-2*(1/512) = 1-1/256 by norm_num] at he

theorem ground_weight (hL : 3 ≤ L) (hl : 10^50 ≤ L)
    (hp : Physical g) (hn : g ≠ 0) (he : H g = E₀ L • g) (hw : Weight m g) :
    1/10^120 * (L:ℝ)^2 < (m:ℝ) := by
  by_contra! hm
  have hb := explicit_pauli hl hp hw hm
  rw [dirichlet hp,energy,he,pair_smul,pair_self] at hb
  have h1 := mul_le_mul_of_nonneg_right (strict_gain hL) (mass_nonneg g)
  have h2 := mul_pos (w_pos (show 2 ≤ L by omega)) (mass_pos.mpr hn)
  linarith only [hb,h1,h2]

theorem ground_spin (hL : 4 ≤ L) (hl : 10^50 ≤ L)
    (hp : Physical g) (hn : g ≠ 0) (he : H g = E₀ L • g) (hS : Spin S g) :
    1/10^120 * (L:ℝ)^2 ≤ sMax L - S := by
  by_cases hs : 0 ≤ S
  · obtain ⟨m,f,hf,hfn,hfe,hw,_,hm⟩ := top_of_spin hp hn he hs hS
    rw [hm]
    exact (ground_weight (by omega) hl hf hfn hfe hw).le
  have hh : (4:ℝ) ≤ L := by exact_mod_cast hL
  have he' : (1:ℝ)/10^120 ≤ 1/4 := by norm_num
  unfold sMax
  linarith only [hs,pow_le_pow_left₀ (by norm_num) hh 2,mul_le_mul_of_nonneg_right he' (sq_nonneg (L:ℝ))]

theorem sector_drop (hL : 4 ≤ L) (hl : 10^50 ≤ L) (hs : ES L S = E₀ L) :
    1/10^120 * (L:ℝ)^2 ≤ sMax L - S := by
  obtain ⟨f,hf,he⟩ := ES_eigen (ground_has_sector (by omega) hs)
  rw [hs] at he
  exact ground_spin hL hl hf.1.1 (unit_ne hf.1) he hf.2

end Nagaoka
