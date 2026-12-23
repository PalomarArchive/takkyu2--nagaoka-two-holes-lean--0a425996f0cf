module

public import Nagaoka.Spiral

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {x y : Site L} {D : Finset (Site L)}
variable {X : Type} [Fintype X]

def fiberMass (g : Wave X) (x y : X) : ℝ := ∑ D, normSq (g x y D)

def fiberPair (f g : Wave X) (x y : X) : ℝ := ∑ D, (f x y D * conj (g x y D)).re

theorem mass_sum (g : Wave X) : mass g = ∑ y, ∑ x, fiberMass g x y := by
  rw [mass,sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pair_sum (f g : Wave X) : pair f g = ∑ y, ∑ x, fiberPair f g x y := by
  rw [pair,sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem fiberMass_nonneg (g : Wave X) (x y : X) : 0 ≤ fiberMass g x y :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem fiber_restrict {g : Wave X} [DecidableEq X] (hp : Physical g) (x y : X) :
    fiberMass g x y = ∑ D ∈ (occupied x y).powerset, normSq (g x y D) := by
  symm
  refine sum_subset (subset_univ _) fun D _ hd => ?_
  rw [hp.2 _ _ _ (fun h => hd (mem_powerset.mpr h.subset)),map_zero]

theorem fiber_size (h : x ≠ y) :
    (occupied x y).powerset.card = 2 ^ (L^2 - 2) := by
  have hl : Legal x y ∅ := ⟨h,notMem_empty _,notMem_empty _⟩
  have hc := hl.card
  rw [Fintype.card_prod,ZMod.card,← sq] at hc
  rw [card_powerset,← hc,Nat.add_sub_cancel]

theorem spiral_at (hl : Legal x y D) : spiral L x y D = slater x y * twist D := by
  simp [spiral,hl]

theorem spiral_mass_at (x y : Site L) :
    fiberMass (spiral L) x y = (2 : ℝ)^(L^2-2) * normSq (slater x y) := by
  by_cases h : x = y
  · subst y
    simp [fiberMass,(spiral_physical L).collision,slater]
  rw [fiber_restrict (spiral_physical L)]
  have he (D : Finset (Site L)) (hd : D ∈ (occupied x y).powerset) :
      normSq (spiral L x y D) = normSq (slater x y) := by
    rw [spiral_at ((legal_iff h).mpr hd),normSq_mul,twist_norm,mul_one]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,fiber_size h]
  push_cast
  rfl

theorem texture_contract {g : Wave (Site L)} (hp : Physical g) (x y : Site L) :
    ∑ D, g x y D * conj (spiral L x y D) =
      (∑ D, g x y D * conj (twist D)) * conj (slater x y) := by
  rw [sum_mul]
  refine sum_congr rfl fun D _ => ?_
  by_cases hl : Legal x y D
  · rw [spiral_at hl,map_mul,mul_comm (conj (slater x y)),mul_assoc]
  · rw [hp.2 _ _ _ hl,zero_mul,zero_mul,zero_mul]

theorem spiral_texture (x y : Site L) :
    ∑ D, spiral L x y D * conj (twist D) =
      (2 : ℂ)^(L^2 - 2) * slater x y := by
  by_cases h : x = y
  · subst y
    simp [(spiral_physical L).collision,slater]
  have he : ∑ D, spiral L x y D * conj (twist D) =
      ∑ _ ∈ (occupied x y).powerset, slater x y := by
    symm
    refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
    · intro D hd
      have hi := (mem_sdiff.mp hd).2
      rw [(spiral_physical L).2 x y D (fun hl => hi ((legal_iff h).mp hl)),zero_mul]
    · intro D hd
      rw [spiral_at ((legal_iff h).mpr hd),mul_assoc,mul_conj,twist_norm,ofReal_one,mul_one]
  rw [he,sum_const,nsmul_eq_mul,fiber_size h]
  push_cast
  rfl

theorem spiral_H_texture (hL : 2 ≤ L) (x y : Site L) :
    ∑ D, H (spiral L) x y D * conj (twist D) =
    ((w L - 8 : ℝ) : ℂ) * ((2 : ℂ)^(L^2 - 2) * slater x y) := by
  by_cases h : x = y
  · subst y
    simp [(spiral_physical L).H.collision,slater]
  have he : ∑ D, H (spiral L) x y D * conj (twist D) =
      ∑ D ∈ (occupied x y).powerset, (localSum y x D - localSum x y D) := by
    symm
    refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
    · intro D hd
      have hi := (mem_sdiff.mp hd).2
      rw [(spiral_physical L).H.2 x y D (fun hl => hi ((legal_iff h).mp hl)),zero_mul]
    · intro D hd
      rw [spiral_H ((legal_iff h).mpr hd),mul_assoc,mul_conj,twist_norm,ofReal_one,mul_one]
  have ho : occupied x y = occupied y x := by ext; simp [and_comm]
  have hy := mean_local hL y x
  rw [← ho, slater_swap x y] at hy
  rw [he,sum_sub_distrib,hy,mean_local hL,fiber_size h]
  push_cast
  ring

theorem spiral_complex_at (hL : 2 ≤ L) (x y : Site L) :
    ∑ D, H (spiral L) x y D * conj (spiral L x y D) =
    (((w L - 8) * fiberMass (spiral L) x y : ℝ) : ℂ) := by
  rw [texture_contract (spiral_physical L).H,spiral_H_texture hL,
    mul_assoc,mul_assoc,mul_conj,spiral_mass_at]
  push_cast
  ring

theorem spiral_pair_at (hL : 2 ≤ L) (x y : Site L) :
    fiberPair (H (spiral L)) (spiral L) x y =
    (w L - 8) * fiberMass (spiral L) x y := by
  rw [fiberPair,← Complex.re_sum,spiral_complex_at hL,ofReal_re]

theorem spiral_norm (hL : 2 ≤ L) :
    mass (spiral L) = (2:ℝ)^(L^2-2) * (2 * (L:ℝ)^4) := by
  have : Fact (1 < L) := ⟨hL⟩
  have hc : ∑ k : ZMod L, ZMod.stdAddChar k = 0 := by
    simpa using char_orth (1:ZMod L)
  have he : ∑ x : Site L, plane x = 0 := by
    rw [← sum_grid false]
    simp only [grid_false,plane,hc,sum_const_zero]
  have h (y : Site L) : ∑ x, normSq (slater x y) = 2 * (L:ℝ)^2 := by
    have hv : ∑ x : Site L, (plane x * conj (plane y)).re = 0 := by
      rw [← Complex.re_sum,← sum_mul,he,zero_mul,zero_re]
    simp only [slater,normSq_sub,plane_norm,sum_sub_distrib,← mul_sum,hv,sum_const,
      card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
    ring
  rw [mass_sum]
  simp only [spiral_mass_at,← mul_sum,h,sum_const,card_univ,Fintype.card_prod,ZMod.card,
    nsmul_eq_mul,Nat.cast_mul]
  ring

theorem spiral_energy (hL : 2 ≤ L) :
    energy (spiral L) = (w L - 8) * mass (spiral L) := by
  simp only [energy, pair_sum, spiral_pair_at hL, mass_sum, mul_sum]

end Nagaoka
