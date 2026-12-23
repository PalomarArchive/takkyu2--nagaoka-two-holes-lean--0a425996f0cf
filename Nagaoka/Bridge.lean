module

public import Nagaoka.Gain

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L]

theorem gauge_raise (r : OrderingOf (Site L)) (F : Wave (Site L)) :
    ordered r (raise F) = raise (ordered r F) := by
  funext x y D
  simp only [ordered,raise,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem gauge_lower (r : OrderingOf (Site L)) (F : Wave (Site L)) :
    ordered r (lower F) = lower (ordered r F) := by
  funext x y D
  by_cases h : Legal x y D
  · simp only [ordered, lower_apply _ h, mul_sum, sum_div]
  · simp [ordered,lower,restrict,h]

theorem gauge_casimir (r : OrderingOf (Site L)) (F : Wave (Site L)) :
    ordered r (casimir F) = casimir (ordered r F) := by
  funext x y D
  conv_rhs => rw [casimir]
  rw [← gauge_raise,← gauge_lower]
  simp only [ordered,casimir,Complex.real_smul]
  ring

theorem gauge_electron (r : OrderingOf (Site L)) (hL : 2 ≤ L)
    {F : Wave (Site L)} (hF : Electron F) : Electron (electronH r F) := by
  have ht := unordered_electron r (ordered_physical r hF).H
  rwa [← gauge_intertwines r hL hF,unordered_inv] at ht

theorem gauge_spin (r : OrderingOf (Site L)) (F : Wave (Site L)) (S : ℝ) :
    Spin S (ordered r F) ↔ Spin S F := by
  have hi : Function.Injective (ordered r) := Function.LeftInverse.injective (unordered_inv r)
  have hs (a : ℝ) : ordered r (a • F) = a • ordered r F := by
    funext x y D
    simp only [ordered,Pi.smul_apply,Complex.real_smul]
    ring
  unfold Spin
  rw [← gauge_casimir,← hs,hi.eq_iff]

omit [NeZero L] in
theorem four_distinct (hL : 4 ≤ L) :
    ({east, -east, north, -north} : Finset (Site L)).card = 4 ∧
    (0 : Site L) ∉ ({east, -east, north, -north} : Finset (Site L)) := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  have ht : (1 : ZMod L) ≠ -1 := by
    intro he
    apply east_opp (show 3 ≤ L by omega)
    exact Prod.ext he (show (0 : ZMod L) = -0 by simp)
  simp [east,north,Prod.ext_iff,ht]

theorem ground_nonzero (hL : 3 ≤ L) : E₀ L < 0 := by
  linarith [strict_gain hL,w_le_four L]

theorem ground_has_sector {S : ℝ} (hL : 3 ≤ L) (hs : ES L S = E₀ L) :
    (sector (Site L) S).Nonempty := by
  by_contra hn
  have h0 := Set.not_nonempty_iff_eq_empty.mp hn
  have h : ES L S = 0 := by simp [ES,h0]
  exact (ground_nonzero hL).ne (hs.symm.trans h)

theorem ground_top {S : ℝ} (hL : 3 ≤ L) (hS : 0 ≤ S) (hs : ES L S = E₀ L) :
    ∃ (m : ℕ) (f : Wave (Site L)), Physical f ∧ f ≠ 0 ∧ H f = E₀ L • f ∧ Weight m f ∧
      raise f = 0 ∧ sMax L - S = m := by
  obtain ⟨g,hg,he⟩ := ES_eigen (ground_has_sector hL hs)
  rw [hs] at he
  exact top_of_spin hg.1.1 (unit_ne hg.1) he hS hg.2

end Nagaoka
