module

public import Nagaoka.Fermion
public import Nagaoka.Compact

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X]

def normalized (g : Wave X) : Wave X := (Real.sqrt (mass g))⁻¹ • g

theorem normalized_unit {g : Wave X} (hg : Physical g) (hne : g ≠ 0) :
    normalized g ∈ units X := by
  refine ⟨hg.smul _, ?_⟩
  rw [normalized, mass_smul, inv_pow, Real.sq_sqrt (mass_nonneg g),
    inv_mul_cancel₀ (mass_pos.mpr hne).ne']

theorem unit_ne {g : Wave X} (hg : g ∈ units X) : g ≠ 0 :=
  mass_pos.mp (zero_lt_one.trans_eq hg.2.symm)

variable {L : ℕ} [NeZero L] {f g : Wave (Site L)}

/-- A state supported on two prescribed vacancies, with all spins up. -/
def basic (L : ℕ) : Wave (Site L) := fun x y D =>
  (if x = 0 ∧ y = east ∧ D = ∅ then 1 else 0) -
  (if y = 0 ∧ x = east ∧ D = ∅ then 1 else 0)

omit [NeZero L] in
theorem basic_physical (hL : 2 ≤ L) : Physical (basic L) := by
  constructor
  · intro x y D
    rw [basic, basic, neg_sub]
  · intro x y D h
    have h1 : ¬ (x = 0 ∧ y = east ∧ D = ∅) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact h ⟨(east_ne hL).symm, notMem_empty _, notMem_empty _⟩
    have h2 : ¬ (y = 0 ∧ x = east ∧ D = ∅) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact h ⟨east_ne hL,notMem_empty _,notMem_empty _⟩
    simp [basic,h1,h2]

omit [NeZero L] in
theorem basic_ne (hL : 2 ≤ L) : basic L ≠ 0 := by
  intro h
  have he := congrFun (congrFun (congrFun h 0) east) ∅
  simp [basic, east_ne hL] at he

theorem units_nonempty (hL : 2 ≤ L) : (units (Site L)).Nonempty :=
  ⟨_,normalized_unit (basic_physical hL) (basic_ne hL)⟩

theorem ground_attained (hL : 2 ≤ L) :
    ∃ g ∈ units (Site L), energy g = E₀ L := by
  obtain ⟨g,hg,he,_⟩ := minimum compact_units (units_nonempty hL)
  exact ⟨g,hg,he⟩

theorem ground_bounds (hL : 2 ≤ L) : -8 ≤ E₀ L ∧ E₀ L ≤ 8 := by
  obtain ⟨g,hg,he⟩ := ground_attained hL
  simpa only [hg.2, mul_one, he] using energy_bounds hg.1

theorem variational_unit (hg : g ∈ units (Site L)) : E₀ L ≤ energy g := by
  obtain ⟨f,_,he,hm⟩ := minimum compact_units ⟨g,hg⟩
  exact he.symm.trans_le (hm g hg)

theorem variational (hg : Physical g) : E₀ L * mass g ≤ energy g := by
  by_cases hz : g = 0
  · subst g; simp [energy, pair]
  have hu := variational_unit (normalized_unit hg hz)
  rw [normalized, energy_smul, inv_pow, Real.sq_sqrt (mass_nonneg _),
    ← div_eq_inv_mul] at hu
  exact (le_div_iff₀ (mass_pos.mpr hz)).mp hu

/-- One variational step. It also proves that every minimizer is an
eigenvector, and allows a lower bound on just part of the residual. -/
theorem descent (hL : 2 ≤ L) (hg : Physical g) :
    mass (H g - E₀ L • g) ≤ 16 * (energy g - E₀ L * mass g) := by
  let f := H g - E₀ L • g
  have hf : Physical f := hg.H.sub (hg.smul _)
  have hb := (energy_bounds hf).2
  have hh := mul_le_mul_of_nonneg_right (ground_bounds hL).1 (mass_nonneg f)
  have h := variational (hg.sub (hf.smul (1/16)))
  rw [energy_sub hg (hf.smul _), mass_sub, mass_smul, energy_smul,
    pair_smul', pair_smul'] at h
  have he : pair (H g) f - E₀ L * pair g f = mass f := by
    rw [← pair_smul, ← pair_sub]
    exact pair_self f
  change mass f ≤ _
  linarith only [h,hb,hh,he]

theorem minimizer_eigen (hL : 2 ≤ L) (hg : g ∈ units (Site L)) (he : energy g = E₀ L) :
    H g = E₀ L • g := by
  have h := descent hL hg.1
  rw [he, hg.2, mul_one, sub_self, mul_zero] at h
  exact sub_eq_zero.mp (mass_eq_zero.mp (le_antisymm h (mass_nonneg _)))

theorem energy_of_eigen {e : ℝ} (he : H g = e • g) : energy g = e * mass g := by
  rw [energy, he, pair_smul, pair_self]

theorem ground_exists (hL : 2 ≤ L) :
    ∃ g ∈ units (Site L), H g = E₀ L • g := by
  obtain ⟨g,hg,he⟩ := ground_attained hL
  exact ⟨g,hg,minimizer_eigen hL hg he⟩

theorem sector_attained {S : ℝ} (hn : (sector (Site L) S).Nonempty) :
    ∃ g ∈ sector (Site L) S, energy g = ES L S := by
  obtain ⟨g,hg,he,_⟩ := minimum (compact_sector S) hn
  exact ⟨g,hg,he⟩

theorem sector_variational {S : ℝ} (hg : g ∈ sector (Site L) S) : ES L S ≤ energy g := by
  obtain ⟨f,_,he,hm⟩ := minimum (compact_sector S) ⟨g,hg⟩
  exact he.symm.trans_le (hm g hg)

end Nagaoka
