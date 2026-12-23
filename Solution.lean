module

public import Nagaoka.ElectronGround

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

/-- A normalized physical state puts at most one hole in the zero mode. -/
theorem zero_mode (L : ℕ) [NeZero L] (g : Wave (Site L))
    (hg : Physical g) (hu : mass g = 1) : mass (p₁ g) + mass (p₂ g) ≤ 1 := by
  exact (zero_mode_bound g hg).trans_eq hu

/-- The electron representation, counting and signs for any order of the sites. -/
theorem microscopic_model (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    Fintype.card (Site L) = L^2 ∧
    ({east, -east, north, -north} : Finset (Site L)).card = 4 ∧
    (0 : Site L) ∉ ({east, -east, north, -north} : Finset (Site L)) ∧
    ∀ ρ : OrderingOf (Site L),
      (∀ F, Electron F → Physical (ordered ρ F) ∧ unordered ρ (ordered ρ F) = F ∧
        mass (ordered ρ F) = mass F / 2 ∧ Electron (electronH ρ F) ∧
        ordered ρ (electronH ρ F) = H (ordered ρ F) ∧
        ∀ S, Spin S (ordered ρ F) ↔ Spin S F) ∧
      (∀ g, Physical g → Electron (unordered ρ g) ∧ ordered ρ (unordered ρ g) = g) := by
  have h2 : 2 ≤ L := by omega
  exact ⟨by simp [Site,sq], (four_distinct hL).1, (four_distinct hL).2, fun r =>
    ⟨fun F hF => ⟨ordered_physical r hF, unordered_inv r F, ordered_mass r F,
      gauge_electron r h2 hF, gauge_intertwines r h2 hF, gauge_spin r F⟩,
     fun g hg => ⟨unordered_electron r hg, ordered_inv r g⟩⟩⟩

/-- Attainment, symmetry, the shifted quadratic form and actual ground sectors. -/
theorem finite_spectrum (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    (∀ g : Wave (Site L), Physical g →
      Physical (H g) ∧ (∀ f, Physical f → pair (H g) f = pair g (H f)) ∧
      kinetic g = energy g + 8 * mass g ∧ 0 ≤ kinetic g ∧ kinetic g ≤ 16 * mass g) ∧
    (∃ g ∈ units (Site L), H g = E₀ L • g) ∧
    (∃ S : ℝ, 0 ≤ S ∧ (sector (Site L) S).Nonempty ∧ ES L S = E₀ L) ∧
    (sector (Site L) (sMax L)).Nonempty ∧
    (∀ S, (sector (Site L) S).Nonempty →
      ∃ g ∈ sector (Site L) S, H g = ES L S • g) := by
  have h2 : 2 ≤ L := by omega
  exact ⟨fun g hg => ⟨hg.H, fun _ hf => adj_H hg hf, dirichlet hg, kinetic_bounds g⟩,
    ground_exists h2, ground_sector h2, saturated_nonempty h2, fun _ h => ES_eigen h⟩

/-- The representative is obtained by projecting the given eigenstate and raising it. -/
theorem highest_weight (L : ℕ) [NeZero L] (g : Wave (Site L)) (E : ℝ)
    (hp : Physical g) (hn : g ≠ 0) (he : H g = E • g) :
    ∃ i j m : ℕ, j + m = i ∧
      let f := raise^[j] (block i g)
      Physical f ∧ f ≠ 0 ∧ H f = E • f ∧ Weight m f ∧ raise f = 0 ∧
        0 ≤ sMax L - m ∧ Spin (sMax L - m) f ∧
        ∀ S : ℝ, 0 ≤ S → Spin S g → S = sMax L - m := by
  exact top_representative hp hn he

/-- The bare spiral has the saturated energy. An orthogonal correction lowers it. -/
theorem spiral_correction (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    let χ := fun x : Site L => ZMod.stdAddChar x.1
    let ψ : Wave (Site L) := fun x y D =>
      if Legal x y D then (χ x - χ y) * ∏ t ∈ D, χ t else 0
    let R := H ψ - EF L • ψ
    let Φ := ψ - (1/16:ℝ) • R
    let wL := 4 * Real.sin (Real.pi / L)^2
    Physical ψ ∧ mass ψ = (2:ℝ)^(L^2-2) * (2 * (L:ℝ)^4) ∧
    energy ψ = EF L * mass ψ ∧
    (∀ x y, ∑ D, R x y D * conj (∏ t ∈ D, χ t) = 0) ∧
    (∀ x y, ∑ D, R x y D * conj (ψ x y D) = 0) ∧
    wL * mass ψ ≤ 8 * mass R ∧
    Physical Φ ∧ 0 < mass Φ ∧ mass Φ = mass ψ + mass R / 256 ∧
    kinetic Φ ≤ (1-1/128) * wL * mass Φ := by
  have h2 : 2 ≤ L := by omega
  have h3 : 3 ≤ L := by omega
  have he : energy (spiral L) = EF L * mass (spiral L) := by
    rw [spiral_energy h2,show w L - 8 = EF L by linarith only [saturated_energy h2]]
  exact ⟨spiral_physical L,spiral_norm h2,he,rem_texture h2,rem_orthogonal h2,residual_lower (EF L) h3,
    improved_physical L,improved_pos h2,improved_norm h2,improved_bound h3⟩

/-- Total energies in hopping units. The difference goes to zero as L⁻². -/
theorem energy_window (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    EF L + 8 = 4 * Real.sin (Real.pi / L)^2 ∧
    0 ≤ E₀ L + 8 ∧ E₀ L + 8 ≤ (1 - 1/128) * (EF L + 8) ∧
    1/8 ≤ (EF L - E₀ L) * (L:ℝ)^2 ∧ (EF L - E₀ L) * (L:ℝ)^2 ≤ 64 := by
  have h2 : 2 ≤ L := by omega
  have h3 : 3 ≤ L := by omega
  refine ⟨saturated_energy h2, by linarith [(ground_bounds h2).1], ?_, total_gain h3⟩
  rw [saturated_energy h2]
  exact strict_gain h3

/-- Both full and fixed-spin Rayleigh sets are the ones for projected electron hopping. -/
theorem electron_spectrum (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ρ : OrderingOf (Site L)) :
    (∃ F, Electron F ∧ mass F = 2 ∧ electronH ρ F = E₀ L • F) ∧
    (fun F => pair (electronH ρ F) F / 2) '' {F | Electron F ∧ mass F = 2} =
      energy '' units (Site L) ∧
    ∀ S : ℝ, (fun F => pair (electronH ρ F) F / 2) ''
      {F | (Electron F ∧ mass F = 2) ∧ Spin S F} = energy '' sector (Site L) S := by
  have h : 2 ≤ L := by omega
  exact ⟨electron_ground ρ h,electron_ranges ρ h⟩

/-- Uniform sharp lower bound at vanishing density of down spins. -/
theorem sharp_pauli (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L →
      ∀ m : ℕ, (m:ℝ) ≤ δ * (L:ℝ)^2 → ∀ g : Wave (Site L),
        Physical g → Weight m g →
          (1-ε) * (4 * Real.sin (Real.pi / L)^2) * mass g ≤ kinetic g := by
  exact pauli_limit ε hε

/-- Explicit bounds for every ground sector and each ground vector of definite spin. -/
theorem all_ground_spins (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hl : 10^50 ≤ L) :
    (∀ S : ℝ, ES L S = E₀ L → 1/10^120 * (L:ℝ)^2 ≤ sMax L - S) ∧
    (∀ g : Wave (Site L), Physical g → g ≠ 0 → H g = E₀ L • g →
      (∀ m : ℕ, Weight m g → 1/10^120 * (L:ℝ)^2 < (m:ℝ)) ∧
      ∀ S : ℝ, Spin S g → 1/10^120 * (L:ℝ)^2 ≤ sMax L - S) ∧
    ∀ (ρ : OrderingOf (Site L)) (F : Wave (Site L)),
      Electron F → F ≠ 0 → electronH ρ F = E₀ L • F →
      ∀ S : ℝ, Spin S F → 1/10^120 * (L:ℝ)^2 ≤ sMax L - S := by
  exact ⟨fun _ => sector_drop hL hl,fun _ hp hn he =>
    ⟨fun _ => ground_weight (by omega) hl hp hn he,fun _ => ground_spin hL hl hp hn he⟩,
    fun ρ => electron_drop ρ hL hl⟩

/-- Two holes on the even square torus. The gain concerns total energy.
The constants are chosen before the box and before any choice of ground multiplet. -/
theorem macroscopic_spin_drop :
    ∃ c c₁ c₂ : ℝ, 0 < c ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L → Even L →
      c₁ / (L:ℝ)^2 ≤ EF L - E₀ L ∧ EF L - E₀ L ≤ c₂ / (L:ℝ)^2 ∧
      (∃ S : ℝ, 0 ≤ S ∧ (sector (Site L) S).Nonempty ∧ ES L S = E₀ L) ∧
      ∀ S : ℝ, ES L S = E₀ L → c * (L:ℝ)^2 ≤ sMax L - S := by
  refine ⟨1/10^120,1/8,64,by positivity,by norm_num,by norm_num,10^50,by norm_num,?_⟩
  intro L _ hl _
  have hL : 4 ≤ L := (show 4 ≤ (10:ℕ)^50 by norm_num).trans hl
  have h2 : 2 ≤ L := by omega
  have hp : 0 < (L:ℝ)^2 := by have := NeZero.pos L; positivity
  obtain ⟨h₁,h₂⟩ := total_gain (show 3 ≤ L by omega)
  exact ⟨(div_le_iff₀ hp).mpr h₁,(le_div_iff₀ hp).mpr h₂,ground_sector h2,
    (all_ground_spins L hL hl).1⟩

end Nagaoka
