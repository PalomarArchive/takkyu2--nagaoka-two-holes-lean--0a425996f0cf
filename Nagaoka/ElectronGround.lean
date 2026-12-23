module

public import Nagaoka.Drop

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] (ρ : OrderingOf (Site L))

theorem ordered_pair (F G : Wave (Site L)) :
    pair (ordered ρ F) (ordered ρ G) = pair F G / 2 := by
  have he : ordered ρ (F+G) = ordered ρ F + ordered ρ G := by
    funext x y D
    simp only [ordered,Pi.add_apply,mul_add,add_div]
  have h := ordered_mass ρ (F+G)
  rw [he,mass_add,ordered_mass,ordered_mass,mass_add] at h
  linarith only [h]

theorem ordered_linear (F : Wave (Site L)) (e : ℝ) : ordered ρ (e • F) = e • ordered ρ F := by
  funext x y D
  simp only [ordered,Pi.smul_apply,Complex.real_smul]
  ring

theorem eigen_iff (hL : 2 ≤ L) {F : Wave (Site L)} (hf : Electron F) (e : ℝ) :
    electronH ρ F = e • F ↔ H (ordered ρ F) = e • ordered ρ F := by
  have hin : Function.Injective (ordered ρ) := Function.LeftInverse.injective (unordered_inv ρ)
  rw [← gauge_intertwines ρ hL hf,← ordered_linear,hin.eq_iff]

theorem electron_unit (g : Wave (Site L)) (hg : g ∈ units (Site L)) :
    Electron (unordered ρ g) ∧ mass (unordered ρ g) = 2 := by
  refine ⟨unordered_electron ρ hg.1,?_⟩
  have h := ordered_mass ρ (unordered ρ g)
  rw [ordered_inv,hg.2] at h
  linarith only [h]

theorem electron_ranges (hL : 2 ≤ L) :
    (fun F => pair (electronH ρ F) F / 2) '' {F | Electron F ∧ mass F = 2} =
      energy '' units (Site L) ∧
    ∀ S : ℝ, (fun F => pair (electronH ρ F) F / 2) ''
      {F | (Electron F ∧ mass F = 2) ∧ Spin S F} = energy '' sector (Site L) S := by
  have hu {F : Wave (Site L)} (h : Electron F ∧ mass F = 2) : ordered ρ F ∈ units (Site L) :=
    ⟨ordered_physical ρ h.1, by rw [ordered_mass,h.2]; norm_num⟩
  have he {F : Wave (Site L)} (h : Electron F) :
      energy (ordered ρ F) = pair (electronH ρ F) F / 2 := by
    rw [energy,← gauge_intertwines ρ hL h,ordered_pair]
  have ht (g) (hg : g ∈ units (Site L)) :
      pair (electronH ρ (unordered ρ g)) (unordered ρ g) / 2 = energy g := by
    rw [← he (electron_unit ρ g hg).1,ordered_inv]
  constructor
  · ext E
    constructor
    · rintro ⟨F,hF,rfl⟩
      exact ⟨_,hu hF,he hF.1⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_,electron_unit ρ g hg,ht g hg⟩
  intro S
  ext E
  constructor
  · rintro ⟨F,⟨hF,hs⟩,rfl⟩
    exact ⟨_,⟨hu hF,(gauge_spin ρ _ S).mpr hs⟩,he hF.1⟩
  · rintro ⟨g,⟨hg,hs⟩,rfl⟩
    refine ⟨_,⟨electron_unit ρ g hg,(gauge_spin ρ _ S).mp ?_⟩,ht g hg⟩
    rwa [ordered_inv]

theorem electron_ground (hL : 2 ≤ L) :
    ∃ F, Electron F ∧ mass F = 2 ∧ electronH ρ F = E₀ L • F := by
  obtain ⟨g,hg,he⟩ := ground_exists hL
  obtain ⟨hf,hm⟩ := electron_unit ρ g hg
  exact ⟨_,hf,hm,(eigen_iff ρ hL hf _).mpr (by rwa [ordered_inv])⟩

theorem electron_drop (hL : 4 ≤ L) (hl : 10^50 ≤ L) (F : Wave (Site L))
    (hf : Electron F) (hn : F ≠ 0) (he : electronH ρ F = E₀ L • F) (S : ℝ) (hs : Spin S F) :
    1/10^120 * (L:ℝ)^2 ≤ sMax L - S := by
  have hne : ordered ρ F ≠ 0 := by
    intro h
    have hm := ordered_mass ρ F
    rw [h,mass_zero] at hm
    exact hn (mass_eq_zero.mp (by linarith only [hm]))
  exact ground_spin hL hl (ordered_physical ρ hf) hne
    ((eigen_iff ρ (by omega) hf _).mp he) ((gauge_spin ρ F S).mpr hs)

end Nagaoka
