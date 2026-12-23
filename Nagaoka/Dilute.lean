module

public import Nagaoka.Pauli

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L T m : ℕ} {a : ℝ}

/-- Choose the geometric scale before the density and before selecting a state. -/
theorem choose_scale (ha : 0 < a) :
    ∃ T : ℕ, 32 ≤ T ∧ 12*(1+a⁻¹)*(10:ℝ)^40 ≤ a*T := by
  obtain ⟨T,hT⟩ := exists_nat_gt (max (32:ℝ) (12*(1+a⁻¹)*10^40 / a))
  have ht := (max_lt_iff.mp hT)
  exact ⟨T,by exact_mod_cast ht.1.le, (div_le_iff₀' ha).mp ht.2.le⟩

def cutoff (a : ℝ) (T : ℕ) := a / (48*10^10*(1+a⁻¹)*(T:ℝ)^2)

theorem cutoff_pos (ha : 0 < a) (ht : 32 ≤ T) : 0 < cutoff a T := by
  have hp : 0 < T := by omega
  unfold cutoff
  positivity

theorem dilute_error (ha : 0 < a) (ht : 32 ≤ T)
    (hs : 12*(1+a⁻¹)*(10:ℝ)^40 ≤ a*T) (hl : 0 < L)
    (hm : (m:ℝ) ≤ cutoff a T * (L:ℝ)^2) :
    6 * ((1+a⁻¹)*err L T m) ≤ a := by
  have hp : 0 < T := by omega
  have h1 : 12*(1+a⁻¹)*((10:ℝ)^40/T) ≤ a := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr hs
  have h2 : (48*10^10*(1+a⁻¹)*(T:ℝ)^2)*((m:ℝ)/(L:ℝ)^2) ≤ a :=
    (le_div_iff₀' (by positivity)).mp ((div_le_iff₀ (by positivity)).mpr hm)
  unfold err
  linarith only [h1,h2]

variable [NeZero L] {g : Wave (Site L)}

theorem dilute_bound (ha : 0 < a) (ht : 32 ≤ T) (hl : T ≤ L)
    (hs : 12*(1+a⁻¹)*(10:ℝ)^40 ≤ a*T)
    (hp : Physical g) (hw : Weight m g) (hm : (m:ℝ) ≤ cutoff a T * (L:ℝ)^2) :
    (1-2*a) * w L * mass g ≤ kinetic g := by
  have h0 := mul_nonneg (w_nonneg L) (mass_nonneg g)
  rcases le_total (kinetic g) (w L * mass g) with he|he
  · have he' : 0 ≤ (1+a⁻¹)*err L T m :=
      mul_nonneg (by positivity) (err_nonneg _ _ _)
    have hm' := mul_le_mul_of_nonneg_right (dilute_error ha ht hs (NeZero.pos L) hm) h0
    linarith only [quantitative_pauli ht hl ha hp hw,hm',
      mul_le_mul_of_nonneg_left he he',mul_le_mul_of_nonneg_left he ha.le]
  · linarith only [he,mul_nonneg ha.le h0]

omit [NeZero L] in
/-- The finite, uniform epsilon form implies the liminf bound for every dilute sequence. -/
theorem pauli_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L →
      ∀ m : ℕ, (m:ℝ) ≤ δ * (L:ℝ)^2 → ∀ g : Wave (Site L),
        Physical g → Weight m g → (1-ε)*w L*mass g ≤ kinetic g := by
  have ha := half_pos hε
  obtain ⟨T,ht,hs⟩ := choose_scale ha
  refine ⟨cutoff (ε/2) T,cutoff_pos ha ht,T,?_⟩
  intro L _ hl m hm g hp hw
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
    dilute_bound ha ht hl hs hp hw hm

end Nagaoka
