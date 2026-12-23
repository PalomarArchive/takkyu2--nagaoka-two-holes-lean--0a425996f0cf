module

public import Nagaoka.Variational
public import Nagaoka.Symmetry

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {S E : ℝ} {g : Wave (Site L)} {m : ℕ}

theorem zValue_eq (L : ℕ) [NeZero L] (m : ℕ) : zValue (Site L) m = sMax L - m := by
  simp only [zValue, Site, Fintype.card_prod, ZMod.card, Nat.cast_mul, sMax, sq]

omit [NeZero L] in
theorem sMax_nonneg (hL : 2 ≤ L) : 0 ≤ sMax L := by
  have hl : (2 : ℝ) ≤ L := by exact_mod_cast hL
  unfold sMax
  nlinarith

omit [NeZero L] in
theorem eigen_block (he : H g = E • g) (k : ℕ) : H (block k g) = E • block k g := by
  let q : ℕ → ℝ := fun i => if i = k then 1 else 0
  have hb (f : Wave (Site L)) : block k f = onWeight q f := by
    funext x y D
    by_cases hd : D.card = k <;> simp [q, block, onWeight, hd]
  rw [hb, H_onWeight, he]
  funext x y D
  simp only [onWeight, Pi.smul_apply]
  exact smul_comm _ _ _

theorem eigen_raise (hp : Physical g) (he : H g = E • g) :
    H (raise g) = E • raise g := by
  rw [← H_raise hp, he, raise_smul]

omit [NeZero L] in
theorem nonzero_block (hn : g ≠ 0) : ∃ k : ℕ, block k g ≠ 0 := by
  by_contra! h
  apply hn
  funext x y D
  have e := congrFun (congrFun (congrFun (h D.card) x) y) D
  simpa only [block,ite_true] using e

/-- Follow the ladder starting at a *particular* nonzero magnetic component. -/
theorem climb (hp : Physical g) (he : H g = E • g) (hn : g ≠ 0) (hw : Weight m g) :
    ∃ j k : ℕ, j + k = m ∧
      let f := raise^[j] g
      Physical f ∧ f ≠ 0 ∧ H f = E • f ∧ Weight k f ∧ raise f = 0 ∧
        ∀ S, Spin S g → Spin S f := by
  induction m generalizing g with
  | zero => exact ⟨0,0,rfl,hp,hn,he,hw,hw.raise_zero,fun _ h => h⟩
  | succ m ih =>
    by_cases h : raise g = 0
    · exact ⟨0,m+1,Nat.zero_add _,hp,hn,he,hw,h,fun _ hs => hs⟩
    obtain ⟨j,k,hjk,hp',hn',he',hw',ht',hs'⟩ :=
      ih hp.raise (eigen_raise hp he) h hw.raise
    refine ⟨j+1,k,by omega,?_⟩
    rw [Function.iterate_succ_apply]
    exact ⟨hp',hn',he',hw',ht',fun s hs => hs' s (hs.raised hp hw)⟩

theorem top_representative (hp : Physical g) (hn : g ≠ 0) (he : H g = E • g) :
    ∃ i j m : ℕ, j + m = i ∧
      let f := raise^[j] (block i g)
      Physical f ∧ f ≠ 0 ∧ H f = E • f ∧ Weight m f ∧ raise f = 0 ∧
        0 ≤ sMax L - m ∧ Spin (sMax L - m) f ∧
        ∀ S : ℝ, 0 ≤ S → Spin S g → S = sMax L - m := by
  obtain ⟨i,hi⟩ := nonzero_block hn
  obtain ⟨j,m,hjm,hp',hn',he',hw',ht',hs'⟩ :=
    climb (hp.block i) (eigen_block he i) hi (block_weight i g)
  have hz := highest_nonneg hp' hw' ht' hn'
  have hs := highest_spin hw' ht'
  rw [zValue_eq] at hz hs
  exact ⟨i,j,m,hjm,hp',hn',he',hw',ht',hz,hs,
    fun S hs0 hS => spin_unique (hs' S (hS.block i)) hs hn' hs0 hz⟩

theorem top_of_spin (hp : Physical g) (hn : g ≠ 0) (he : H g = E • g)
    (hs0 : 0 ≤ S) (hs : Spin S g) :
    ∃ (m : ℕ) (f : Wave (Site L)), Physical f ∧ f ≠ 0 ∧ H f = E • f ∧ Weight m f ∧
      raise f = 0 ∧ sMax L - S = m := by
  obtain ⟨i,j,m,_,hp',hn',he',hw',ht',_,_,hs'⟩ := top_representative hp hn he
  exact ⟨m,_,hp',hn',he',hw',ht',by rw [hs' S hs0 hs, sub_sub_cancel]⟩

theorem normalized_spin (hg : Physical g) (hs : Spin S g) (hn : g ≠ 0) :
    normalized g ∈ sector (Site L) S := ⟨normalized_unit hg hn,hs.smul _⟩

theorem variational_S (hg : Physical g) (hs : Spin S g) : ES L S * mass g ≤ energy g := by
  by_cases hz : g = 0
  · subst g; simp [energy, pair]
  have hu := sector_variational (normalized_spin hg hs hz)
  rw [normalized, energy_smul, inv_pow, Real.sq_sqrt (mass_nonneg _),
    ← div_eq_inv_mul] at hu
  exact (le_div_iff₀ (mass_pos.mpr hz)).mp hu

theorem sector_eigen (hg : g ∈ sector (Site L) S) (he : energy g = ES L S) :
    H g = ES L S • g := by
  let f := H g - ES L S • g
  have hp := hg.1.1
  have hf : Physical f := hp.H.sub (hp.smul _)
  have hs : Spin S f := (hg.2.hop hp).sub (hg.2.smul _)
  have hb := (energy_bounds hf).2
  have h0 := (energy_bounds hp).1
  rw [hg.1.2, he, mul_one] at h0
  have hh := mul_le_mul_of_nonneg_right h0 (mass_nonneg f)
  have h := variational_S (hp.sub (hf.smul (1/16))) (hg.2.sub (hs.smul _))
  rw [energy_sub hp (hf.smul _), mass_sub, mass_smul, energy_smul,
    pair_smul', pair_smul', he, hg.1.2] at h
  have hr : pair (H g) f - ES L S * pair g f = mass f := by
    rw [← pair_smul, ← pair_sub]
    exact pair_self f
  have hz : mass f = 0 := le_antisymm (by linarith only [h,hb,hh,hr]) (mass_nonneg _)
  exact sub_eq_zero.mp (mass_eq_zero.mp hz)

theorem ES_eigen (hn : (sector (Site L) S).Nonempty) :
    ∃ g ∈ sector (Site L) S, H g = ES L S • g := by
  obtain ⟨g,hg,he⟩ := sector_attained hn
  exact ⟨g,hg,sector_eigen hg he⟩

theorem spin_up (hw : Weight 0 g) : Spin (sMax L) g := by
  have h := highest_spin hw hw.raise_zero
  simpa only [zValue_eq, Nat.cast_zero,sub_zero] using h

theorem saturated_nonempty (hL : 2 ≤ L) : (sector (Site L) (sMax L)).Nonempty := by
  have hw : Weight 0 (basic L) := by
    intro x y D h
    have hd : D ≠ ∅ := fun e => h (e ▸ card_empty)
    simp [basic, hd]
  exact ⟨_,normalized_spin (basic_physical hL) (spin_up hw) (basic_ne hL)⟩

theorem saturated_rep (hL : 2 ≤ L) :
    ∃ f : Wave (Site L), Physical f ∧ f ≠ 0 ∧ H f = EF L • f ∧ Weight 0 f := by
  obtain ⟨g,hg,he⟩ := ES_eigen (saturated_nonempty hL)
  obtain ⟨m,f,hp,hn,he',hw,_,hm⟩ :=
    top_of_spin hg.1.1 (unit_ne hg.1) he (sMax_nonneg hL) hg.2
  have h : m = 0 := by
    rw [sub_self] at hm
    exact_mod_cast hm.symm
  exact ⟨f,hp,hn,he',h ▸ hw⟩

theorem ground_sector (hL : 2 ≤ L) :
    ∃ S : ℝ, 0 ≤ S ∧ (sector (Site L) S).Nonempty ∧ ES L S = E₀ L := by
  obtain ⟨g,hg,he⟩ := ground_exists hL
  obtain ⟨i,j,m,_,hp,hn,he',_,_,hz,hs,_⟩ :=
    top_representative hg.1 (unit_ne hg) he
  have ht := normalized_spin hp hs hn
  refine ⟨sMax L - m,hz,⟨_,ht⟩,le_antisymm ?_ ?_⟩
  · have h := variational_S hp hs
    rw [energy_of_eigen he'] at h
    exact le_of_mul_le_mul_right h (mass_pos.mpr hn)
  · obtain ⟨f,hf,he''⟩ := sector_attained ⟨_,ht⟩
    exact (variational_unit hf.1).trans_eq he''

end Nagaoka
