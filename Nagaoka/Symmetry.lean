module

public import Nagaoka.Casimir

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]

theorem raise_shift (a : X) (g : Wave X) : raise (shift a g) = shift a (raise g) := by
  funext x y D
  apply Fintype.sum_equiv (Equiv.swap x (x+a))
  intro i
  have he : exchange x (x+a) (insert i D) =
      insert (Equiv.swap x (x+a) i) (exchange x (x+a) D) := by
    simp only [exchange,Equiv.finsetCongr_apply,map_insert,Equiv.coe_toEmbedding]
  simp only [shift, mem_exchange, Equiv.swap_apply_self, he]

omit [Fintype X] in
theorem invalid_shift {g : Wave X} (hg : Physical g) (a : X)
    {x y : X} (hne : x ≠ y) {D : Finset X} (h : ¬Legal x y D) : shift a g x y D = 0 := by
  apply hg.2
  intro ht
  have hl := ht.move hne
  rw [exchange_comm (x+a) x, exchange_exchange] at hl
  exact h hl

variable {L : ℕ} {g f : Wave (Site L)}

theorem H_off (hg : Physical g) {x y : Site L} (hne : x ≠ y) (D : Finset (Site L)) :
    H g x y D = around g y x D - around g x y D := by
  by_cases h : Legal x y D
  · exact H_antisymm hg h
  have h' : ¬Legal y x D := fun he => h he.symm
  simp only [H_blocked _ h, around, Pi.add_apply,
    invalid_shift hg _ hne h, invalid_shift hg _ hne.symm h', add_zero, sub_zero]

variable [NeZero L]

theorem H_raise (hg : Physical g) : raise (H g) = H (raise g) := by
  funext x y D
  by_cases h : x = y
  · subst y
    rw [hg.H.raise.collision, hg.raise.H.collision]
  have ht : raise (turn (around g) - around g) =
      turn (around (raise g)) - around (raise g) := by
    have hh : raise (around g) = around (raise g) := by
      simp only [around, raise_add, raise_shift]
    have hh' : raise (turn (around g)) = turn (raise (around g)) := rfl
    rw [raise_sub, hh', hh]
  have he : raise (H g) x y D = raise (turn (around g) - around g) x y D := by
    refine sum_congr rfl fun i _ => ?_
    simp only [H_off hg h, Pi.sub_apply,turn]
  rw [he,ht,H_off hg.raise h]
  rfl

theorem H_lower (hg : Physical g) : lower (H g) = H (lower g) := by
  have h (f : Wave (Site L)) (hf : Physical f) :
      pair f (lower (H g)) = pair f (H (lower g)) := by
    rw [← adj_raise hf, ← adj_H hf.raise hg, ← H_raise hf, adj_raise hf.H,
      adj_H hf hg.lower]
  have ht := h _ (hg.H.lower.sub hg.lower.H)
  apply sub_eq_zero.mp
  rw [← mass_eq_zero, ← pair_self, pair_sub', ht, sub_self]

def onWeight (q : ℕ → ℝ) (g : Wave X) : Wave X := fun x y D => q D.card • g x y D

omit [NeZero L] in
theorem H_onWeight (q : ℕ → ℝ) (g : Wave (Site L)) :
    H (onWeight q g) = onWeight q (H g) := by
  funext x y D
  by_cases h : Legal x y D
  · simp only [onWeight, H_apply _ h, around, Pi.add_apply, shift, turn,
      exchange_card, smul_add, smul_neg]
  · simp only [onWeight, H_blocked _ h, smul_zero]

theorem H_casimir (hg : Physical g) : casimir (H g) = H (casimir g) := by
  let q := fun m => zValue (Site L) m * (zValue (Site L) m + 1)
  change lower (raise (H g)) + onWeight q (H g) = H (lower (raise g) + onWeight q g)
  rw [H_add,H_onWeight,H_raise hg,H_lower hg.raise]

theorem Spin.hop {S : ℝ} (hs : Spin S g) (hg : Physical g) : Spin S (H g) := by
  unfold Spin at *
  rw [H_casimir hg,hs,H_smul]

theorem Spin.sub {S : ℝ} (hf : Spin S f) (hg : Spin S g) : Spin S (f - g) := by
  have hl (u v : Wave (Site L)) : lower (u - v) = lower u - lower v := by
    funext x y D
    by_cases h : Legal x y D
    · simp only [Pi.sub_apply, lower_apply _ h, sum_sub_distrib]
    · simp [lower, restrict,h]
  have hc : casimir (f - g) = casimir f - casimir g := by
    funext x y D
    simp only [casimir,raise_sub,hl,Pi.sub_apply,smul_sub]
    abel
  unfold Spin at *
  rw [hc,hf,hg,smul_sub]

end Nagaoka
