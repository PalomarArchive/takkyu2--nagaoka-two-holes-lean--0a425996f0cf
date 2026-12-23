module

public import Nagaoka.Forms
public import Nagaoka.Transport

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} {g f : Wave (Site L)}

theorem H_apply (g : Wave (Site L)) {x y : Site L} {D : Finset (Site L)}
    (h : Legal x y D) :
    H g x y D = -(around g x y D + around (turn g) y x D) := by
  simp only [H, restrict, h, ite_true, turn, Pi.neg_apply, Pi.add_apply]

theorem H_blocked (g : Wave (Site L)) {x y : Site L} {D : Finset (Site L)}
    (h : ¬ Legal x y D) : H g x y D = 0 := by simp [H, restrict, h]

theorem H_antisymm (hg : Physical g) {x y : Site L} {D : Finset (Site L)}
    (h : Legal x y D) : H g x y D = around g y x D - around g x y D := by
  have ht : around (turn g) = -(around g) := by
    rw [hg.turn_eq]
    funext u v E
    simp only [around, Pi.add_apply, Pi.neg_apply, shift, neg_add]
  rw [H_apply _ h, ht]
  simp only [Pi.neg_apply]
  abel

theorem Physical.H (hg : Physical g) : Physical (Nagaoka.H g) := by
  refine ⟨fun x y D => ?_, fun _ _ _ h => H_blocked g h⟩
  by_cases h : Legal x y D
  · rw [H_antisymm hg h, H_antisymm hg h.symm, neg_sub]
  · rw [H_blocked g h, H_blocked g (fun hy => h hy.symm), neg_zero]

theorem H_add (f g : Wave (Site L)) : H (f + g) = H f + H g := by
  funext x y D
  by_cases h : Legal x y D
  · simp only [Pi.add_apply, H_apply _ h, around, shift, turn]
    abel
  · simp only [Pi.add_apply, H_blocked _ h, add_zero]

theorem H_smul (r : ℝ) (g : Wave (Site L)) : H (r • g) = r • H g := by
  funext x y D
  by_cases h : Legal x y D
  · simp only [Pi.smul_apply, H_apply _ h, around, Pi.add_apply, shift, turn, smul_neg, smul_add]
  · simp only [Pi.smul_apply, H_blocked _ h, smul_zero]

theorem H_sub (f g : Wave (Site L)) : H (f - g) = H f - H g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, H_add, H_smul, neg_one_smul, sub_eq_add_neg]

variable [NeZero L]

theorem pair_H (hg : Physical g) (f : Wave (Site L)) :
    pair (H f) g = -(pair (around f) g + pair (around (turn f)) (turn g)) := by
  have ht : turn (turn g) = g := rfl
  rw [H, pair_restrict hg, pair_neg, pair_add]
  have h := pair_turn (around (turn f)) (turn g)
  rw [ht] at h
  rw [h]

theorem adj_around (f g : Wave (Site L)) : pair (around f) g = pair f (around g) := by
  simp only [around, pair_add, pair_add', adj_shift, neg_neg]
  ring

theorem adj_H (hf : Physical f) (hg : Physical g) : pair (H f) g = pair f (H g) := by
  rw [pair_comm f, pair_H hg, pair_H hf, adj_around, adj_around (turn f),
    pair_comm f, pair_comm (turn f)]

theorem energy_sub (hf : Physical f) (hg : Physical g) :
    energy (f - g) = energy f + energy g - 2 * pair (H f) g := by
  simp only [energy, H_sub, pair_sub, pair_sub']
  rw [adj_H hg hf, pair_comm g]
  ring

theorem energy_smul (r : ℝ) (g : Wave (Site L)) : energy (r • g) = r ^ 2 * energy g := by
  rw [energy, H_smul, pair_smul, pair_smul', energy, sq, mul_assoc]

theorem cost_nonneg (a : Site L) (g : Wave (Site L)) : 0 ≤ cost a g := mass_nonneg _

theorem oneCost_nonneg (g : Wave (Site L)) : 0 ≤ oneCost g :=
  add_nonneg (cost_nonneg _ _) (cost_nonneg _ _)

theorem cost_bound (a : Site L) (g : Wave (Site L)) : cost a g ≤ 4 * mass g := by
  have h := mass_sub_bound (shift a g) g
  rw [mass_shift] at h
  exact h.trans_eq (by ring)

theorem cost_pair (a : Site L) (g : Wave (Site L)) :
    cost a g = 2 * mass g - (pair (shift a g) g + pair (shift (-a) g) g) := by
  have h : pair (shift a g) g = pair (shift (-a) g) g := by rw [adj_shift, pair_comm]
  rw [cost, mass_sub, mass_shift, h]
  ring

theorem oneCost_pair (g : Wave (Site L)) :
    oneCost g = 4 * mass g - pair (around g) g := by
  simp only [oneCost, cost_pair, around, pair_add]
  ring

theorem dirichlet (hg : Physical g) : kinetic g = energy g + 8 * mass g := by
  rw [kinetic, oneCost_pair, oneCost_pair, mass_turn, energy, pair_H hg]
  ring

theorem kinetic_bounds (g : Wave (Site L)) :
    0 ≤ kinetic g ∧ kinetic g ≤ 16 * mass g := by
  refine ⟨add_nonneg (oneCost_nonneg _) (oneCost_nonneg _), ?_⟩
  have h (f : Wave (Site L)) : oneCost f ≤ 8 * mass f :=
    (add_le_add (cost_bound east f) (cost_bound north f)).trans_eq (by ring)
  refine (add_le_add (h g) (h (turn g))).trans_eq ?_
  rw [mass_turn]
  ring

theorem energy_bounds (hg : Physical g) :
    -8 * mass g ≤ energy g ∧ energy g ≤ 8 * mass g := by
  have h := kinetic_bounds g
  rw [dirichlet hg] at h
  constructor <;> linarith

theorem cost_neg_wave (a : Site L) (g : Wave (Site L)) : cost a (-g) = cost a g := by
  have h : shift a (-g) - -g = -(shift a g - g) := by
    funext x y D
    simp [shift, sub_eq_add_neg, add_comm]
  rw [cost, h, mass_neg, cost]

theorem kinetic_one (hg : Physical g) : kinetic g = 2 * oneCost g := by
  rw [kinetic, hg.turn_eq, oneCost, oneCost, cost_neg_wave, cost_neg_wave, two_mul]

omit [NeZero L] in
theorem blocked_cost (hg : Physical g) (x a : Site L) (D : Finset (Site L)) :
    normSq ((shift a g - g) x (x+a) D) = normSq (g x (x+a) D) := by
  simp only [Pi.sub_apply, shift, hg.collision, zero_sub, normSq_neg]

end Nagaoka
