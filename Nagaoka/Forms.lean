module

public import Nagaoka.Hopping

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X]

theorem pair_comm (f g : Wave X) : pair f g = pair g f := by
  refine sum_congr rfl fun D _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [mul_re, conj_re, conj_im]
  ring

@[simp] theorem pair_self (f : Wave X) : pair f f = mass f := by
  simp only [pair, mul_conj, ofReal_re, mass]

theorem pair_add (f g h : Wave X) : pair (f + g) h = pair f h + pair g h := by
  simp only [pair, Pi.add_apply, add_mul, add_re, sum_add_distrib]

theorem pair_sub (f g h : Wave X) : pair (f - g) h = pair f h - pair g h := by
  simp only [pair, Pi.sub_apply, sub_mul, sub_re, sum_sub_distrib]

theorem pair_neg (f g : Wave X) : pair (-f) g = -pair f g := by
  simp only [pair, Pi.neg_apply, neg_mul, neg_re, sum_neg_distrib]

theorem pair_smul (r : ℝ) (f g : Wave X) : pair (r • f) g = r * pair f g := by
  simp only [pair, Pi.smul_apply, Complex.real_smul, mul_assoc, re_ofReal_mul, mul_sum]

theorem pair_add' (f g h : Wave X) : pair f (g + h) = pair f g + pair f h := by
  rw [pair_comm, pair_add, pair_comm g, pair_comm h]

theorem pair_sub' (f g h : Wave X) : pair f (g - h) = pair f g - pair f h := by
  rw [pair_comm, pair_sub, pair_comm g, pair_comm h]

theorem pair_neg' (f g : Wave X) : pair f (-g) = -pair f g := by
  rw [pair_comm, pair_neg, pair_comm g]

theorem pair_smul' (r : ℝ) (f g : Wave X) : pair f (r • g) = r * pair f g := by
  rw [pair_comm, pair_smul, pair_comm g]

theorem mass_nonneg (f : Wave X) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

theorem point_le_mass (f : Wave X) (x y : X) (D : Finset X) : normSq (f x y D) ≤ mass f := by
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => normSq_nonneg _) (mem_univ D))
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _) (mem_univ y))
  exact single_le_sum (f := fun i => normSq (f i y D)) (fun _ _ => normSq_nonneg _) (mem_univ x)

@[simp] theorem mass_zero : mass (0 : Wave X) = 0 := by simp [mass]

@[simp] theorem mass_eq_zero {f : Wave X} : mass f = 0 ↔ f = 0 := by
  refine ⟨fun hf => ?_, fun h => h.symm ▸ mass_zero⟩
  funext x y D
  exact normSq_eq_zero.mp (le_antisymm ((point_le_mass f x y D).trans_eq hf) (normSq_nonneg _))

theorem mass_pos {f : Wave X} : 0 < mass f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (mass_nonneg f), ne_comm, Ne, mass_eq_zero]

theorem mass_add (f g : Wave X) :
    mass (f + g) = mass f + mass g + 2 * pair f g := by
  simp only [mass, pair, Pi.add_apply, normSq_add, sum_add_distrib, mul_sum]

theorem mass_sub (f g : Wave X) :
    mass (f - g) = mass f + mass g - 2 * pair f g := by
  simp only [mass, pair, Pi.sub_apply, normSq_sub, sum_sub_distrib, sum_add_distrib, mul_sum]

theorem mass_smul (r : ℝ) (f : Wave X) : mass (r • f) = r ^ 2 * mass f := by
  rw [← pair_self, pair_smul, pair_smul', pair_self, sq, mul_assoc]

@[simp] theorem mass_neg (f : Wave X) : mass (-f) = mass f := by
  simp only [mass, Pi.neg_apply, normSq_neg]

theorem mass_sub_bound (f g : Wave X) : mass (f - g) ≤ 2 * (mass f + mass g) := by
  have h := mass_nonneg (f + g)
  rw [mass_add] at h
  rw [mass_sub]
  linarith

theorem pair_turn (f g : Wave X) : pair (turn f) (turn g) = pair f g :=
  sum_congr rfl fun _ _ => sum_comm

@[simp] theorem mass_turn (f : Wave X) : mass (turn f) = mass f := by
  rw [← pair_self, pair_turn, pair_self]

variable [DecidableEq X]
theorem pair_restrict {g : Wave X} (hg : Physical g) (f : Wave X) :
    pair (restrict f) g = pair f g := by
  refine sum_congr rfl fun D _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : Legal x y D
  · simp [restrict, h]
  · simp [restrict, hg.2 _ _ _ h]

omit [Fintype X] [DecidableEq X]

theorem Physical.turn_eq {g : Wave X} (hg : Physical g) : turn g = -g :=
  funext fun x => funext fun y => funext fun D => hg.1 x y D

theorem Physical.add {f g : Wave X} (hf : Physical f) (hg : Physical g) : Physical (f + g) := by
  constructor
  · intro x y D
    simp only [Pi.add_apply, hf.1 x y, hg.1 x y, neg_add]
  · intro x y D h
    simp [hf.2 x y D h, hg.2 x y D h]

theorem Physical.smul {g : Wave X} (hg : Physical g) (r : ℝ) : Physical (r • g) := by
  constructor
  · intro x y D
    simp only [Pi.smul_apply, hg.1 x y, smul_neg]
  · intro x y D h
    simp [hg.2 x y D h]

theorem Physical.sub {f g : Wave X} (hf : Physical f) (hg : Physical g) : Physical (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

end Nagaoka
