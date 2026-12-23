module

public import Nagaoka.Ladder

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X] [DecidableEq X] {g : Wave X} {S : ℝ} {m : ℕ}

theorem comm_spin (hg : Physical g) (hw : Weight m g) :
    raise (lower g) - lower (raise g) = (2 * zValue X m) • g := by
  funext x y D
  simp only [Pi.sub_apply, Pi.smul_apply]
  by_cases h : Legal x y D
  · rw [comm_apply hg h]
    by_cases hd : D.card = m
    · rw [hd]
    · simp [hw _ _ _ hd]
  · rw [hg.lower.raise.2 _ _ _ h, hg.raise.lower.2 _ _ _ h, hg.2 _ _ _ h, sub_self, smul_zero]

theorem casimir_weight (hw : Weight m g) :
    casimir g = lower (raise g) + (zValue X m * (zValue X m + 1)) • g := by
  funext x y D
  simp only [casimir, Pi.add_apply, Pi.smul_apply]
  by_cases hd : D.card = m
  · rw [hd]
  · simp [hw _ _ _ hd]

theorem casimir_smul (r : ℝ) (f : Wave X) : casimir (r • f) = r • casimir f := by
  funext x y D
  rw [casimir, raise_smul, lower_smul]
  simp only [Pi.smul_apply, casimir, smul_add]
  rw [smul_comm r]

theorem Spin.smul (hs : Spin S g) (r : ℝ) : Spin S (r • g) := by
  unfold Spin at *
  rw [casimir_smul, hs, smul_comm]

theorem Spin.ladder (hs : Spin S g) (hw : Weight m g) :
    lower (raise g) =
      (S * (S+1) - zValue X m * (zValue X m+1)) • g := by
  unfold Spin at hs
  rw [casimir_weight hw] at hs
  rw [sub_smul, eq_sub_iff_add_eq]
  exact hs

theorem Spin.raised (hs : Spin S g) (hp : Physical g) (hw : Weight (m+1) g) :
    Spin S (raise g) := by
  have he := congrArg raise (hs.ladder hw)
  rw [raise_smul] at he
  have hd := comm_spin hp.raise hw.raise
  rw [he] at hd
  have hz : zValue X (m+1) = zValue X m - 1 := by
    simp only [zValue,Nat.cast_add,Nat.cast_one]
    ring
  unfold Spin
  have hx := congrArg (fun b => (S * (S+1) - zValue X (m+1) * (zValue X (m+1)+1)) • raise g - b) hd
  rw [sub_sub_cancel] at hx
  rw [casimir_weight hw.raise, hx, ← sub_smul, ← add_smul, hz]
  congr 1
  ring

@[simp] theorem raise_zero : raise (0 : Wave X) = 0 := by
  funext x y D
  simp [raise]

@[simp] theorem lower_zero : lower (0 : Wave X) = 0 := by
  funext x y D
  simp [lower, restrict]

theorem highest_spin (hw : Weight m g) (ht : raise g = 0) :
    Spin (zValue X m) g := by
  unfold Spin
  rw [casimir_weight hw, ht, lower_zero, zero_add]

theorem highest_nonneg (hp : Physical g) (hw : Weight m g) (ht : raise g = 0)
    (hn : g ≠ 0) : 0 ≤ zValue X m := by
  have h := adj_raise hp.lower g
  have hc := comm_spin hp hw
  rw [ht,lower_zero,sub_zero] at hc
  rw [hc,pair_smul,pair_self,pair_self] at h
  have h0 := mass_nonneg (lower g)
  have h1 := mass_pos.mpr hn
  by_contra! hneg
  have hh := mul_neg_of_neg_of_pos hneg h1
  linarith

theorem spin_unique {T : ℝ} (hs : Spin S g) (ht : Spin T g) (hn : g ≠ 0)
    (hs0 : 0 ≤ S) (ht0 : 0 ≤ T) : S = T := by
  have hh : (S * (S+1)) • g = (T * (T+1)) • g := Eq.trans (Eq.symm hs) ht
  have he : (S * (S+1) - T * (T+1)) • g = 0 := by rw [sub_smul, hh, sub_self]
  have hm := (smul_eq_zero.mp he).resolve_right hn
  have hh' : (S-T)*(S+T+1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (by linarith))

def block (m : ℕ) (g : Wave X) : Wave X := fun x y D => if D.card = m then g x y D else 0

omit [Fintype X] [DecidableEq X] in
theorem block_weight (m : ℕ) (g : Wave X) : Weight m (block m g) :=
  by intro x y D h; simp [block,h]

omit [Fintype X] [DecidableEq X] in
theorem Physical.block (hp : Physical g) (m : ℕ) : Physical (Nagaoka.block m g) := by
  constructor
  · intro x y D
    simp only [Nagaoka.block,hp.1 x y]
    split <;> simp
  · intro x y D h
    simp [Nagaoka.block,hp.2 _ _ _ h]

theorem Spin.block (hs : Spin S g) (m : ℕ) : Spin S (Nagaoka.block m g) := by
  have h (x y : X) (D : Finset X) :
      lower (raise (Nagaoka.block m g)) x y D =
        if D.card = m then lower (raise g) x y D else 0 := by
    by_cases hl : Legal x y D
    · rw [lower_apply _ hl,lower_apply _ hl]
      conv_rhs => rw [← sum_const_zero (s := D) (M := ℂ), ← sum_ite_irrel]
      refine sum_congr rfl fun i hi => ?_
      unfold raise
      conv_rhs => rw [← sum_const_zero (s := univ (α := X)) (M := ℂ), ← sum_ite_irrel]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ D.erase i
      · simp [hj]
      · rw [Nagaoka.block, card_insert_of_notMem hj, card_erase_add_one hi]
        simp [hj]
    · simp [lower, restrict, hl]
  unfold Spin at *
  funext x y D
  have e := congrFun (congrFun (congrFun hs x) y) D
  rw [casimir, h]
  by_cases hd : D.card = m
  · simpa only [casimir, Pi.smul_apply, Nagaoka.block, hd, ite_true] using e
  · simp [hd,Nagaoka.block]

end Nagaoka
