module

public import Nagaoka.Plaquette

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} {X : Type} [DecidableEq X]

theorem offset_inj [NeZero L] (i : ZMod L) {s t : ℕ} (hs : s < L) (ht : t < L)
    (h : i + s = i + t) : s = t := by
  have he := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt hs,ZMod.val_natCast_of_lt ht] at he

/-- Slide the dummy spin along u for k steps from i. -/
def slide (u : ZMod L → X) (i : ZMod L) : ℕ → Equiv.Perm X :=
  Nat.rec 1 (fun k p => Equiv.swap (u (i+k)) (u (i+k+1)) * p)

theorem slide_zero (u : ZMod L → X) (i : ZMod L) : slide u i 0 = 1 := rfl

theorem slide_succ (u : ZMod L → X) (i : ZMod L) (k : ℕ) :
    slide u i (k+1) = Equiv.swap (u (i+k)) (u (i+k+1)) * slide u i k := rfl

section
omit [DecidableEq X]
@[simp] theorem move_mul (p q : Equiv.Perm X) (D : Finset X) :
    (p*q).finsetCongr D = p.finsetCongr (q.finsetCongr D) :=
  congrArg (fun e : Equiv.Perm (Finset X) => e D) (Equiv.finsetCongr_trans q p).symm

@[simp] theorem move_one (D : Finset X) : (1 : Equiv.Perm X).finsetCongr D = D := by
  exact congrArg (fun e : Equiv.Perm (Finset X) => e D) Equiv.finsetCongr_refl

theorem mem_move {p : Equiv.Perm X} {x : X} {D : Finset X} :
    x ∈ p.finsetCongr D ↔ p.symm x ∈ D := by rw [Equiv.finsetCongr_apply,mem_map_equiv]

@[simp] theorem move_mem (p : Equiv.Perm X) (x : X) (D : Finset X) :
    p x ∈ p.finsetCongr D ↔ x ∈ D := by rw [mem_move,Equiv.symm_apply_apply]

end

theorem move_step (u : ZMod L → X) (i : ZMod L) (k : ℕ) (D : Finset X) :
    (slide u i (k+1)).finsetCongr D =
    exchange (u (i+k)) (u (i+k+1)) ((slide u i k).finsetCongr D) := by
  rw [slide_succ,move_mul]; rfl

theorem slide_origin (u : ZMod L → X) (i : ZMod L) (k : ℕ) :
    slide u i k (u i) = u (i+k) := by
  induction k with
  | zero => simp [slide_zero]
  | succ k ih => rw [slide_succ,Equiv.Perm.mul_apply,ih,Equiv.swap_apply_left,Nat.cast_succ,add_assoc]

theorem slide_fixed (u : ZMod L → X) (i : ZMod L) (k : ℕ) (x : X)
    (h : ∀ j, x ≠ u j) : slide u i k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [slide_succ,Equiv.Perm.mul_apply,ih,Equiv.swap_apply_of_ne_of_ne (h _) (h _)]

theorem slide_map (u : ZMod L → X) (hu : Function.Injective u) (i : ZMod L) (k : ℕ)
    (j : ZMod L) : slide u i k (u j) = u (slide id i k j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [slide_succ,Equiv.Perm.mul_apply,ih,slide_succ,Equiv.Perm.mul_apply]
    generalize slide id i k j = a
    by_cases h : a = i+k
    · simp [h]
    by_cases h' : a = i+k+1
    · simp [h']
    exact (Equiv.swap_apply_of_ne_of_ne (hu.ne h) (hu.ne h')).trans
      (congrArg u (Equiv.swap_apply_of_ne_of_ne h h')).symm

variable [NeZero L]

theorem slide_future (u : ZMod L → X) (hu : Function.Injective u) (i : ZMod L)
    {k n : ℕ} (hk : k < n) (hn : n < L) : slide u i k (u (i+n)) = u (i+n) := by
  have h (j : ℕ) (hj : j < n) : u (i+n) ≠ u (i+j) :=
    hu.ne (fun he => (ne_of_gt hj) (offset_inj i hn (hj.trans hn) he))
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [slide_succ,Equiv.Perm.mul_apply,ih (by omega),Equiv.swap_apply_of_ne_of_ne
      (h k (by omega)) (by simpa only [Nat.cast_succ,← add_assoc] using h _ hk)]

theorem slide_tile {i j : ZMod L} {k : ℕ} (hk : k < L) (hj : j ≠ i) :
    slide id i k j = j ∨ slide id i k j + 1 = j := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [slide_succ,Equiv.Perm.mul_apply]
    have hor : slide id i k j ≠ i+k :=
      fun he => hj ((slide id i k).injective (he.trans (slide_origin id i k).symm))
    by_cases he : slide id i k j = i+k+1
    · have hf := slide_future id Function.injective_id i (Nat.lt_succ_self k) hk
      simp only [id,Nat.cast_succ,← add_assoc] at hf
      right
      rw [he]; simp only [id,Equiv.swap_apply_right]
      exact ((slide id i k).injective (he.trans hf.symm)).symm
    simp only [id,Equiv.swap_apply_of_ne_of_ne hor he]
    exact ih (by omega)

theorem slide_last (u : ZMod L → X) (hu : Function.Injective u) (i : ZMod L)
    {k : ℕ} (hk : k+1 < L) (D : Finset X) (h0 : u i ∉ D) (hn : u (i+↑(k+1)) ∉ D) :
    (slide u i (k+1)).finsetCongr D = (slide u i k).finsetCongr D := by
  rw [move_step]
  apply exchange_of_same
  have h1 := (move_mem (slide u i k) (u i) D).not.mpr h0
  have h2 := (move_mem (slide u i k) (u (i+↑(k+1))) D).not.mpr hn
  rw [slide_origin] at h1
  rw [slide_future u hu i (Nat.lt_succ_self k) hk,Nat.cast_succ,← add_assoc] at h2
  exact iff_of_false h1 h2

end Nagaoka
