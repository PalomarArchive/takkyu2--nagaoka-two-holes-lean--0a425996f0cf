module

public import Nagaoka.Slide

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

/-- A cylinder consisting of a main row u and the adjacent row v. -/
structure Strip (L : ℕ) (X : Type) where
  u : ZMod L → X
  v : ZMod L → X
  iu : Function.Injective u
  iv : Function.Injective v
  sep : ∀ i j, u i ≠ v j

abbrev Node (L : ℕ) (X : Type) := ZMod L × Finset X

variable {L : ℕ} {X : Type}

/-- For each offset, every path stage acts bijectively on the starting labels. -/
def relocate (k : ℕ) (p : ZMod L → Equiv.Perm X) : Equiv.Perm (Node L X) where
  toFun z := (z.1 + k,(p z.1).finsetCongr z.2)
  invFun z := (z.1 - k,(p (z.1 - k)).finsetCongr.symm z.2)
  left_inv z := by simp only [add_sub_cancel_right,Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv z := by simp

def FixOff (u : ZMod L → X) (j : ZMod L) (p : Equiv.Perm X) : Prop :=
  ∀ t, t ≠ j → p (u t) = u t

theorem fix_one (u : ZMod L → X) (j : ZMod L) : FixOff u j 1 := fun _ _ => rfl

namespace Strip
variable (t : Strip L X)

theorem four (hL : 2 ≤ L) (i : ZMod L) : Four (t.v i) (t.u i) (t.u (i+1)) (t.v (i+1)) := by
  have : Fact (1 < L) := ⟨hL⟩
  have hi : i ≠ i+1 := by simp
  exact ⟨(t.sep _ _).symm,(t.sep _ _).symm,t.iv.ne hi,t.iu.ne hi,t.sep _ _,t.sep _ _⟩

variable [DecidableEq X]

def across (i : ZMod L) (n : ℕ) : Equiv.Perm X := Equiv.swap (t.u (i+n)) (t.v (i+n))

def aux (i : ZMod L) (n k : ℕ) : Equiv.Perm X :=
  slide t.v i k * (slide t.v i n)⁻¹ * t.across i n

theorem aux_end (i : ZMod L) (n : ℕ) : t.aux i n n = t.across i n := by simp [aux]

theorem aux_next (i : ZMod L) (n k : ℕ) : t.aux i n (k+1) =
    Equiv.swap (t.v (i+k)) (t.v (i+k+1)) * t.aux i n k := by
  simp only [aux,slide_succ,mul_assoc]

theorem aux_fix (i : ZMod L) (n k : ℕ) : FixOff t.u (i+n) (t.aux i n k) := by
  intro j hj
  have h (m : ℕ) := slide_fixed t.v i m (t.u j) (t.sep _)
  have h' : (slide t.v i n)⁻¹ (t.u j) = t.u j :=
    (slide t.v i n).symm_apply_eq.mpr (h n).symm
  simp only [aux,across,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (t.iu.ne hj)
    (t.sep _ _),h',h]

theorem aux_comm [NeZero L] {n k : ℕ} (hk : k+1 < n) (hn : n < L) (i : ZMod L) :
    t.aux i n k * Equiv.swap (t.u (i+k)) (t.u (i+k+1)) =
      Equiv.swap (t.u (i+k)) (t.u (i+k+1)) * t.aux i n k := by
  have h (l : ℕ) (hl : l < n) : (t.aux i n k)⁻¹ (t.u (i+l)) = t.u (i+l) :=
    (t.aux i n k).symm_apply_eq.mpr
      (t.aux_fix i n k _ (fun he => (ne_of_lt hl) (offset_inj i (hl.trans hn) hn he))).symm
  have h' := h _ hk
  rw [Nat.cast_succ,← add_assoc] at h'
  rw [Equiv.swap_mul_eq_mul_swap (t.aux i n k),h k (by omega),h']

/-- The auxiliary walk runs in parallel with the main walk. -/
def both (i : ZMod L) (n k : ℕ) : Equiv.Perm X := t.aux i n k * slide t.u i k

theorem both_next [NeZero L] {n k : ℕ} (hk : k+1 < n) (hn : n < L)
    (i : ZMod L) (D : Finset X) :
    (t.both i n (k+1)).finsetCongr D =
      exchange (t.v (i+k)) (t.v (i+k+1))
        (exchange (t.u (i+k)) (t.u (i+k+1)) ((t.both i n k).finsetCongr D)) := by
  have he : t.both i n (k+1) = Equiv.swap (t.v (i+k)) (t.v (i+k+1)) *
      (Equiv.swap (t.u (i+k)) (t.u (i+k+1)) * t.both i n k) := by
    rw [both,aux_next,slide_succ,mul_assoc,← mul_assoc (t.aux i n k),t.aux_comm hk hn,mul_assoc, both]
  rw [he,move_mul,move_mul]; rfl

theorem both_last [NeZero L] {k : ℕ} (hk : k+1 < L) (i : ZMod L) (D : Finset X)
    (h0 : t.u i ∉ D) (hn : t.u (i+↑(k+1)) ∉ D) :
    (t.both i (k+1) (k+1)).finsetCongr D = exchange (t.v (i+k)) (t.v (i+k+1))
      ((t.both i (k+1) k).finsetCongr D) := by
  rw [both,move_mul,slide_last t.u t.iu i hk D h0 hn,aux_next,move_mul,both,move_mul]; rfl

def charge (F : FieldAt X) (z : Node L X) : ℝ :=
  let i := z.1
  bondCost F (t.u i) (t.u (i+1)) z.2 + bondCost F (t.u i) (t.v i) z.2 +
  bondCost F (t.v i) (t.v (i+1)) z.2 +
  pairedCost F (t.v i) (t.u i) (t.u (i+1)) (t.v (i+1)) z.2

theorem parts (F : FieldAt X) (i : ZMod L) (D : Finset X) :
    let C := t.charge F (i,D)
    0 ≤ C ∧ bondCost F (t.u i) (t.u (i+1)) D ≤ C ∧
    bondCost F (t.u i) (t.v i) D ≤ C ∧ bondCost F (t.v i) (t.v (i+1)) D ≤ C ∧
    pairedCost F (t.v i) (t.u i) (t.u (i+1)) (t.v (i+1)) D ≤ C := by
  have h (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      0 ≤ a+b+c+d ∧ a ≤ a+b+c+d ∧ b ≤ a+b+c+d ∧ c ≤ a+b+c+d ∧ d ≤ a+b+c+d := by
    constructor <;> [linarith;exact ⟨by linarith,by linarith,by linarith,by linarith⟩]
  exact h _ _ _ _ (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _)

theorem charge_nonneg (F : FieldAt X) (z : Node L X) : 0 ≤ t.charge F z :=
  (t.parts F z.1 z.2).1

end Strip

end Nagaoka
