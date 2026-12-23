module

public import Nagaoka.Strip

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} {X : Type} [DecidableEq X]

/-- A weight may depend on both labels. Only the row of the main walk matters. -/
structure Covers (u : ZMod L → X) (n : ℕ) (W B : Node L X → ℝ) : Prop where
  hw : ∀ z, 0 ≤ W z
  hb : ∀ z, 0 ≤ B z
  support : ∀ z, 0 < W z → u z.1 ∉ z.2 ∧ u (z.1+n) ∉ z.2
  travel : ∀ z, 0 < W z → ∀ k ≤ n, ∀ l ≤ n, ∀ p, FixOff u (z.1+n) p →
    W z ≤ B (z.1+k, (p * slide u z.1 l).finsetCongr z.2)

namespace Strip

variable (t : Strip L X) (F : FieldAt X) {n : ℕ} {W B : Node L X → ℝ}

def mainPath (k : ℕ) (z : Node L X) := F (t.u (z.1+k)) ((slide t.u z.1 k).finsetCongr z.2)
def backPath (n k : ℕ) (z : Node L X) := F (t.v (z.1+k)) ((t.aux z.1 n k).finsetCongr z.2)
def dualPath (n k : ℕ) (z : Node L X) := F (t.v (z.1+k)) ((t.both z.1 n k).finsetCongr z.2)
def endpoint (n : ℕ) (z : Node L X) := F (t.u (z.1+n)) z.2

theorem start : t.mainPath F 0 = t.endpoint F 0 := by
  funext z
  unfold mainPath endpoint
  rw [slide_zero,move_one]

theorem joint (n : ℕ) : t.dualPath F n 0 = t.backPath F n 0 := by
  funext z
  unfold dualPath backPath both
  rw [slide_zero,mul_one]

variable [Fintype X] [NeZero L]

theorem pay (h : Covers t.u n W B) (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (p : ZMod L → Equiv.Perm X) (hp : ∀ i, FixOff t.u (i+n) (p i)) (f g : Node L X → ℂ)
    (hc : ∀ z, 0 < W z → normSq (f z - g z) ≤
      t.charge F (z.1+k, (p z.1 * slide t.u z.1 l).finsetCongr z.2)) :
    diff W f g ≤ ws B (t.charge F) :=
  ws_perm (relocate k (fun i => p i * slide t.u i l)) h.hw h.hb (t.charge_nonneg F)
    fun z hz => ⟨h.travel z hz k hk l hl _ (hp z.1),hc z hz⟩

theorem walk_main (h : Covers t.u n W B) :
    diff W (t.mainPath F n) (t.endpoint F 0) ≤ (n:ℝ)^2 * ws B (t.charge F) := by
  rw [← t.start]
  apply diff_chain h.hw (t.mainPath F) n
  intro k hk
  apply t.pay F h k k hk.le hk.le (fun _ => 1) (fun _ => fix_one _ _)
  intro z _
  rw [one_mul,mainPath,mainPath,move_step,Nat.cast_succ,← add_assoc]
  exact (t.parts F _ _).2.1

theorem walk_back (h : Covers t.u n W B) :
    diff W (t.backPath F n n) (t.backPath F n 0) ≤ (n:ℝ)^2 * ws B (t.charge F) := by
  apply diff_chain h.hw (t.backPath F n) n
  intro k hk
  apply t.pay F h k 0 hk.le (Nat.zero_le _) (fun i => t.aux i n k) (fun _ => t.aux_fix _ _ _)
  intro z _
  rw [slide_zero,mul_one,backPath,backPath,t.aux_next,move_mul,Nat.cast_succ,← add_assoc]
  exact (t.parts F _ _).2.2.2.1

theorem walk_dual (hn : n < L) (h : Covers t.u n W B) :
    diff W (t.dualPath F n n) (t.backPath F n 0) ≤ (n:ℝ)^2 * ws B (t.charge F) := by
  rw [← t.joint]
  apply diff_chain h.hw (t.dualPath F n) n
  intro k hk
  apply t.pay F h k k hk.le hk.le (fun i => t.aux i n k) (fun _ => t.aux_fix _ _ _)
  intro z hz
  unfold dualPath
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with he|hlt
  · subst n
    obtain ⟨hs,he⟩ := h.support z hz
    rw [t.both_last hn _ _ hs he,Nat.cast_succ,← add_assoc]
    exact (t.parts F _ ((t.both z.1 _ k).finsetCongr z.2)).2.2.2.1
  · rw [t.both_next hlt hn,Nat.cast_succ,← add_assoc]
    exact (t.parts F _ ((t.both z.1 n k).finsetCongr z.2)).2.2.2.2

theorem cross_dual (h : Covers t.u n W B) :
    diff W (t.dualPath F n n) (t.mainPath F n) ≤ ws B (t.charge F) := by
  apply t.pay F h n n le_rfl le_rfl (fun _ => 1) (fun _ => fix_one _ _)
  intro z _
  rw [one_mul,dualPath,mainPath,both,t.aux_end,move_mul]
  exact (t.parts F _ _).2.2.1

theorem cross_back (h : Covers t.u n W B) :
    diff W (t.backPath F n n) (t.endpoint F n) ≤ ws B (t.charge F) := by
  apply t.pay F h n 0 le_rfl (Nat.zero_le _) (fun _ => 1) (fun _ => fix_one _ _)
  intro z _
  rw [one_mul,slide_zero,move_one,backPath,endpoint,t.aux_end]
  exact (t.parts F _ _).2.2.1

/-- A displacement by n sites with the down set restored exactly. -/
theorem long_jump (hn : n < L) (h : Covers t.u n W B) :
    diff W (t.endpoint F n) (t.endpoint F 0) ≤
      100 * ((n:ℝ)+1)^2 * ws B (t.charge F) := by
  have hp := ws_pos h.hb (t.charge_nonneg F)
  have a := t.walk_main F h
  have b := t.walk_back F h
  have c := t.walk_dual F hn h
  have d := t.cross_dual F h
  have e := t.cross_back F h
  have p := diff_tri h.hw (t.endpoint F n) (t.backPath F n n) (t.backPath F n 0)
  have q := diff_tri h.hw (t.dualPath F n n) (t.mainPath F n) (t.endpoint F 0)
  have r := diff_tri h.hw (t.backPath F n 0) (t.dualPath F n n) (t.endpoint F 0)
  rw [diff_symm W (t.endpoint F n) (t.backPath F n n)] at p
  rw [diff_symm W (t.backPath F n 0) (t.dualPath F n n)] at r
  have s := diff_tri h.hw (t.endpoint F n) (t.backPath F n 0) (t.endpoint F 0)
  linarith only [a,b,c,d,e,p,q,r,s,hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp,
    mul_nonneg (sq_nonneg (n:ℝ)) hp]

end Strip

end Nagaoka
