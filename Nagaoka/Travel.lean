module

public import Nagaoka.Path
public import Nagaoka.Radius

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {X : Type}

theorem hits_map {D E : Finset (ZMod L)} {x : ZMod L} (p : Equiv.Perm (ZMod L))
    (h : ∀ j ∈ D, p j ∈ E ∧ arc j (p j) ≤ 1) (n : ℕ) :
    hits D x n ≤ hits E x (n+1) := by
  apply card_le_card_of_injOn p _ p.injective.injOn
  intro j hj
  obtain ⟨hd,ha⟩ := mem_inter.mp hj
  refine mem_inter.mpr ⟨(h j hd).1,mem_disk.mpr ?_⟩
  exact (arc_tri _ j _).trans (add_le_add (mem_disk.mp ha) (h j hd).2)

theorem excess_slide {D : Finset (ZMod L)} {i : ZMod L} {l : ℕ} (hl : l < L) (hi : i ∉ D) :
    let E := (slide id i l).finsetCongr D
    excess D i ≤ excess E i + 1 ∧ excess E i ≤ excess D i + 1 := by
  let p := slide id i l
  let E := p.finsetCongr D
  have ht (j) (hj : j ∈ D) : arc j (p j) ≤ 1 := by
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    rcases slide_tile hl hji with he|he
    · change arc j (slide id i l j) ≤ 1
      simp [he]
    · simpa only [he] using arc_one (slide id i l j)
  have hp (j) (hj : j ∈ D) : p j ∈ E ∧ arc j (p j) ≤ 1 := ⟨(move_mem _ _ _).mpr hj, ht j hj⟩
  have hq (j) (hj : j ∈ E) : p.symm j ∈ D ∧ arc j (p.symm j) ≤ 1 := by
    have hd : p.symm j ∈ D := mem_move.mp hj
    refine ⟨hd,?_⟩
    simpa only [Equiv.apply_symm_apply,arc_symm j] using ht _ hd
  exact ⟨excess_le (a:=1) (b:=0) (fun n => hits_map p hp n),
    excess_le (a:=1) (b:=0) (fun n => hits_map p.symm hq n)⟩

theorem exchange_one {D E : Finset (ZMod L)} {j : ZMod L}
    (h : ∀ x, x ≠ j → (x ∈ D → x ∈ E)) (i : ZMod L) : excess D i ≤ excess E i + 1024 := by
  apply excess_le (a:=0) (b:=1)
  intro n
  apply le_trans _ (card_insert_le j (E ∩ disk i n))
  apply card_le_card
  intro k hk
  rcases eq_or_ne k j with he|he
  · exact mem_insert.mpr (.inl he)
  obtain ⟨hk,hk'⟩ := mem_inter.mp hk
  exact mem_insert_of_mem (mem_inter.mpr ⟨h _ he hk,hk'⟩)

variable [DecidableEq X]

theorem spinRow_slide {u : ZMod L → X} (hu : Function.Injective u) (D : Finset X)
    (i : ZMod L) (l : ℕ) : spinRow u ((slide u i l).finsetCongr D) =
      (slide id i l).finsetCongr (spinRow u D) := by
  ext k
  obtain ⟨j,rfl⟩ := (slide id i l).surjective k
  rw [mem_spinRow,← slide_map u hu,move_mem,move_mem,mem_spinRow]

theorem spinRow_fixed {u : ZMod L → X} {j : ZMod L} {p : Equiv.Perm X}
    (hp : FixOff u j p) (D : Finset X) (x : ZMod L) (hx : x ≠ j) :
    x ∈ spinRow u D ↔ x ∈ spinRow u (p.finsetCongr D) := by
  rw [mem_spinRow,mem_spinRow]
  have he := move_mem p (u x) D
  rw [hp x hx] at he
  exact he.symm

/-- At a path stage the main row has undergone one slide and at most one edit. -/
theorem rad_travel {u : ZMod L → X} (hu : Function.Injective u) {i j : ZMod L}
    {D : Finset X} (hi : u i ∉ D) {k l : ℕ} (hl : l < L) {p : Equiv.Perm X}
    (hp : FixOff u j p) (hk : k ≤ 16 * rad (spinRow u D) i) :
    let E := (p * slide u i l).finsetCongr D
    let R := rad (spinRow u D) i
    let R' := rad (spinRow u E) (i+k)
    R ≤ 32 * R' ∧ R' ≤ 32 * R := by
  let A := (slide u i l).finsetCongr D
  let B := p.finsetCongr A
  have hs : excess (spinRow u D) i ≤ excess (spinRow u A) i + 1 ∧
      excess (spinRow u A) i ≤ excess (spinRow u D) i + 1 := by
    unfold A
    rw [spinRow_slide hu]
    exact excess_slide hl (mt mem_spinRow.mp hi)
  have e1 := exchange_one (fun x hx => (spinRow_fixed hp A x hx).mp) i
  have e2 := exchange_one (fun x hx => (spinRow_fixed hp A x hx).mpr) i
  have ha := arc_move i k
  have h1 := excess_lip (spinRow u B) (i+k) i
  have h2 := excess_lip (spinRow u B) i (i+k)
  rw [arc_symm i (i+k)] at h2
  simp only [move_mul]
  unfold rad at *
  dsimp only [B,A] at *
  omega

def jumpWeight (u : ZMod L → X) (n : ℕ) (z : Node L X) : ℝ :=
  let r := rad (spinRow u z.2) z.1
  if u z.1 ∉ z.2 ∧ u (z.1+n) ∉ z.2 ∧ n ≤ 16*r then 1 / (r:ℝ)^3 else 0

def stageWeight (u : ZMod L → X) (n : ℕ) (z : Node L X) : ℝ :=
  let r := rad (spinRow u z.2) z.1
  if n ≤ 512*r then 100000 / (r:ℝ)^3 else 0

theorem jump_cover {u : ZMod L → X} (hu : Function.Injective u) {n : ℕ} (hn : n < L) :
    Covers u n (jumpWeight u n) (stageWeight u n) := by
  have ht (z : Node L X) (hz : 0 < jumpWeight u n z) :
      u z.1 ∉ z.2 ∧ u (z.1+n) ∉ z.2 ∧ n ≤ 16 * rad (spinRow u z.2) z.1 := by
    by_contra hc
    simp [jumpWeight,hc] at hz
  refine ⟨fun z => ?_,fun z => ?_,fun z hz => ⟨(ht z hz).1,(ht z hz).2.1⟩,?_⟩
  · unfold jumpWeight; dsimp only; split <;> positivity
  · unfold stageWeight; dsimp only; split <;> positivity
  intro z hz k hk l hl p hp
  have h := ht z hz
  obtain ⟨he,hf⟩ := rad_travel hu h.1 (hl.trans_lt hn) hp (hk.trans h.2.2)
  have hg : n ≤ 512 * rad (spinRow u ((p * slide u z.1 l).finsetCongr z.2)) (z.1+k) := by omega
  simp only [jumpWeight,stageWeight,ite_eq_left h,ite_eq_left hg]
  have h1 := rad_pos (spinRow u z.2) z.1
  have h2 := rad_pos (spinRow u ((p * slide u z.1 l).finsetCongr z.2)) (z.1+k)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hc : (rad (spinRow u ((p * slide u z.1 l).finsetCongr z.2)) (z.1+k) : ℝ) ≤
      32 * (rad (spinRow u z.2) z.1 : ℝ) := by exact_mod_cast hf
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Nagaoka
