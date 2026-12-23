module

public import Nagaoka.Arc

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L]

def hits (D : Finset (ZMod L)) (x : ZMod L) (n : ℕ) := (D ∩ disk x n).card

def excess (D : Finset (ZMod L)) (x : ZMod L) : ℕ :=
  (range (L+1)).sup (fun n => 1024 * hits D x n - n)

def rad (D : Finset (ZMod L)) (x : ZMod L) : ℕ := 1 + excess D x / 64

def bad (D : Finset (ZMod L)) := univ.filter fun x => 0 < excess D x

variable {D E : Finset (ZMod L)} {x y : ZMod L}

theorem hit_excess (D : Finset (ZMod L)) (x : ZMod L) (n : ℕ) :
    1024 * hits D x n ≤ excess D x + n := by
  have h : 1024 * hits D x (min n L) - min n L ≤ excess D x :=
    le_sup (f := fun k => 1024 * hits D x k - k) (mem_range.mpr (by omega))
  have he : disk x (min n L) = disk x n := by
    ext y
    simp only [mem_disk,le_min_iff,and_iff_left (arc_lt x y).le]
  unfold hits at *
  rw [he] at h
  omega

theorem excess_witness (D : Finset (ZMod L)) (x : ZMod L) :
    ∃ n, excess D x = 1024 * hits D x n - n := by
  obtain ⟨n,_,hn⟩ := exists_mem_eq_sup (range (L+1)) ⟨0,by simp⟩
    (fun n => 1024 * hits D x n - n)
  exact ⟨n,hn⟩

theorem excess_le {a b : ℕ} (h : ∀ n, hits D x n ≤ hits E y (n+a) + b) :
    excess D x ≤ excess E y + a + 1024*b := by
  obtain ⟨n,hn⟩ := excess_witness D x
  have := hit_excess E y (n+a)
  have := h n
  omega

theorem excess_lip (D : Finset (ZMod L)) (x y : ZMod L) :
    excess D x ≤ excess D y + arc x y := by
  suffices excess D x ≤ excess D y + arc x y + 1024*0 by simpa
  apply excess_le
  intro n
  apply card_le_card
  intro j hj
  obtain ⟨hd,hn⟩ := mem_inter.mp hj
  refine mem_inter.mpr ⟨hd,mem_disk.mpr ?_⟩
  have := mem_disk.mp hn
  have hl := arc_tri y x j
  rw [arc_symm y x] at hl
  omega

theorem excess_bound (D : Finset (ZMod L)) (x : ZMod L) : excess D x ≤ 1024 * D.card := by
  obtain ⟨n,hn⟩ := excess_witness D x
  have hh : hits D x n ≤ D.card := card_le_card inter_subset_left
  omega

theorem rad_pos (D : Finset (ZMod L)) (x : ZMod L) : 0 < rad D x := Nat.add_pos_left (by decide) _

theorem rad_bound (D : Finset (ZMod L)) (x : ZMod L) : rad D x ≤ 1 + 16 * D.card := by
  have := excess_bound D x
  unfold rad
  omega

theorem rad_up (h : rad D x = 1) : x ∉ D := by
  intro hx
  have hh := hit_excess D x 0
  have hp : 0 < hits D x 0 := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩
  unfold rad at h
  omega

theorem few_hits (D : Finset (ZMod L)) (x : ZMod L) :
    8 * hits D x (rad D x) ≤ rad D x := by
  have := hit_excess D x (rad D x)
  unfold rad at *
  omega

theorem rad_close (h : arc x y ≤ 2 * rad D x) :
    rad D x ≤ 3 * rad D y ∧ rad D y ≤ 3 * rad D x := by
  have h1 := excess_lip D x y
  have h2 := excess_lip D y x
  rw [arc_symm y] at h2
  unfold rad at *
  omega

theorem rad_next (D : Finset (ZMod L)) (x : ZMod L) :
    rad D (x+1) ≤ rad D x + 1 ∧ rad D x ≤ rad D (x+1) + 1 := by
  have h := arc_one x
  have h1 := excess_lip D x (x+1)
  have h2 := excess_lip D (x+1) x
  rw [arc_symm x] at h1
  unfold rad
  omega

theorem bad_near (hx : rad D x ≠ 1) (h : arc x y ≤ 2 * rad D x) : y ∈ bad D := by
  simp only [bad,mem_filter,mem_univ,true_and]
  have := excess_lip D x y
  unfold rad at *
  omega

/-- Pick a largest witness, pay for twice its radius, and delete the used spins. -/
theorem pack_disks (S D : Finset (ZMod L)) (r : ZMod L → ℕ)
    (h : ∀ x ∈ S, r x < 1024 * hits D x (r x)) :
    S.card ≤ 4096 * D.card := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    obtain he|hne := S.eq_empty_or_nonempty
    · simp [he]
    obtain ⟨x,hx,hm⟩ := S.exists_max_image r hne
    let A := disk x (r x)
    let B := disk x (2*r x)
    have hs : S \ B ⊂ S := by
      exact ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hx)).2 (by simp [B])⟩
    have hh (y) (hy : y ∈ S \ B) : r y < 1024 * hits (D \ A) y (r y) := by
      obtain ⟨hy',ho⟩ := mem_sdiff.mp hy
      have out : ¬ arc x y ≤ 2*r x := mt mem_disk.mpr ho
      apply (h y hy').trans_le
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro z hz
      obtain ⟨hd,hz⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hd,?_⟩,hz⟩
      intro hi
      have hl := arc_tri x z y
      rw [arc_symm z y] at hl
      have h1 := mem_disk.mp hz
      have h2 := mem_disk.mp hi
      have h3 := hm y hy'
      omega
    have hind := ih _ hs (D \ A) hh
    have hb : (S ∩ B).card ≤ 2*(2*r x+1) :=
      (card_le_card inter_subset_right).trans (disk_card _ _)
    have ht : r x < 1024 * (D ∩ A).card := h x hx
    have := card_sdiff_add_card_inter D A
    have := card_sdiff_add_card_inter S B
    omega

theorem bad_card (D : Finset (ZMod L)) : (bad D).card ≤ 4096 * D.card := by
  choose r hr using excess_witness D
  apply pack_disks _ _ r
  intro x hx
  have hh := (mem_filter.mp hx).2
  rw [hr x] at hh
  omega

end Nagaoka
