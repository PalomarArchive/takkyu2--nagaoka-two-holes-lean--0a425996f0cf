module

public import Nagaoka.Slide

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} {X : Type}

def arc (x y : ZMod L) : ℕ := min (x-y).val (y-x).val

theorem arc_symm (x y : ZMod L) : arc x y = arc y x := min_comm _ _

@[simp] theorem arc_self (x : ZMod L) : arc x x = 0 := by simp [arc]

@[simp] theorem arc_zero (x y : ZMod L) : arc x y = 0 ↔ x = y := by
  unfold arc
  have h := ZMod.val_eq_zero (x-y)
  have h' := ZMod.val_eq_zero (y-x)
  rw [sub_eq_zero] at h h'
  by_cases he : x = y
  · simp [he]
  have hc := mt h.mp he
  have hd := mt h'.mp (Ne.symm he)
  exact iff_of_false (by omega) he

theorem arc_move (x : ZMod L) (n : ℕ) : arc (x+(n:ZMod L)) x ≤ n := by
  unfold arc
  rw [add_sub_cancel_left,ZMod.val_natCast]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

theorem arc_one (x : ZMod L) : arc (x+1) x ≤ 1 := by simpa using arc_move x 1

variable [NeZero L]

theorem arc_lt (x y : ZMod L) : arc x y < L := (min_le_left _ _).trans_lt (ZMod.val_lt _)

theorem arc_sub (x y : ZMod L) : arc x y ≤ x.val + y.val := by
  rcases le_total x.val y.val with h|h
  · unfold arc; rw [ZMod.val_sub h]; omega
  · unfold arc; rw [ZMod.val_sub h]; omega

theorem arc_tri (x y z : ZMod L) : arc x z ≤ arc x y + arc y z := by
  have h1 := ZMod.val_add_le (x-y) (y-z)
  have h2 := ZMod.val_add_le (z-y) (y-x)
  rw [sub_add_sub_cancel] at h1 h2
  have h3 := arc_sub (x-y) (z-y)
  have h4 := arc_sub (y-x) (y-z)
  unfold arc at *
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h3
  rw [show y-x-(y-z) = z-x by abel,show y-z-(y-x) = x-z by abel] at h4
  omega

def disk (x : ZMod L) (n : ℕ) : Finset (ZMod L) := univ.filter fun y => arc x y ≤ n

@[simp] theorem mem_disk {x y : ZMod L} {n : ℕ} : y ∈ disk x n ↔ arc x y ≤ n := by simp [disk]

def offsets (x : ZMod L) (n : ℕ) := (range n).image fun k : ℕ => x + k

theorem offsets_card (x : ZMod L) {n : ℕ} (hn : n ≤ L) : (offsets x n).card = n := by
  rw [offsets,card_image_of_injOn,card_range]
  exact fun _ ha _ hb he => offset_inj x ((mem_range.mp ha).trans_le hn)
    ((mem_range.mp hb).trans_le hn) he

omit [NeZero L] in
theorem offsets_in {x y : ZMod L} {n : ℕ} (hy : y ∈ offsets x (n+1)) : arc x y ≤ n := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  rw [arc_symm]
  exact (arc_move x k).trans (Nat.le_of_lt_succ (mem_range.mp hk))

theorem disk_card (x : ZMod L) (n : ℕ) : (disk x n).card ≤ 2*(n+1) := by
  let pos := offsets x (n+1)
  let neg := (range (n+1)).image fun k : ℕ => x - k
  have h : disk x n ⊆ pos ∪ neg := by
    intro y hy
    have ha := mem_disk.mp hy
    unfold arc at ha
    rcases min_le_iff.mp ha with hp|hp
    · exact mem_union_right _ (mem_image.mpr ⟨(x-y).val,mem_range.mpr (by omega),
        by rw [ZMod.natCast_zmod_val,sub_sub_cancel]⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(y-x).val,mem_range.mpr (by omega),
        by rw [ZMod.natCast_zmod_val,add_sub_cancel]⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    ((add_le_add card_image_le card_image_le).trans_eq (by rw [card_range,two_mul])))

def spinRow [DecidableEq X] (u : ZMod L → X) (D : Finset X) := univ.filter fun i => u i ∈ D

@[simp] theorem mem_spinRow [DecidableEq X] {u : ZMod L → X} {D : Finset X} {i : ZMod L} :
    i ∈ spinRow u D ↔ u i ∈ D := by simp [spinRow]

end Nagaoka
