module

public import Nagaoka.Sharp

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {r : ℕ}

/-- Mark a whole row when it cannot be used for the sharp estimate at scale r. -/
def marked (r : ℕ) (A : Finset (ZMod L)) := if r < A.card then univ else bad A

def widened (A : Finset (ZMod L)) := A ∪ A.image (· + 1)

theorem marked_mono {A B : Finset (ZMod L)} (hab : A ⊆ B) : marked r A ⊆ marked r B := by
  unfold marked
  split_ifs with h k k
  · exact Subset.rfl
  · exact False.elim (k (h.trans_le (card_le_card hab)))
  · exact subset_univ _
  intro i hi
  have he : excess A i ≤ excess B i := by
    apply le_trans (excess_le (a:=0) (b:=0) (x:=i) (y:=i) (D:=A) (E:=B) ?_)
    · simp
    intro n
    rw [add_zero,add_zero]
    exact card_le_card (inter_subset_inter hab Subset.rfl)
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le he⟩

theorem widened_slide {i : ZMod L} {A : Finset (ZMod L)} {n : ℕ}
    (hn : n < L) (hi : i ∉ A) :
    A ⊆ widened ((slide id i n).finsetCongr A) := by
  intro j hj
  have hm := (move_mem (slide id i n) j A).mpr hj
  rcases slide_tile hn (show j ≠ i from fun he => hi (he ▸ hj)) with he|he
  · exact mem_union_left _ (he ▸ hm)
  · exact mem_union_right _ (mem_image.mpr ⟨_,hm,he⟩)

theorem back_inj (i : ZMod L) (hr : r ≤ L) :
    Set.InjOn (fun n : ℕ => i - (n:ZMod L)) ↑(range r) := by
  intro n hn k hk he
  exact offset_inj i ((mem_range.mp hn).trans_le hr) ((mem_range.mp hk).trans_le hr)
    (congrArg (i + ·) (sub_right_inj.mp he))

theorem marked_offsets (i : ZMod L) (A : Finset (ZMod L)) (hr : r ≤ L) :
    (∑ n ∈ range r, if i - n ∈ marked r (widened A) then 1 else 0) ≤
    8192 * min r A.card := by
  let S := (range r).filter fun n : ℕ => i - n ∈ marked r (widened A)
  have hs : S.card ≤ r := (card_le_card (filter_subset _ _)).trans_eq (card_range r)
  have hp : S.card ≤ (marked r (widened A)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => i - (n:ZMod L))
    · exact fun _ hn => (mem_filter.mp hn).2
    · exact (back_inj i hr).mono (by exact_mod_cast filter_subset _ _)
  have ha : (widened A).card ≤ A.card + A.card :=
    (card_union_le _ _).trans (add_le_add le_rfl card_image_le)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  change S.card ≤ _
  unfold marked at hp
  split at hp <;> have := bad_card (widened A) <;> omega

theorem back_sum (i : ZMod L) (hr : r ≤ L) (f : ZMod L → ℕ) :
    ∑ n ∈ range r, f (i-n) ≤ ∑ j, f j := by
  rw [← sum_image (back_inj i hr)]
  exact sum_le_sum_of_subset (subset_univ _)

end Nagaoka
