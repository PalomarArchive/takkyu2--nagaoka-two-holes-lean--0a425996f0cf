module

public import Nagaoka.Pairs
public import Nagaoka.Poincare

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L]

theorem offsets_sum {A : Type} [AddCommMonoid A] (f : ZMod L → A)
    (x : ZMod L) {n : ℕ} (hn : n ≤ L) :
    ∑ j ∈ offsets x n, f j = ∑ j ∈ range n, f (x+j) := by
  apply sum_image
  exact fun _ ha _ hb he => offset_inj x ((mem_range.mp ha).trans_le hn)
    ((mem_range.mp hb).trans_le hn) he

theorem cyclic_sum {A : Type} [AddCommMonoid A] (f : ZMod L → A) :
    ∑ j ∈ range L, f (j:ZMod L) = ∑ x, f x := by
  have h : offsets (0:ZMod L) L = univ :=
    eq_univ_of_card _ (by rw [offsets_card _ le_rfl,ZMod.card])
  simpa only [h,zero_add] using (offsets_sum f 0 le_rfl).symm

def partialMean (h : ZMod L → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, (h k - avg h)

def primitive (h : ZMod L → ℂ) (x : ZMod L) : ℂ := partialMean h x.val

theorem periodic (h : ZMod L → ℂ) : partialMean h L = 0 := by
  rw [partialMean,sum_sub_distrib,cyclic_sum,← sum_avg h]
  simp only [sum_const,card_univ,ZMod.card,card_range,sub_self]

theorem primitive_step (h : ZMod L → ℂ) (x : ZMod L) :
    primitive h (x+1) - primitive h x = h x - avg h := by
  have he : partialMean h (x+1).val = partialMean h (x.val+1) := by
    have ht : ((x.val+1:ℕ):ZMod L) = x+1 := by rw [Nat.cast_succ,ZMod.natCast_zmod_val]
    have hx := ZMod.val_lt x
    rw [← ht]
    rcases (Nat.succ_le_of_lt hx).eq_or_lt with hx'|hx'
    · change x.val + 1 = L at hx'
      rw [hx',periodic,ZMod.val_natCast,Nat.mod_self]
      simp [partialMean]
    · rw [ZMod.val_natCast_of_lt hx']
  rw [primitive,he,primitive,partialMean,partialMean,sum_range_succ,ZMod.natCast_zmod_val,
    add_sub_cancel_left]

def l2 {I : Type} [Fintype I] (f : I → ℂ) : ℝ := ∑ i, normSq (f i)

theorem l2_nonneg {I : Type} [Fintype I] (f : I → ℂ) : 0 ≤ l2 f :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem dev_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℂ) : dev f ≤ l2 f :=
  (le_add_of_nonneg_left (sum_nonneg fun _ _ => normSq_nonneg _)).trans_eq (variance f)

theorem sparse_sum (h : ZMod L → ℂ) (S : Finset (ZMod L)) (hs : ∀ x ∉ S, h x = 0)
    (A : Finset (ZMod L)) : normSq (∑ x ∈ A, h x) ≤ S.card * l2 h := by
  have he : ∑ x ∈ A ∩ S, h x = ∑ x ∈ A, h x :=
    sum_subset inter_subset_left fun x hx hx' => hs x (fun hh => hx' (mem_inter.mpr ⟨hx,hh⟩))
  rw [← he]
  apply (cauchy_sum _ _).trans
  exact mul_le_mul (by exact_mod_cast (card_le_card (show A ∩ S ⊆ S from inter_subset_right)))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => normSq_nonneg _)
    (sum_nonneg fun _ _ => normSq_nonneg _) (Nat.cast_nonneg _)

theorem partial_mean_le (h : ZMod L → ℂ) {n : ℕ} (hn : n ≤ L) :
    normSq (∑ _ ∈ range n, avg h) ≤ normSq (∑ x, h x) := by
  rw [← sum_avg h,sum_const,sum_const,card_range,card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul,
    normSq_mul,normSq_mul,← ofReal_natCast,← ofReal_natCast,normSq_ofReal,normSq_ofReal]
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  exact_mod_cast Nat.mul_le_mul hn hn

theorem primitive_bound (h : ZMod L → ℂ) (S : Finset (ZMod L)) (hs : ∀ x ∉ S, h x = 0) :
    l2 (primitive h) ≤ 4 * (L:ℝ) * S.card * l2 h := by
  have hu := sparse_sum h S hs univ
  calc
    _ ≤ ∑ _ : ZMod L, 4 * S.card * l2 h := by
      apply sum_le_sum
      intro x _
      have hn := ZMod.val_le x
      have hp := sparse_sum h S hs (offsets 0 x.val)
      rw [offsets_sum h _ hn] at hp
      simp only [zero_add] at hp
      have hq := (partial_mean_le h hn).trans hu
      have ht := compare_three (∑ i ∈ range x.val, h i) 0 (∑ _ ∈ range x.val, avg h)
      rw [sub_zero,zero_sub,normSq_neg] at ht
      rw [primitive,partialMean,sum_sub_distrib]
      linarith only [hp,hq,ht]
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; ring

end Nagaoka
