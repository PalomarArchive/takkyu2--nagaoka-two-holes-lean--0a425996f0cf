module

public import Nagaoka.SpinModel
public import Nagaoka.Dirichlet

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X] [DecidableEq X] {f g : Wave X}
    {x y : X} {D : Finset X} {m : ℕ}

def occupied (x y : X) : Finset X := (univ.erase x).erase y

@[simp] theorem mem_occupied {z : X} : z ∈ occupied x y ↔ z ≠ y ∧ z ≠ x := by
  simp [occupied]

theorem Legal.subset (h : Legal x y D) : D ⊆ occupied x y := by
  intro i hi
  exact mem_occupied.mpr ⟨fun e => h.2.2 (e ▸ hi), fun e => h.2.1 (e ▸ hi)⟩

omit [Fintype X] [DecidableEq X] in
theorem Legal.of_subset (h : Legal x y D) {E : Finset X} (hs : E ⊆ D) : Legal x y E :=
  ⟨h.1, fun hx => h.2.1 (hs hx), fun hy => h.2.2 (hs hy)⟩

theorem Legal.ins (h : Legal x y D) {i : X} (hi : i ∈ occupied x y) :
    Legal x y (insert i D) := by
  obtain ⟨hy,hx⟩ := mem_occupied.mp hi
  exact ⟨h.1,by simp [hx.symm,h.2.1],by simp [hy.symm,h.2.2]⟩

theorem Legal.card (h : Legal x y D) :
    (occupied x y).card + 2 = Fintype.card X := by
  have h1 := card_erase_add_one (mem_univ x)
  have h2 := card_erase_add_one (show y ∈ univ.erase x by simp [h.1.symm])
  rw [card_univ] at h1
  unfold occupied
  omega

theorem Physical.raise (hg : Physical g) : Physical (Nagaoka.raise g) := by
  constructor
  · intro x y D
    rw [Nagaoka.raise,Nagaoka.raise,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ D <;> simp only [h, ite_true, ite_false, neg_zero, hg.1 x y]
  · intro x y D h
    refine sum_eq_zero fun i _ => ?_
    have he := hg.2 x y (insert i D) (fun hi => h (hi.of_subset (subset_insert _ _)))
    simp [he]

theorem lower_apply (g : Wave X) (h : Legal x y D) :
    lower g x y D = ∑ i ∈ D, g x y (D.erase i) := by
  simp only [lower,restrict,h,ite_true,Fintype.sum_ite_mem]

theorem Physical.lower (hg : Physical g) : Physical (Nagaoka.lower g) := by
  constructor
  · intro x y D
    by_cases h : Legal x y D
    · rw [lower_apply _ h, lower_apply _ h.symm, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => hg.1 x y _
    · have hs : ¬Legal y x D := fun hy => h hy.symm
      simp [Nagaoka.lower,restrict,h,hs]
  · intro x y D h
    simp [Nagaoka.lower,restrict,h]

theorem raise_apply (hg : Physical g) (x y : X) (D : Finset X) :
    raise g x y D = ∑ i ∈ occupied x y \ D, g x y (insert i D) := by
  simp only [raise,sdiff_eq_filter,sum_filter]
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
  · intro i hi
    have h := (mem_sdiff.mp hi).2
    have h0 := hg.2 x y (insert i D) (fun hl => h (hl.subset (mem_insert_self _ _)))
    simp [h0]
  · intro i _
    by_cases hi : i ∈ D <;> simp [hi]

theorem raise_smul (r : ℝ) (g : Wave X) : raise (r • g) = r • raise g := by
  funext x y D
  simp only [raise,Pi.smul_apply,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem lower_smul (r : ℝ) (g : Wave X) : lower (r • g) = r • lower g := by
  funext x y D
  by_cases h : Legal x y D
  · simp only [Pi.smul_apply,lower_apply _ h,Finset.smul_sum]
  · simp [lower,restrict,h]

theorem raise_add (f g : Wave X) : raise (f + g) = raise f + raise g := by
  funext x y D
  simp only [raise,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp

theorem raise_sub (f g : Wave X) : raise (f - g) = raise f - raise g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, raise_add, raise_smul, neg_one_smul, sub_eq_add_neg]

theorem Weight.raise (hg : Weight (m+1) g) : Weight m (Nagaoka.raise g) := by
  intro x y D h
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ D
  · simp [hi]
  · simpa only [hi,ite_false] using
      hg x y (insert i D) (by rw [card_insert_of_notMem hi]; omega)

theorem Weight.raise_zero (hg : Weight 0 g) : Nagaoka.raise g = 0 := by
  funext x y D
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ D
  · simp [hi]
  · simpa only [hi,ite_false] using
      hg x y (insert i D) (by rw [card_insert_of_notMem hi]; omega)

theorem comm_apply (hg : Physical g) (h : Legal x y D) :
    raise (lower g) x y D - lower (raise g) x y D =
    (2 * zValue X D.card) • g x y D := by
  let U := occupied x y \ D
  have ha (i : X) (hi : i ∈ U) : lower g x y (insert i D) =
      g x y D + ∑ j ∈ D, g x y (insert i (D.erase j)) := by
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    rw [lower_apply _ (h.ins hi'), sum_insert hn, erase_insert hn]
    exact congrArg (g x y D + ·) (sum_congr rfl fun j hj => by
      rw [erase_insert_of_ne (show i ≠ j from fun e => hn (e.symm ▸ hj))])
  have hb (j : X) (hj : j ∈ D) : raise g x y (D.erase j) =
      g x y D + ∑ i ∈ U, g x y (insert i (D.erase j)) := by
    rw [raise_apply hg, sdiff_erase (h.subset hj), sum_insert (show j ∉ U by simp [U,hj]),
      insert_erase hj]
  rw [raise_apply hg.lower, lower_apply _ h, sum_congr rfl ha, sum_congr rfl hb,
    sum_add_distrib, sum_add_distrib, sum_comm (s := U) (t := D), sum_const, sum_const]
  have hc : (U.card : ℂ) - (D.card : ℂ) = ((2 * zValue X D.card : ℝ) : ℂ) := by
    have hcard : U.card + D.card + 2 = Fintype.card X := by
      rw [← h.card, show U.card = _ from card_sdiff_of_subset h.subset,
        Nat.sub_add_cancel (card_le_card h.subset)]
    unfold zValue
    rw [← hcard]
    push_cast
    ring
  rw [Complex.real_smul, ← hc, sub_mul, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Flip just one bit of the down-spin set. -/
def toggle (i : X) : Equiv.Perm (Finset X) :=
  Function.Involutive.toPerm (fun D => if i ∈ D then D.erase i else insert i D) (by
    intro D
    by_cases h : i ∈ D
    · simp [h]
    · simp [h])

omit [Fintype X] in
theorem toggle_apply (i : X) (D : Finset X) :
    toggle i D = if i ∈ D then D.erase i else insert i D := rfl

theorem adj_raise (hf : Physical f) (g : Wave X) :
    pair (raise f) g = pair f (lower g) := by
  let l : Wave X := fun x y D => ∑ i, if i ∈ D then g x y (D.erase i) else 0
  have he : pair f (lower g) = pair f l := by
    rw [pair_comm, pair_comm f l]
    exact pair_restrict hf l
  rw [he]
  simp only [pair,raise,l,sum_mul,map_sum,mul_sum,Complex.re_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext y
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext y
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (toggle i) _ _ fun D => ?_
  by_cases hi : i ∈ D
  · simp [hi,toggle_apply]
  · simp [hi,toggle_apply]

end Nagaoka
