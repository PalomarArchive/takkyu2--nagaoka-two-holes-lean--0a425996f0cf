module

public import Nagaoka.Column

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} [NeZero L] {r m : ℕ} {F : FieldAt (Site L)}

def markedMass (r : ℕ) (u : ZMod L → Site L) (F : FieldAt (Site L)) (D : Finset (Site L)) :=
  ∑ i ∈ marked r (spinRow u D), normSq (line u F D i)

def tally (r : ℕ) (u : ZMod L → Site L) (z : Node L (Site L)) :=
  min r (spinRow u z.2).card

theorem along_row (u : ZMod L → Site L) (hu : Function.Injective u)
    (hr : r ≤ L) (hf : FieldUp F) :
    (r:ℝ) * ∑ D, markedMass r u F D ≤
      2 * ((r:ℝ)^3 * stripEnergy u F + 8192 * portion u F (tally r u)) := by
  let p := fun z : Node L (Site L) => if z.1 ∈ marked r (spinRow u z.2) then 1 else 0
  let v := fun (n : ℕ) (z : Node L (Site L)) =>
    if z.1 - n ∈ marked r (widened (spinRow u z.2)) then 1 else 0
  have hb : ∀ z, p z ≤ 1 := fun z => by unfold p; split <;> omega
  have hp : ∀ n < r, ∀ z, atNode u F z ≠ 0 → p z ≤ v n (walk u n z) := by
    intro n hn z hz
    have hi : z.1 ∉ spinRow u z.2 := fun h => hz (hf _ _ (mem_spinRow.mp h))
    have hs := marked_mono (r:=r) (widened_slide (hn.trans_le hr) hi)
    simp only [p,v,walk,relocate,Equiv.coe_fn_mk,add_sub_cancel_right,spinRow_slide hu]
    split
    next h => rw [ite_eq_left (hs h)]
    next => exact Nat.zero_le _
  have he := portion_bound (q:=fun z => 8192 * tally r u z) u F hb v hp
    (fun z _ => marked_offsets z.1 (spinRow u z.2) hr)
  have h1 : portion u F p = ∑ D, markedMass r u F D := by
    rw [portion,Fintype.sum_prod_type,sum_comm]
    simp [markedMass,line,atNode,p,ite_mul]
  have h2 : portion u F (fun z => 8192 * tally r u z) = 8192 * portion u F (tally r u) := by
    simp only [portion,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_sum]
  rwa [h1,h2,Nat.cast_one,one_mul] at he

def columnTally (b : Bool) (r : ℕ) (z : Node L (Site L)) :=
  min r (spinRow (rail b z.1) z.2).card

theorem along_column (b : Bool) (i : ZMod L) (hr : r ≤ L) (hf : FieldUp F)
    (hw : FieldWeight m F) :
    (r:ℝ) * portion (rail (!b) i) F (columnTally b r) ≤
      2 * ((r:ℝ)^4 * stripEnergy (rail (!b) i) F + m * stripMass (rail (!b) i) F) := by
  let u := rail (!b) i
  let v := fun (n : ℕ) (z : Node L (Site L)) => (spinRow (rail b (z.1-(n:ZMod L))) z.2).card
  have hp : ∀ n < r, ∀ z, atNode u F z ≠ 0 → columnTally b r z ≤ v n (walk u n z) := by
    intro n _ z hz
    have hi : u z.1 ∉ z.2 := fun h => hz (hf _ _ h)
    have h : (walk u n z).1 - n = z.1 := add_sub_cancel_right _ _
    unfold v
    rw [h]
    exact (min_le_right _ _).trans (card_le_card (walk_row b i z n hi))
  have hq : ∀ z, atNode u F z ≠ 0 → ∑ n ∈ range r, v n z ≤ m := by
    intro z hz
    have hm : z.2.card = m := by_contra fun h => hz (hw _ _ h)
    exact (back_sum z.1 hr (fun j => (spinRow (rail b j) z.2).card)).trans_eq
      ((spin_count b z.2).trans hm)
  have he := portion_bound (q:=fun _ => m) u F (fun z => min_le_left r
    (spinRow (rail b z.1) z.2).card) v hp hq
  have h1 : portion u F (fun _ => m) = m * stripMass u F := by
    rw [portion,← mul_sum,Fintype.sum_prod_type,sum_comm]
    rfl
  rwa [h1,← pow_succ'] at he

theorem tally_eq (b : Bool) (r : ℕ) (F : FieldAt (Site L)) :
    ∑ j, portion (rail b j) F (tally r (rail b j)) =
    ∑ i, portion (rail (!b) i) F (columnTally b r) := by
  simp only [portion,Fintype.sum_prod_type,tally,columnTally,atNode,rail_switch]
  exact sum_comm

def exceptional (b : Bool) (r : ℕ) (F : FieldAt (Site L)) :=
  ∑ j, ∑ D, markedMass r (rail b j) F D

/-- Two independent displacements. Each stage is measured in the actual spin transport.
The multiplicity at the intermediate point is capped at r before the second walk. -/
theorem exceptional_mass (b : Bool) (hr : r ≤ L) (hr' : 0 < r) (hf : FieldUp F)
    (hw : FieldWeight m F) :
    exceptional b r F ≤ 32768 * ((r:ℝ)^2 * (flow b F + flow (!b) F) +
      ((m:ℝ)/(r:ℝ)^2) * bulk F) := by
  have h := sum_le_sum (s:=univ) fun j _ => along_row (rail b j) (rail_inj b j) hr hf
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,stripEnergy_sum,tally_eq] at h
  have k := sum_le_sum (s:=univ) fun i _ => along_column b i hr hf hw
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,stripEnergy_sum,stripMass_sum] at k
  apply (mul_le_mul_iff_right₀ (show 0 < (r:ℝ)^2 by positivity)).mp
  unfold exceptional
  apply le_trans (b:=32768 * ((r:ℝ)^4 * (flow b F + flow (!b) F) + m * bulk F))
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) r),k,
      mul_nonneg (show (0:ℝ) ≤ (r:ℝ)^4 by positivity) (flow_nonneg b F)]
  · apply le_of_eq
    field_simp

end Nagaoka
