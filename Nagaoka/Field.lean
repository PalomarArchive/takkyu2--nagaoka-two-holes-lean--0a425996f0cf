module

public import Nagaoka.Average

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ} {X : Type} [DecidableEq X]

def FieldUp (F : FieldAt X) : Prop := ∀ x D, x ∈ D → F x D = 0
def FieldWeight (m : ℕ) (F : FieldAt X) : Prop := ∀ x D, D.card ≠ m → F x D = 0

def rail (b : Bool) (j i : ZMod L) := grid b (i,j)

theorem rail_inj (b : Bool) (j : ZMod L) : Function.Injective (rail b j) :=
  fun _ _ he => congrArg Prod.fst ((grid b).injective he)

theorem rail_switch (b : Bool) (i j : ZMod L) : rail (!b) i j = rail b j i := grid_flip b j i

theorem rail_step (b : Bool) (j i : ZMod L) : rail b j i + axis b = rail b j (i+1) :=
  grid_step _ _ _

theorem rail_across (b : Bool) (j i : ZMod L) : rail b j i + axis (!b) = rail b (j+1) i :=
  grid_cross _ _ _

def band (hL : 2 ≤ L) (b : Bool) (j : ZMod L) : Strip L (Site L) where
  u := rail b j
  v := rail b (j+1)
  iu := rail_inj _ _
  iv := rail_inj _ _
  sep := by
    have : Fact (1 < L) := ⟨hL⟩
    intro i k he
    have hj : j = j+1 := congrArg Prod.snd ((grid b).injective he)
    simp at hj

variable [NeZero L]

def stripMass [Fintype X] (u : ZMod L → X) (F : FieldAt X) := ∑ D, l2 (line u F D)
def stripEnergy [Fintype X] (u : ZMod L → X) (F : FieldAt X) := ∑ D, rowEnergy u F D

def bulk (F : FieldAt (Site L)) := ∑ x, ∑ D, normSq (F x D)
def flow (b : Bool) (F : FieldAt (Site L)) := ∑ x, edgeSum F x (x+axis b)
def fieldDev (b : Bool) (F : FieldAt (Site L)) :=
  ∑ j, ∑ D, dev (line (rail b j) F D)

theorem bulk_nonneg (F : FieldAt (Site L)) : 0 ≤ bulk F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

theorem flow_nonneg (b : Bool) (F : FieldAt (Site L)) : 0 ≤ flow b F :=
  sum_nonneg fun _ _ => edgeSum_nonneg _ _ _

theorem stripMass_sum (b : Bool) (F : FieldAt (Site L)) :
    ∑ j, stripMass (rail b j) F = bulk F := by
  unfold bulk
  rw [← sum_grid b]
  exact sum_congr rfl fun _ _ => sum_comm

theorem stripEnergy_eq [Fintype X] (u : ZMod L → X) (F : FieldAt X) :
    stripEnergy u F = ∑ i, edgeSum F (u i) (u (i+1)) := sum_comm

theorem stripEnergy_sum (b : Bool) (F : FieldAt (Site L)) :
    ∑ j, stripEnergy (rail b j) F = flow b F := by
  simp only [stripEnergy_eq,← rail_step]
  exact sum_grid b (fun x => edgeSum F x (x+axis b))

theorem sum_band (hL : 2 ≤ L) (b : Bool) (F : FieldAt (Site L)) :
    ∑ j, (band hL b j).bill F ≤ 40 * (flow b F + flow (!b) F) := by
  let e := fun j i => edgeSum F (rail b j i) (rail b j (i+1))
  let f := fun j i => edgeSum F (rail b j i) (rail b (j+1) i)
  have he : ∑ j, ∑ i, e j i = flow b F := by
    simpa only [stripEnergy_eq] using stripEnergy_sum b F
  have hf : ∑ j, ∑ i, f j i = flow (!b) F := by
    simp only [f,← rail_across]
    exact sum_grid b (fun x => edgeSum F x (x+axis (!b)))
  have he' : ∑ j, ∑ i, e (j+1) i = flow b F :=
    (Equiv.sum_comp (Equiv.addRight (1:ZMod L)) (fun j => ∑ i, e j i)).trans he
  have hf' : ∑ j, ∑ i, f j (i+1) = flow (!b) F :=
    (sum_congr rfl (fun j _ => Equiv.sum_comp (Equiv.addRight (1:ZMod L)) (f j))).trans hf
  calc
    _ ≤ ∑ j, ∑ i, (e j i + f j i + e (j+1) i +
          18 * ((f j i + e j i) + (f j (i+1) + e (j+1) i))) := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      simp only [Strip.charge,sum_add_distrib]
      exact add_le_add le_rfl (paired_sum F ((band hL b j).four hL i))
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib,he,hf,he',hf']
      linarith only [flow_nonneg b F,flow_nonneg (!b) F]

theorem spin_count (b : Bool) (D : Finset (Site L)) :
    ∑ j, (spinRow (rail b j) D).card = D.card := by
  have he j : (spinRow (rail b j) D).card =
      ∑ i, if rail b j i ∈ D then (1:ℕ) else 0 := by
    rw [← sum_filter]; simp [spinRow]
  simp only [he]
  rw [show (∑ j, ∑ i, if rail b j i ∈ D then (1:ℕ) else 0) =
    ∑ x, if x ∈ D then (1:ℕ) else 0 from sum_grid b (fun x => if x ∈ D then (1:ℕ) else 0)]
  simp

end Nagaoka
