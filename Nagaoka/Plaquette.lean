module

public import Nagaoka.Squares

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

/-- One moving vacancy. All fixed labels are parameters. -/
abbrev FieldAt (X : Type) := X → Finset X → ℂ

variable {X : Type} [DecidableEq X]

def bondCost (F : FieldAt X) (a b : X) (D : Finset X) : ℝ :=
  normSq (F b (exchange a b D) - F a D)

def squareLoop (h a b c : X) : Equiv.Perm (Finset X) :=
  (((exchange h a).trans (exchange a b)).trans (exchange b c)).trans (exchange c h)

def loopCost (F : FieldAt X) (h a b c : X) (D : Finset X) : ℝ :=
  normSq (F h (squareLoop h a b c D) - F h D)

def swapCost (F : FieldAt X) (h a b : X) (D : Finset X) : ℝ :=
  normSq (F h (exchange a b D) - F h D)

def pairedCost (F : FieldAt X) (h a b c : X) (D : Finset X) : ℝ :=
  normSq (F c (exchange h c (exchange a b D)) - F h D)

/-- The vacancy starts at h and visits a, b, c in order. -/
structure Four (h a b c : X) : Prop where
  ha : h ≠ a
  hb : h ≠ b
  hc : h ≠ c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

variable {h a b c : X}

theorem Four.turn (q : Four h a b c) (D : Finset X) :
    squareLoop h a b c D = exchange a b (exchange a c D) := by
  ext t
  simp only [squareLoop, Equiv.trans_apply,mem_exchange]
  have ne {i j k : X} (hi : k ≠ i) (hj : k ≠ j) := Equiv.swap_apply_of_ne_of_ne hi hj
  by_cases th : t = h
  · simp [th,ne q.ha q.hb,ne q.ha q.hc]
  by_cases ta : t = a
  · simp [ta,ne q.ac q.ha.symm,ne q.ab q.ac,ne q.hb.symm q.ab.symm,
      ne q.ab.symm q.bc]
  by_cases tb : t = b
  · simp [tb,ne q.bc q.hb.symm,ne q.ac.symm q.bc.symm,ne q.hc.symm q.ac.symm]
  by_cases tc : t = c
  · simp [tc,ne q.hb q.hc,ne q.ha q.hb,ne q.ac.symm q.bc.symm]
  simp only [ne tc th,ne tb tc,ne ta tb,ne th ta,ne ta tc]

/-- With two spin values, if a and b differ then c matches one of them.
Use the same orientation starting at the exchanged configuration in the second case. -/
theorem swap_le_loops (q : Four h a b c) (F : FieldAt X) (D : Finset X) :
    swapCost F h a b D ≤ loopCost F h a b c D +
      loopCost F h a b c (exchange a b D) := by
  unfold swapCost loopCost
  by_cases hab : a ∈ D ↔ b ∈ D
  · rw [exchange_of_same hab,sub_self,map_zero]
    exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  by_cases hac : a ∈ D ↔ c ∈ D
  · apply le_add_of_le_of_nonneg _ (normSq_nonneg _)
    rw [q.turn,exchange_of_same hac]
  have hbc : a ∈ exchange a b D ↔ c ∈ exchange a b D := by
    rw [mem_exchange,mem_exchange,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne q.ac.symm q.bc.symm]
    tauto
  apply le_add_of_nonneg_of_le (normSq_nonneg _)
  rw [q.turn, exchange_of_same hbc,exchange_exchange,flip_sq]

theorem loop_edges (F : FieldAt X) (h a b c : X) (D : Finset X) :
    loopCost F h a b c D ≤ 4 *
    ((bondCost F h a D + bondCost F a b (exchange h a D)) +
    (bondCost F b c (exchange a b (exchange h a D)) +
    bondCost F c h (exchange b c (exchange a b (exchange h a D))))) := by
  let D1 := exchange h a D
  let D2 := exchange a b D1
  let D3 := exchange b c D2
  let D4 := exchange c h D3
  have p := compare_three (F h D4) (F b D2) (F h D)
  have r := compare_three (F h D4) (F c D3) (F b D2)
  have t := compare_three (F b D2) (F a D1) (F h D)
  change normSq (F h D4 - F h D) ≤ 4 * ((normSq (F a D1 - F h D) + normSq (F b D2 - F a D1)) +
    (normSq (F c D3 - F b D2) + normSq (F h D4 - F c D3)))
  linarith only [p,r,t]

variable [Fintype X]

def edgeSum (F : FieldAt X) (a b : X) := ∑ D, bondCost F a b D

theorem edgeSum_nonneg (F : FieldAt X) (a b : X) : 0 ≤ edgeSum F a b :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem edge_reverse (F : FieldAt X) (a b : X) : edgeSum F b a = edgeSum F a b := by
  refine Fintype.sum_equiv (exchange a b) _ _ fun D => ?_
  rw [bondCost,bondCost,exchange_comm b a,exchange_exchange,flip_sq]

theorem sum_exchange {A : Type} [AddCommMonoid A] (a b : X) (f : Finset X → A) :
    ∑ D, f (exchange a b D) = ∑ D, f D := Equiv.sum_comp (exchange a b) f

theorem loop_sum (F : FieldAt X) (h a b c : X) :
    ∑ D, loopCost F h a b c D ≤ 4 *
    ((edgeSum F a h + edgeSum F a b) + (edgeSum F b c + edgeSum F h c)) := by
  have ht := sum_le_sum (s := univ) fun D _ => loop_edges F h a b c D
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_exchange h a (bondCost F a b),
    sum_exchange h a (fun D => bondCost F b c (exchange a b D)),sum_exchange a b (bondCost F b c),
    sum_exchange h a (fun D => bondCost F c h (exchange b c (exchange a b D))),
    sum_exchange a b (fun D => bondCost F c h (exchange b c D)),sum_exchange b c (bondCost F c h)] at ht
  rw [edge_reverse F c h,edge_reverse F h a]
  exact ht

theorem paired_sum (F : FieldAt X) (q : Four h a b c) :
    ∑ D, pairedCost F h a b c D ≤
    18 * ((edgeSum F a h + edgeSum F a b) + (edgeSum F b c + edgeSum F h c)) := by
  have h1 := sum_le_sum (s := univ) fun D _ => swap_le_loops q F D
  rw [sum_add_distrib,sum_exchange a b (loopCost F h a b c)] at h1
  have h2 : ∑ D, pairedCost F h a b c D ≤
      ∑ D, 2 * (bondCost F h c (exchange a b D) + swapCost F h a b D) :=
    sum_le_sum fun D _ => compare_three (F c (exchange h c (exchange a b D)))
      (F h (exchange a b D)) (F h D)
  rw [← mul_sum,sum_add_distrib,sum_exchange a b (bondCost F h c)] at h2
  change _ ≤ 2 * (edgeSum F h c + _) at h2
  linarith only [h1,h2,loop_sum F h a b c, edgeSum_nonneg F a h, edgeSum_nonneg F a b,
    edgeSum_nonneg F b c]

end Nagaoka
