module

public import Nagaoka.SpinModel
public import Nagaoka.Dirichlet
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem eval_cont (x y : X) (D : Finset X) : Continuous (fun f : Wave X => f x y D) :=
  (continuous_apply D).comp ((continuous_apply y).comp (continuous_apply x))

theorem mass_cont : Continuous (mass (X := X)) :=
  continuous_finsetSum _ fun D _ => continuous_finsetSum _ fun y _ =>
    continuous_finsetSum _ fun x _ => continuous_normSq.comp (eval_cont x y D)

omit [Fintype X] in
theorem closed_physical : IsClosed {f : Wave X | Physical f} := by
  simp only [Physical, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun D =>
      isClosed_eq (eval_cont y x D) (eval_cont x y D).neg)
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun D =>
      isClosed_iInter fun _ => isClosed_eq (eval_cont x y D) continuous_const)

theorem compact_units : IsCompact (units X) := by
  have hc : IsClosed (units X) := closed_physical.inter (isClosed_eq mass_cont continuous_const)
  refine (isCompact_closedBall (0 : Wave X) 1).of_isClosed_subset hc ?_
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun D => ?_
  have h : normSq (g x y D) ≤ 1 := (point_le_mass g x y D).trans_eq hg.2
  rw [← Complex.sq_norm] at h
  nlinarith

variable [DecidableEq X]

theorem raise_cont (x y : X) (D : Finset X) :
    Continuous (fun f : Wave X => raise f x y D) := by
  unfold raise
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases h : i ∈ D
  · simp [h, continuous_const]
  · simpa only [h, ite_false] using eval_cont x y (insert i D)

theorem lower_cont (x y : X) (D : Finset X) :
    Continuous (fun f : Wave X => lower f x y D) := by
  unfold lower restrict
  by_cases h : Legal x y D
  · simp only [h, ite_true]
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases hi : i ∈ D
    · simpa only [hi, ite_true] using eval_cont x y (D.erase i)
    · simp [hi, continuous_const]
  · simp [h, continuous_const]

theorem casimir_cont : Continuous (casimir (X := X)) := by
  have hr : Continuous (raise (X := X)) :=
    continuous_pi fun x => continuous_pi fun y => continuous_pi (raise_cont x y)
  refine continuous_pi fun x => continuous_pi fun y => continuous_pi fun D => ?_
  exact ((lower_cont x y D).comp hr).add ((eval_cont x y D).const_smul (zValue X D.card * (zValue X D.card + 1)))

theorem compact_sector (S : ℝ) : IsCompact (sector X S) := by
  have hc : IsClosed (sector X S) :=
    (compact_units (X := X)).isClosed.inter (isClosed_eq (casimir_cont (X := X))
      (continuous_id.const_smul (S * (S + 1))))
  exact compact_units.of_isClosed_subset hc fun _ h => h.1

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem H_cont (x y : Site L) (D : Finset (Site L)) :
    Continuous fun g : Wave (Site L) => H g x y D := by
  by_cases h : Legal x y D
  · simp only [H_apply _ h, around, Pi.add_apply, shift, turn]
    fun_prop
  · simp only [H_blocked _ h]
    exact continuous_const

theorem energy_cont : Continuous (energy (L := L)) :=
  continuous_finsetSum _ fun D _ => continuous_finsetSum _ fun y _ =>
    continuous_finsetSum _ fun x _ => continuous_re.comp
      ((H_cont x y D).mul (continuous_conj.comp (eval_cont x y D)))

theorem minimum {s : Set (Wave (Site L))} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ g ∈ s, energy g = sInf (energy '' s) ∧ ∀ f ∈ s, energy g ≤ energy f := by
  obtain ⟨g,hg,hm⟩ := hs.exists_isMinOn hne energy_cont.continuousOn
  have hl : IsLeast (energy '' s) (energy g) := by
    refine ⟨⟨g,hg,rfl⟩, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact hm hf
  exact ⟨g,hg,hl.csInf_eq.symm,fun _ h => hm h⟩

end Nagaoka
