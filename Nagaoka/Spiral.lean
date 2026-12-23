module

public import Nagaoka.Saturation
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

section
variable {X : Type} [Fintype X] [DecidableEq X] {x y z : X} {D M : Finset X}

theorem legal_iff (hne : x ≠ y) : Legal x y D ↔ D ∈ (occupied x y).powerset := by
  rw [mem_powerset]
  refine ⟨Legal.subset,fun h => ⟨hne,?_,?_⟩⟩
  · exact fun hx => (mem_occupied.mp (h hx)).2 rfl
  · exact fun hy => (mem_occupied.mp (h hy)).1 rfl

omit [Fintype X] in
theorem swap_down (hx : x ∉ D) (hz : z ∈ D) :
    exchange x z D = insert x (D.erase z) := by
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  ext t
  rw [mem_exchange]
  by_cases ht : t = x
  · simp [ht,hz]
  by_cases ht' : t = z
  · simp [ht',hx,hxz.symm]
  rw [Equiv.swap_apply_of_ne_of_ne ht ht']
  simp [ht,ht']

omit [Fintype X] in
theorem toggle_mem (hz : z ∈ M) : toggle z D ∈ M.powerset ↔ D ∈ M.powerset := by
  rw [mem_powerset,mem_powerset,toggle_apply]
  by_cases h : z ∈ D
  · simp only [h,ite_true]
    exact ⟨fun H => (insert_erase h) ▸ insert_subset hz H,
      fun H => (erase_subset _ _).trans H⟩
  · simp [h,insert_subset_iff,hz]

omit [Fintype X] in
theorem sum_toggle {A : Type} [AddCommMonoid A] (hz : z ∈ M) (f : Finset X → A) :
    ∑ D ∈ M.powerset, f (toggle z D) = ∑ D ∈ M.powerset, f D :=
  sum_equiv (toggle z) (fun _ => (toggle_mem hz).symm) fun _ _ => rfl

omit [Fintype X] in
theorem sum_bit (hz : z ∈ M) (a b : ℂ) :
    ∑ D ∈ M.powerset, (if z ∈ D then a else b) = M.powerset.card * ((a+b)/2) := by
  let F := fun D : Finset X => if z ∈ D then a else b
  have he (D : Finset X) : F (toggle z D) + F D = a + b := by
    by_cases h : z ∈ D <;> simp [toggle_apply,h,F,add_comm]
  have ht := sum_congr (s₁ := M.powerset) rfl (fun D _ => he D)
  rw [sum_add_distrib,sum_toggle hz,sum_const,nsmul_eq_mul] at ht
  change ∑ D ∈ M.powerset, F D = _
  linear_combination (norm := ring) ht / 2

end

variable {L : ℕ} [NeZero L] {x y : Site L} {D : Finset (Site L)}

def twist (D : Finset (Site L)) : ℂ := ∏ t ∈ D, plane t

def spiral (L : ℕ) [NeZero L] : Wave (Site L) := fun x y D =>
  if Legal x y D then slater x y * twist D else 0

def bitHop (a x y : Site L) (D : Finset (Site L)) : ℂ :=
  if x+a ∈ D then slater (x+a) y * plane (-a) else slater (x+a) y

def localSum (x y : Site L) (D : Finset (Site L)) : ℂ :=
  (bitHop east x y D + bitHop (-east) x y D) +
  (bitHop north x y D + bitHop (-north) x y D)

def overlap (a x y : Site L) : ℂ :=
  (slater (x+a) y * plane (-a) + slater (x+a) y) / 2

theorem spiral_physical (L : ℕ) [NeZero L] : Physical (spiral L) := by
  constructor
  · intro x y D
    by_cases h : Legal x y D
    · simp only [spiral,h,h.symm,ite_true,slater_swap x y,neg_mul]
    · have h' : ¬Legal y x D := fun h0 => h h0.symm
      simp [spiral,h,h']
  · intro x y D h
    simp [spiral,h]

theorem spiral_ne (hL : 2 ≤ L) : spiral L ≠ 0 := by
  intro h
  apply slater_ne hL
  have hl : Legal (east : Site L) 0 ∅ := ⟨east_ne hL,notMem_empty _,notMem_empty _⟩
  simpa [spiral,hl,twist] using congrFun (congrFun (congrFun h east) 0) ∅

theorem twist_norm (D : Finset (Site L)) : normSq (twist D) = 1 := by
  simp only [twist,map_prod,plane_norm,prod_const_one]

theorem twist_exchange (a : Site L) (hx : x ∉ D) (ha : x+a ∈ D) :
    twist (exchange x (x+a) D) = plane (-a) * twist D := by
  have hn : x ∉ D.erase (x+a) := fun h => hx (mem_erase.mp h).2
  rw [swap_down hx ha,twist,prod_insert hn,twist,← mul_prod_erase _ plane ha,plane_add]
  have hu := plane_unit a
  linear_combination -plane x * (∏ t ∈ D.erase (x+a), plane t) * hu

theorem spiral_step (a : Site L) (hl : Legal x y D) :
    shift a (spiral L) x y D = bitHop a x y D * twist D := by
  rw [shift,spiral,bitHop]
  by_cases hz : x+a = y
  · have hb : ¬Legal (x+a) y (exchange x (x+a) D) := fun h => h.1 hz
    simp only [hb,ite_false]
    simp [slater,hz]
  simp only [hl.move hz,ite_true]
  by_cases ha : x+a ∈ D
  · rw [ite_eq_left ha,twist_exchange a hl.2.1 ha,mul_assoc]
  · rw [ite_eq_right ha,exchange_up hl.2.1 ha]

theorem spiral_around (hl : Legal x y D) :
    around (spiral L) x y D = localSum x y D * twist D := by
  simp only [around, Pi.add_apply,spiral_step _ hl,localSum,add_mul]

theorem spiral_H (hl : Legal x y D) :
    H (spiral L) x y D = (localSum y x D - localSum x y D) * twist D := by
  rw [H_antisymm (spiral_physical L) hl,spiral_around hl,spiral_around hl.symm,sub_mul]

theorem mean_bitHop (a : Site L) (ha : a ≠ 0) (x y : Site L) :
    ∑ D ∈ (occupied x y).powerset, bitHop a x y D =
      (occupied x y).powerset.card * overlap a x y := by
  by_cases h : x+a = y
  · simp [bitHop,overlap,slater,h]
  have he : x+a ≠ x := fun e => ha (add_left_cancel (e.trans (add_zero x).symm))
  exact sum_bit (mem_occupied.mpr ⟨h,he⟩) _ _

theorem opposite_overlap (x y a : Site L) :
    overlap a x y + overlap (-a) x y =
      ((plane a + plane (-a) + 2) / 2) * slater x y := by
  simp only [overlap,slater,plane_add,neg_neg]
  linear_combination plane x * plane_unit a

theorem mean_local (hL : 2 ≤ L) (x y : Site L) :
    ∑ D ∈ (occupied x y).powerset, localSum x y D =
      (occupied x y).powerset.card * ((4 - (w L : ℂ)/2) * slater x y) := by
  simp only [localSum, sum_add_distrib, mean_bitHop _ (east_ne hL),
    mean_bitHop _ (neg_ne_zero.mpr (east_ne hL)),mean_bitHop _ (north_ne hL),
    mean_bitHop _ (neg_ne_zero.mpr (north_ne hL)), ← mul_add]
  rw [opposite_overlap,opposite_overlap,plane_axis hL,plane_north,plane_south]
  ring

end Nagaoka
