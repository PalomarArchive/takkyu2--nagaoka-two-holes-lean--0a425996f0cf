module

public import Nagaoka.Highest
public import Nagaoka.Poincare
public import Nagaoka.Rows

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

open ZMod (stdAddChar)
variable {L : ℕ} [NeZero L] {g : Wave (Site L)}

omit [NeZero L] in
theorem up_shift (hw : Weight 0 g) (a x y : Site L) (D : Finset (Site L)) :
    shift a g x y D = g (x+a) y D := by
  by_cases h : D = ∅
  · subst D
    simp [shift,exchange]
  · have hc : D.card ≠ 0 := fun e => h (card_eq_zero.mp e)
    rw [shift, hw _ _ _ (by rw [exchange_card]; exact hc), hw _ _ _ hc]

theorem up_poincare (hL : 2 ≤ L) (hw : Weight 0 g) (b : Bool) :
    w L * varianceSum b g ≤ cost (axis b) g := by
  unfold cost mass varianceSum
  simp only [mul_sum, Pi.sub_apply, up_shift hw]
  refine sum_le_sum fun D _ => sum_le_sum fun y _ => ?_
  rw [← sum_grid b (fun x => normSq (g (x + axis b) y D - g x y D)), rows, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [grid_step]
  exact poincare hL (fun i => g (grid b (i,j)) y D)

theorem up_one (hL : 2 ≤ L) (hw : Weight 0 g) :
    w L * (varianceSum false g + varianceSum true g) ≤ oneCost g := by
  rw [mul_add]
  exact add_le_add (up_poincare hL hw false) (up_poincare hL hw true)

theorem up_lower (hL : 2 ≤ L) (hp : Physical g) (hw : Weight 0 g) :
    w L * mass g ≤ kinetic g := by
  apply (mul_le_mul_of_nonneg_left (two_row_bound g hp) (w_nonneg L)).trans
  rw [mul_add]
  exact add_le_add (up_one hL hw) (up_one hL hw.turn)

theorem EF_lower (hL : 2 ≤ L) : w L ≤ EF L + 8 := by
  obtain ⟨f,hp,hn,he,hw⟩ := saturated_rep hL
  apply le_of_mul_le_mul_right _ (mass_pos.mpr hn)
  rw [add_mul, ← energy_of_eigen he, ← dirichlet hp]
  exact up_lower hL hp hw

def plane (x : Site L) : ℂ := stdAddChar x.1
def slater (x y : Site L) : ℂ := plane x - plane y
def polar (L : ℕ) [NeZero L] : Wave (Site L) :=
  fun x y D => if D = ∅ then slater x y else 0

theorem plane_norm (x : Site L) : normSq (plane x) = 1 := char_norm _
theorem plane_ne (x : Site L) : plane x ≠ 0 := char_ne _
theorem plane_add (x y : Site L) : plane (x+y) = plane x * plane y :=
  AddChar.map_add_eq_mul _ _ _
theorem plane_neg (x : Site L) : plane (-x) = conj (plane x) := char_neg _
theorem plane_unit (x : Site L) : plane x * plane (-x) = 1 := char_mul_neg _

theorem slater_swap (x y : Site L) : slater y x = -slater x y := by
  rw [slater,slater, neg_sub]

theorem slater_ne (hL : 2 ≤ L) : slater (east : Site L) 0 ≠ 0 := by
  intro h
  have h1 : stdAddChar (1 : ZMod L) - 1 = 0 := by
    simpa only [slater,plane,east,Prod.fst_zero, AddChar.map_zero_eq_one] using h
  have h2 := gap_one hL
  rw [h1,map_zero] at h2
  exact (w_pos hL).ne h2

theorem polar_physical (L : ℕ) [NeZero L] : Physical (polar L) := by
  constructor
  · intro x y D
    by_cases h : D = ∅ <;> simp only [polar,h,ite_true,ite_false,neg_zero,slater_swap x y]
  · intro x y D h
    by_cases hd : D = ∅
    · subst D
      have hxy : x = y := by
        by_contra hne
        exact h ⟨hne,notMem_empty _,notMem_empty _⟩
      simp [polar,slater,hxy]
    · simp [polar,hd]

theorem polar_weight (L : ℕ) [NeZero L] : Weight 0 (polar L) := by
  intro x y D h
  have hd : D ≠ ∅ := fun he => h (card_eq_zero.mpr he)
  simp [polar,hd]

theorem polar_ne (hL : 2 ≤ L) : polar L ≠ 0 := by
  intro h
  apply slater_ne hL
  simpa [polar] using congrFun (congrFun (congrFun h east) 0) ∅

theorem plane_axis (hL : 2 ≤ L) :
    plane (east : Site L) + plane (-east : Site L) = (2 : ℂ) - w L := char_pair hL

theorem plane_north : plane (north : Site L) = 1 := AddChar.map_zero_eq_one _
theorem plane_south : plane (-north : Site L) = 1 := by rw [plane_neg,plane_north,map_one]

theorem free_sum (hL : 2 ≤ L) (x y : Site L) :
    (slater (x+east) y + slater (x + -east) y) +
    (slater (x+north) y + slater (x + -north) y) =
    (4 - (w L : ℂ)) * plane x - 4 * plane y := by
  simp only [slater,plane_add,plane_north,plane_south]
  have h := plane_axis hL
  rw [show plane (-east : Site L) = 2 - (w L : ℂ) - plane (east : Site L) by
    rw [← h, add_sub_cancel_left]]
  ring

theorem polar_eigen (hL : 2 ≤ L) : H (polar L) = (w L - 8) • polar L := by
  funext x y D
  by_cases h : Legal x y D
  · rw [H_antisymm (polar_physical L) h]
    simp only [around, Pi.add_apply, up_shift (polar_weight L), Pi.smul_apply]
    by_cases hd : D = ∅
    · simp only [polar,hd,ite_true,free_sum hL,Complex.real_smul]
      rw [slater]
      push_cast
      ring
    · simp [polar,hd]
  · simp only [H_blocked _ h, Pi.smul_apply, (polar_physical L).2 x y D h,smul_zero]

theorem saturated_energy (hL : 2 ≤ L) : EF L + 8 = w L := by
  have h := variational_S (polar_physical L) (spin_up (polar_weight L))
  rw [energy_of_eigen (polar_eigen hL)] at h
  have hu : EF L ≤ w L - 8 := le_of_mul_le_mul_right h (mass_pos.mpr (polar_ne hL))
  exact le_antisymm (by linarith) (EF_lower hL)

end Nagaoka
