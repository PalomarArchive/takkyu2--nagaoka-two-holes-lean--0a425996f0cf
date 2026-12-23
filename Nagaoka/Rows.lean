module

public import Nagaoka.Dirichlet
public import Nagaoka.Zero

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Nagaoka

variable {L : ℕ}
def grid (b : Bool) : Equiv.Perm (Site L) :=
  if b then Equiv.prodComm _ _ else Equiv.refl _

def axis (b : Bool) : Site L := grid b (1,0)

@[simp] theorem grid_false (i j : ZMod L) : grid false (i,j) = (i,j) := rfl
@[simp] theorem grid_true (i j : ZMod L) : grid true (i,j) = (j,i) := rfl
@[simp] theorem axis_false : axis (L:=L) false = east := rfl
@[simp] theorem axis_true : axis (L:=L) true = north := rfl

theorem grid_add (b : Bool) (i j p q : ZMod L) :
    grid b (i,j) + grid b (p,q) = grid b (i+p,j+q) := by cases b <;> rfl

theorem grid_step (b : Bool) (i j : ZMod L) :
    grid b (i,j) + axis b = grid b (i+1,j) := by rw [axis,grid_add,add_zero]

theorem grid_cross (b : Bool) (i j : ZMod L) :
    grid b (i,j) + axis (!b) = grid b (i,j+1) := by
  have h : axis (!b) = grid (L:=L) b (0,1) := by cases b <;> rfl
  rw [h,grid_add,add_zero]

theorem grid_flip (b : Bool) (i j : ZMod L) : grid (!b) (i,j) = grid b (j,i) := by
  cases b <;> rfl

variable [NeZero L]

theorem sum_grid {A : Type} [AddCommMonoid A] (b : Bool) (f : Site L → A) :
    (∑ j, ∑ i, f (grid b (i,j))) = ∑ x, f x := by
  rw [sum_comm,← Fintype.sum_prod_type (fun x => f (grid b x))]
  exact Equiv.sum_comp (grid b) f

def dev {X : Type} [Fintype X] (f : X → ℂ) : ℝ :=
  ∑ x, normSq (f x - avg f)

def rows (b : Bool) (f : Site L → ℂ) : ℝ :=
  ∑ j, dev fun i => f (grid b (i,j))

def varianceSum (b : Bool) (g : Wave (Site L)) : ℝ :=
  ∑ D, ∑ y, rows b (fun x => g x y D)

theorem avg_grid (f : Site L → ℂ) :
    avg (fun i => avg (fun j => f (i,j))) = avg f := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,← sum_mul,mul_inv_rev,mul_assoc]

theorem variance_grid (f : Site L → ℂ) :
    ∑ x, normSq (f x) ≤ (∑ _ : Site L, normSq (avg f)) + rows false f + rows true f := by
  let m := fun j => avg (fun i => f (i,j))
  have hi (j : ZMod L) : avg (fun i => f (i,j) - avg (fun k => f (i,k))) =
      m j - avg f := by
    rw [← avg_grid f]
    simp only [m,avg,sum_sub_distrib,sub_div]
  have hc (j : ZMod L) : (∑ _ : ZMod L, normSq (m j - avg f)) ≤
      ∑ i, normSq (f (i,j) - avg (fun k => f (i,k))) := by
    rw [← hi j]; exact avg_contract _
  have hmo : avg m = avg f := by
    simp only [m,avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
      div_eq_mul_inv,← sum_mul,mul_inv_rev,mul_assoc]
    rw [sum_comm]
  have hvar : (∑ j, ∑ _ : ZMod L, normSq (m j)) =
      (∑ _ : Site L, normSq (avg f)) + ∑ j, ∑ _ : ZMod L, normSq (m j - avg f) := by
    have h := variance m
    rw [hmo] at h
    rw [Fintype.sum_prod_type (fun _ : Site L => normSq (avg f))]
    conv_lhs => rw [sum_comm]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => h.symm
  have hvar' : (∑ x, normSq (f x)) = (∑ j, ∑ _ : ZMod L, normSq (m j)) + rows false f := by
    rw [Fintype.sum_prod_type,sum_comm,rows,← sum_add_distrib]
    exact sum_congr rfl fun j _ => (variance (fun i => f (i,j))).symm
  rw [hvar', hvar]
  have hle : (∑ j, ∑ _ : ZMod L, normSq (m j - avg f)) ≤ rows true f := by
    unfold rows dev
    rw [sum_comm (f := fun i j => normSq
      (f (grid true (j,i)) - avg (fun k => f (grid true (k,i)))))]
    exact sum_le_sum fun j _ => hc j
  linarith

theorem mass_decompose (g : Wave (Site L)) : mass g ≤
    mass (p₁ g) + varianceSum false g + varianceSum true g := by
  simp only [mass,p₁,varianceSum,← sum_add_distrib]
  exact sum_le_sum fun D _ => sum_le_sum fun y _ => variance_grid (fun x => g x y D)

theorem turn_mean (g : Wave (Site L)) : mass (p₁ (turn g)) = mass (p₂ g) :=
  mass_turn (p₂ g)

theorem two_row_bound (g : Wave (Site L)) (hg : Physical g) :
    mass g ≤ (varianceSum false g + varianceSum true g) +
      (varianceSum false (turn g) + varianceSum true (turn g)) := by
  have h := mass_decompose (turn g)
  rw [mass_turn,turn_mean] at h
  linarith [mass_decompose g, zero_mode_bound g hg]

end Nagaoka
