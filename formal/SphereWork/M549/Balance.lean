import SphereWork.M549.Dual

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

def Dual.validAt (R : Dual) (X : Points 8) :=
  (∀ i, Tangent X (R.v X i)) ∧
    ∀ i j, edgeD X (R.v X j) i (i+2) = if i = j then 1 else 0

def Dual.beta (R : Dual) (f : ℝ → ℝ) (x y : ℝ) (X : Points 8) : Vec 8 :=
  fun i => -D f (coeff 0 x y) X (R.v X i)

def Dual.weights (R : Dual) (f : ℝ → ℝ) (x y : ℝ) (X : Points 8) :=
  coeff (R.beta f x y X) x y

variable {f : ℝ → ℝ} {x y : ℝ} {X : Points 8} {R : Dual}

lemma Dual.balance (a : R.validAt X) (p : paired X)
    (k : ∀ v, Tangent X v → bars X v → paired v → D f (coeff 0 x y) X v = 0) :
    Stationary f (R.weights f x y X) X := by
  intro u hu
  let d := fun i => edgeD X u i (i+2)
  let r := ∑ i, d i • R.v X i
  have tr : Tangent X r := tangent_sum _ a.1 d
  have t : Tangent X (u-r) := (tanSub X).sub_mem hu tr
  have b : bars X (u-r) := by
    intro j
    rw [edgeD_sub]
    simp [r,edgeD_sum,a.2,d]
  have e := even_stationary p (coeff_sym x y (β := 0) (fun _ => rfl)) k t b
  rw [map_sub] at e
  have q : D f (coeff 0 x y) X u = ∑ i, d i * D f (coeff 0 x y) X (R.v X i) := by
    rw [sub_eq_zero.mp e]
    simp [r]
  rw [Dual.weights,D_coeff,q,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold d Dual.beta
  ring

lemma Dual.symmetry (a : R.validAt X) (p : paired X)
    (s : Stationary f (R.weights f x y X) X) :
    Symmetric (R.weights f x y X) := by
  apply coeff_sym
  intro j
  have b := s _ (T_tangent p (a.1 j))
  rw [Dual.weights,D_coeff,D_turn p (coeff_sym x y (β := 0) (fun _ => rfl))] at b
  have e (i) : edgeD X (T (R.v X j)) i (i+2) = if i = j+4 then 1 else 0 := by
    rw [T_edge p,add_right_comm i,a.2]
    have l : (i+4 = j) ↔ i = j+4 := by
      constructor <;> intro h
      · rw [← h,four]
      · rw [h,four]
    simp only [l]
  simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at b
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans b)

end Contact

end Sphere.Proofs.M549Work
