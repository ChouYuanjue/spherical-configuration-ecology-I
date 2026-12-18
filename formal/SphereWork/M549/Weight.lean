import SphereWork.M549.Variation
import SphereWork.M549.LiftRankM534

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Finset

lemma combine (F : Weights) (h : ∀ i, F i i = 0) :
    sumE (fun i j => F i j + F j i) = ∑ i, ∑ j, F i j := by
  unfold sumE
  simp only [sum_add_distrib,sum_filter]
  rw [sum_comm (f := fun i j => if i < j then F j i else 0),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with a|rfl|a
  · simp [a,a.asymm]
  · simp [h]
  · simp [a,a.asymm]

private lemma double_sum (F : Weights) (h : ∀ i j, F i j = F j i) :
    2*sumE F = ∑ i, ∑ j, if i = j then 0 else F i j := by
  rw [← combine (fun i j => if i = j then 0 else F i j) (by simp)]
  unfold sumE
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have a := (mem_filter.mp hj).2
  simp only [a.ne,a.ne',ite_false,h j i,two_mul]

lemma sumE_perm (F : Weights) (h : ∀ i j, F i j = F j i) (σ : Equiv.Perm (Fin 8)) :
    sumE (fun i j => F (σ i) (σ j)) = sumE F := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [double_sum _ (fun _ _ => h _ _),double_sum _ h,
    ← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else F i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else F (σ i) j)]
  simp

/-- x,y are the individual edge weights after splitting a face. -/
def adj (x y : ℝ) (i : Fin 8) :=
  if i = 2 ∨ i = 6 then x else if i = 1 ∨ i = 5 then y else 0

def orientedW (β : Vec 8) (x y : ℝ) (i j : Fin 8) :=
  (if j = i+2 then β i else 0) + if j = i+1 then adj x y i else 0

def coeff (β : Vec 8) (x y : ℝ) : Weights := fun i j =>
  orientedW β x y i j + orientedW β x y j i

lemma coeff_symm (β : Vec 8) (x y : ℝ) (i j : Fin 8) : coeff β x y i j = coeff β x y j i :=
  add_comm _ _

lemma coeff_sum (β : Vec 8) (x y : ℝ) (F : Weights) (h : ∀ i j, F i j = F j i) :
    sumE (fun i j => coeff β x y i j*F i j) =
      (∑ i, β i*F i (i+2)) + x*(F 2 3 + F 6 7) + y*(F 1 2 + F 5 6) := by
  let G := fun i j => orientedW β x y i j*F i j
  have g (i) : G i i = 0 := by
    have a : i ≠ i+2 := by revert i; decide
    have b : i ≠ i+1 := by revert i; decide
    simp [G,orientedW,a,b]
  have e : (fun i j => coeff β x y i j*F i j) = fun i j => G i j + G j i := by
    funext i j
    simp only [G,coeff,add_mul,h j i]
  rw [e,combine G g]
  simp only [G,orientedW,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    Finset.mem_univ,ite_true]
  have a : (∑ i, adj x y i*F i (i+1)) = x*(F 2 3 + F 6 7) + y*(F 1 2 + F 5 6) := by
    simp [Fin.sum_univ_eight,adj]
    ring
  rw [a,add_assoc]

lemma coeff_step (β : Vec 8) (x y : ℝ) (i) : coeff β x y i (i+2) = β i := by
  fin_cases i <;> simp [coeff,orientedW]
lemma coeff_adj (β : Vec 8) (x y : ℝ) (i) : coeff β x y i (i+1) = adj x y i := by
  fin_cases i <;> simp [coeff,orientedW]

lemma D_coeff (f : ℝ → ℝ) (β : Vec 8) (x y : ℝ) (X v : Points 8) :
    D f (coeff β x y) X v = D f (coeff 0 x y) X v +
      ∑ i, β i * edgeD X v i (i+2) := by
  rw [D_eq,D_eq,coeff_sum _ _ _ _ (Lift.edgeD_symm X v),coeff_sum _ _ _ _ (Lift.edgeD_symm X v)]
  simp
  ring

end Contact

end Sphere.Proofs.M549Work
