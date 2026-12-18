import SphereWork.M564.Tensor
import SphereWork.M564.Reference

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

abbrev Third := Vec (Fintype.card (Slot 3))

/-- The last five entries are orthonormal coordinates on symmetric matrices
of trace zero, applied to the second moment minus its isotropic part. -/
def strong (X : Points 8) : Vec 8 :=
  ![mu X 0, mu X 1, mu X 2,
    (quad X 0 0 - quad X 1 1) / √2, (quad X 0 0 + quad X 1 1 - 2*quad X 2 2) / √6,
    √2 * quad X 0 1, √2 * quad X 0 2, √2 * quad X 1 2]

def both (X : Points 8) : Vec 8 × Third := (strong X,cub X)

lemma strong_reg : ContDiff ℝ 2 strong := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact component₁_smooth 0
  · exact component₁_smooth 1
  · exact component₁_smooth 2
  · exact ((component₂_smooth 0 0).sub (component₂_smooth 1 1)).div_const _
  · exact (((component₂_smooth 0 0).add (component₂_smooth 1 1)).sub
      (contDiff_const.mul (component₂_smooth 2 2))).div_const _
  · exact contDiff_const.mul (component₂_smooth 0 1)
  · exact contDiff_const.mul (component₂_smooth 0 2)
  · exact contDiff_const.mul (component₂_smooth 1 2)

lemma both_reg : ContDiff ℝ 2 both := strong_reg.prodMk cub_reg

def weights (a b : ℝ) (i : Fin 8) := if i.val < 3 then a else b

lemma strong_sq {X : Points 8} (u : UnitPoints X) (a b : ℝ) :
    ∑ i, weights a b i * (strong X i)^2 =
      a * (8 + 2 * moment X 1) + b * (8 + 2 * moment X 2 - 64/3) := by
  rw [← first_sq u,← second_sq u,Fin.sum_univ_eight]
  simp only [Fin.sum_univ_three]
  rw [quad_symm X 1 0,quad_symm X 2 0,quad_symm X 2 1]
  change a * (mu X 0)^2 + a * (mu X 1)^2 + a * (mu X 2)^2 +
      b * ((quad X 0 0 - quad X 1 1) / √2)^2 +
      b * ((quad X 0 0 + quad X 1 1 - 2*quad X 2 2) / √6)^2 +
      b * (√2 * quad X 0 1)^2 + b * (√2 * quad X 0 2)^2 + b * (√2 * quad X 1 2)^2 = _
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  linear_combination -b/3 * (quad X 0 0 + quad X 1 1 + quad X 2 2 + 8) * trace_quad u

lemma design_both {X : Points 8} (h : Design3 X) : both X = 0 := by
  have h1 (a : Fin 3) : mu X a = 0 := by
    have e := congrArg (fun v : E => v a) h.1.1
    simpa [mu] using e
  have h2 (a b) : quad X a b = if a = b then 8/3 else 0 := h.1.2 a b
  apply Prod.ext
  · change strong X = 0
    funext i; fin_cases i <;> norm_num [strong,h1,h2]
  · change cub X = 0
    funext i
    simpa only [cub,components,Fin.prod_univ_three,Pi.zero_apply] using
      h.2 ((Fintype.equivFin (Slot 3)).symm i 0) ((Fintype.equivFin (Slot 3)).symm i 1)
        ((Fintype.equivFin (Slot 3)).symm i 2)

lemma base_both (h332 : M332) : both B = 0 := design_both (base_design h332)

lemma shift_four (X : Points 8) :
    shiftSum X 4 = moment X 0 + 4*moment X 1 + 6*moment X 2 + 4*moment X 3 + moment X 4 := by
  simp only [shiftSum,moment,Energy,dot,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma zeroth (X : Points 8) : moment X 0 = moment B 0 := by
  simp only [moment,Energy,dot,pow_zero]

def defect (X : Points 8) :=
  (∑ i, weights 4 6 i * (strong X i)^2) + 4 * ∑ i, (cub X i)^2

lemma defect_formula {X : Points 8} (u : UnitPoints X) :
    defect X = 2 * (shiftSum X 4 - moment X 4 - moment B 0) + 4*8 + 6*(8-64/3) + 4*8 := by
  rw [defect,strong_sq u,third_sq u,shift_four,zeroth X]
  ring

lemma defect_zero (X : Points 8) : defect X = 0 ↔ both X = 0 := by
  constructor
  · intro h
    have a (i) : 0 < weights 4 6 i := by unfold weights; split <;> norm_num
    have p := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (a i).le (sq_nonneg (strong X i)))
    have q := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (cub X i))
    unfold defect at h
    apply Prod.ext
    · change strong X = 0
      funext i
      have t := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (fun i _ => mul_nonneg (a i).le (sq_nonneg (strong X i)))).mp
        (by linarith) i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left (a i).ne')
    · change cub X = 0
      funext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (fun i _ => sq_nonneg (cub X i))).mp
        (by linarith) i (Finset.mem_univ i))
  · intro h
    have hs : strong X = 0 := congrArg Prod.fst h
    have ht : cub X = 0 := congrArg Prod.snd h
    simp [defect,hs,ht]

end Sphere.Proofs.M564Work
