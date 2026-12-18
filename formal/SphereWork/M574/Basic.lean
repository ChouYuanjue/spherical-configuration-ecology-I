import SphereTasks.Part5

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

lemma inner_coord3 (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply]
  ring

lemma cubeSigns_mul_sum (a b : Fin 3) :
    (∑ i : Fin 8, cubeSigns i a * cubeSigns i b) = if a = b then 8 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_eight, cubeSigns]

lemma cubeSigns_sum_zero (a : Fin 3) : (∑ i : Fin 8, cubeSigns i a) = 0 := by
  fin_cases a <;> norm_num [Fin.sum_univ_eight, cubeSigns]

lemma cubeRep_unit (i : Fin 8) : ‖cubeRep i‖ = 1 := by
  rw [cubeRep]
  simp only [cubeSigns, Fin.isValue]
  fin_cases i <;> simp [xyz, EuclideanSpace.norm_eq, Fin.sum_univ_three] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma cubeRep_centered : Centered cubeRep := by
  apply PiLp.ext
  intro a
  simp only [PiLp.zero_apply]
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  fin_cases a <;> simp [cubeRep, xyz, cubeSigns, Fin.sum_univ_eight]

lemma cubeRep_section : cubeSection cubeRep := by
  intro a b
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  simp only [cubeRep, cubeSigns, xyz, PiLp.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_eight, cubeSigns]

lemma cubeRep_injective : Function.Injective cubeRep := by
  have hs : (0:ℝ) < (Real.sqrt 3)⁻¹ := by positivity
  intro i j hij
  have h0 := congrArg (fun x : E => x 0) hij
  have h1 := congrArg (fun x : E => x 1) hij
  have h2 := congrArg (fun x : E => x 2) hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp [cubeRep, cubeSigns, xyz, PiLp.smul_apply] at h0 h1 h2
       linarith)

lemma cubeRep_configuration : Configuration cubeRep :=
  ⟨cubeRep_injective, cubeRep_unit⟩

lemma cubeRep_inner (i j : Fin 8) :
    ⟪cubeRep i, cubeRep j⟫ =
      (cubeSigns i 0 * cubeSigns j 0 + cubeSigns i 1 * cubeSigns j 1 +
        cubeSigns i 2 * cubeSigns j 2) / 3 := by
  rw [inner_coord3]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [cubeRep, xyz, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  rw [h3]
  ring

end Sphere.Work.M574
