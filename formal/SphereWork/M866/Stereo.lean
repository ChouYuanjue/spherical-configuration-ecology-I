import SphereWork.M866.Frame

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

def stereo (a b : ℝ) := (1+a^2+b^2)⁻¹ • xyz (2*a) (2*b) (1-a^2-b^2)

lemma st0 (a b : ℝ) : stereo a b 0 = (1+a^2+b^2)⁻¹ * (2*a) := rfl
lemma st1 (a b : ℝ) : stereo a b 1 = (1+a^2+b^2)⁻¹ * (2*b) := rfl
lemma st2 (a b : ℝ) : stereo a b 2 = (1+a^2+b^2)⁻¹ * (1-a^2-b^2) := rfl

lemma chart_zero (p : Params) : chartSeven p 0 = north := rfl
lemma chart_succ (p : Params) (i : Fin 6) :
    chartSeven p i.succ = stereo (p.1 i) (p.2 i) := rfl

lemma stereo_unit (a b : ℝ) : ‖stereo a b‖ = 1 := by
  have hd : 0 < 1 + a^2 + b^2 := by positivity
  have e : ⟪stereo a b,stereo a b⟫ = 1 := by
    rw [inner3,st0,st1,st2]
    field_simp
    ring
  rw [real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg (stereo a b)]

theorem chart_unit (p : Params) : UnitPoints (chartSeven p) := by
  intro i
  cases i using Fin.cases with
  | zero => exact xyz_unit (by norm_num)
  | succ i => exact stereo_unit _ _

lemma denominator (a b : ℝ) : 1 + stereo a b 2 = 2 / (1+a^2+b^2) := by
  have hd : 0 < 1 + a^2 + b^2 := by positivity
  rw [st2]
  field_simp
  ring

lemma stereo_inv (a b : ℝ) :
    stereo a b 0 / (1 + stereo a b 2) = a ∧
    stereo a b 1 / (1 + stereo a b 2) = b := by
  have hd : 0 < 1 + a^2 + b^2 := by positivity
  rw [denominator,st0,st1]
  constructor <;> field_simp

lemma radius_sq {x : E} (h : ‖x‖ = 1) (hp : 0 < 1 + x 2) :
    (x 0 / (1+x 2))^2 + (x 1 / (1+x 2))^2 = (1-x 2)/(1+x 2) := by
  have hsum := real_inner_self_eq_norm_sq x
  rw [inner3,h] at hsum
  field_simp
  nlinarith

lemma stereo_of_unit {x : E} (h : ‖x‖ = 1) (hp : 0 < 1 + x 2) :
    stereo (x 0 / (1+x 2)) (x 1 / (1+x 2)) = x := by
  let a := x 0 / (1 + x 2)
  let b := x 1 / (1 + x 2)
  have e : a^2+b^2 = (1-x 2)/(1+x 2) := radius_sq h hp
  have d : (1+a^2+b^2)⁻¹ = (1+x 2)/2 := by
    rw [add_assoc,e]
    have eq : 1 + (1-x 2)/(1+x 2) = 2/(1+x 2) := by field_simp; ring
    rw [eq,inv_div]
  change stereo a b = x
  ext i
  fin_cases i
  · change stereo a b 0 = x 0
    rw [st0,d]
    unfold a
    field_simp
  · change stereo a b 1 = x 1
    rw [st1,d]
    unfold b
    field_simp
  · change stereo a b 2 = x 2
    rw [st2,d,sub_sub,e]
    field_simp
    ring

def coords (X : P) : Params := (fun i => X i.succ 0 / (1+X i.succ 2),
  fun i => X i.succ 1 / (1+X i.succ 2))

lemma coords_chart (p : Params) : coords (chartSeven p) = p := by
  apply Prod.ext
  · funext i
    exact (stereo_inv (p.1 i) (p.2 i)).1
  · funext i
    exact (stereo_inv (p.1 i) (p.2 i)).2

end Sphere.Proofs.M866Work
