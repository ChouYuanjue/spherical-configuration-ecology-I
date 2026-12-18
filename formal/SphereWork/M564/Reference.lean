import SphereWork.M564.Base

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

lemma base_design (h332 : M332) : Design3 B := by
  refine (h332 B configured ?_).1
  have z : √((1:ℝ)/3) = 1 / √3 := by rw [sqrt_div (by norm_num),sqrt_one]
  have r : √(1-(√((1:ℝ)/3))^2) = √(2/3) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have a (j : Fin 4) : B (Fin.castAdd 4 j) =
      xyz (√(2/3)*cos (j.val*(π/2))) (√(2/3)*sin (j.val*(π/2))) (1/√3) := by
    rw [← twist_zero,top,polar,r,z]
  have b (j : Fin 4) : B (Fin.natAdd 4 j) =
      xyz (√(2/3)*cos (j.val*(π/2)+π/4)) (√(2/3)*sin (j.val*(π/2)+π/4)) (-1/√3) := by
    rw [← twist_zero,bottom,add_zero,polar,neg_sq,r,z,neg_div]
  refine ⟨LinearIsometryEquiv.refl ℝ E,π/4,by positivity,le_rfl,?_⟩
  change Set.range B = _
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (motive := fun k : Fin (4+4) => B k ∈ _) ?_ ?_ i
    · intro j
      refine ⟨j,1,Or.inl rfl,?_⟩
      simpa only [ite_true,add_zero] using a j
    · intro j
      refine ⟨j,-1,Or.inr rfl,?_⟩
      simpa only [ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)] using b j
  · rintro ⟨j,u,hu,e⟩
    rcases hu with rfl|rfl
    · exact ⟨Fin.castAdd 4 j, (a j).trans (by simpa only [ite_true,add_zero] using e.symm)⟩
    · exact ⟨Fin.natAdd 4 j, (b j).trans (by simpa only [ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)] using e.symm)⟩

lemma full : FullRank B := by
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have h (i : Fin 8) : ⟪antiprism (1/3) i,x⟫ = 0 := hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have a := h 0
  have b := h 1
  have c := h 2
  have p : (0:ℝ) ≤ 1/3 := by norm_num
  rw [Geo.p₀ p,Geo.ip] at a
  rw [Geo.p₁ p,Geo.ip] at b
  rw [Geo.p₂ p,Geo.ip] at c
  change √(1-(1:ℝ)/3)*x 0 + 0*x 1 + √((1:ℝ)/3)*x 2 = 0 at a
  change 0*x 0 + √(1-(1:ℝ)/3)*x 1 + √((1:ℝ)/3)*x 2 = 0 at b
  change -√(1-(1:ℝ)/3)*x 0 + 0*x 1 + √((1:ℝ)/3)*x 2 = 0 at c
  have hz : √((1:ℝ)/3) ≠ 0 := by positivity
  have hr : √(1-(1:ℝ)/3) ≠ 0 := by norm_num
  change x = 0
  have hz' : x 2 = 0 := (mul_eq_zero.mp (show √((1:ℝ)/3)*x 2 = 0 by linarith)).resolve_left hz
  have hx' : x 0 = 0 := (mul_eq_zero.mp (show √(1-(1:ℝ)/3)*x 0 = 0 by
    rw [hz'] at a; linarith)).resolve_left hr
  have hy' : x 1 = 0 := (mul_eq_zero.mp (show √(1-(1:ℝ)/3)*x 1 = 0 by
    rw [hz'] at b; linarith)).resolve_left hr
  ext i
  fin_cases i <;> assumption

lemma dimV : Module.finrank ℝ V = 13 := Dim.section_dim configured full

lemma base_type : HasType B D4d [8] := by
  refine Geo.classification (by norm_num) (by norm_num) ?_ configured
  have e : (1:ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [sqMin,div_lt_iff₀ (by positivity)]
  linarith

def axis (Y : Points 8) := (⟪Y 0,Y 4⟫ + 1/3) / (2/3) - cos (π/4)

lemma axis_twist (t : ℝ) : axis (twist t) = cos (π/4+t) - cos (π/4) := by
  have e : twist t 0 = polar (√(1/3)) 0 := by simpa using top t 0
  have f : twist t 4 = polar (-√(1/3)) (π/4+t) := by simpa using bottom t 0
  rw [axis,e,f,Geo.polar_dot _ _ _ (by norm_num) (by norm_num),zero_sub,cos_neg]
  ring

lemma axis_zero : axis B = 0 := by rw [← twist_zero,axis_twist,add_zero,sub_self]

lemma axis_reg : ContDiff ℝ 2 axis := by
  have p (i : Fin 8) : ContDiff ℝ 2 (fun Y : Points 8 => Y i) := by fun_prop
  exact (((p 0).inner ℝ (p 4) |>.add contDiff_const).div_const _).sub contDiff_const

lemma axis_deriv : HasDerivAt (fun t => axis (twist t)) (-sin (π/4)) 0 := by
  simp only [axis_twist]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_add (π/4)).cos.sub_const (cos (π/4)))

end Sphere.Proofs.M564Work
