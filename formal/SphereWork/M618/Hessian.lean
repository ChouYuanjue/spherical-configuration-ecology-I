import SphereWork.M618.ScalarJet
import SphereWork.M618.Gap
import SphereWork.M618.Edges

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter
open scoped RealInnerProductSpace Topology

lemma ScalarJet.comp {u f : ℝ → ℝ} {c v a : ℝ}
    (h : ScalarJet u c v a) (hf : AnalyticAt ℝ f c) :
    ScalarJet (fun t => f (u t)) (f c) (deriv f c * v)
      (iteratedDeriv 2 f c * v^2 + deriv f c * a) := by
  have ha : AnalyticAt ℝ f (u 0) := h.val.symm ▸ hf
  refine ⟨ha.comp h.analytic,congrArg f h.val,?_,?_⟩
  · have e := (ha.differentiableAt.hasDerivAt.comp 0 h.analytic.differentiableAt.hasDerivAt).deriv
    rw [h.val,h.first] at e
    exact e
  · have e : deriv (fun t => f (u t)) =ᶠ[𝓝 0] fun t => deriv f (u t)*deriv u t := by
      filter_upwards [h.analytic.continuousAt.eventually ha.eventually_analyticAt,
        h.analytic.eventually_analyticAt] with x hx hy
      exact (hx.differentiableAt.hasDerivAt.comp x hy.differentiableAt.hasDerivAt).deriv
    rw [e.deriv_eq]
    have he := ((ha.deriv.differentiableAt.hasDerivAt.comp 0
      h.analytic.differentiableAt.hasDerivAt).mul h.analytic.deriv.differentiableAt.hasDerivAt).deriv
    simp only [Function.comp_apply,h.val,h.first,h.second] at he
    rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact he.trans (by ring)

lemma ScalarJet.sum {ι : Type} {u : ι → ℝ → ℝ} {c v a : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ScalarJet (u i) (c i) (v i) (a i)) :
    ScalarJet (fun t => ∑ i ∈ s, u i t) (∑ i ∈ s, c i) (∑ i ∈ s, v i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ScalarJet.const 0
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem zero_mode (i : Fin 7) : criticalMode 0 i = 0 := by
  unfold criticalMode
  split
  · rfl
  · apply PiLp.ext; intro j; fin_cases j <;> simp [xyz]

theorem chart_origin : pentChart 0 0 = bipyramid := by
  funext i; simp [pentChart,zero_mode]

private lemma coord_jet (v : Points 7) (i : Fin 7) (k : Fin 3) :
    ScalarJet (fun t : ℝ => pentChart 0 (t • v) i k) (bipyramid i k)
      (2*v i k) (-4*‖v i‖^2*bipyramid i k) := by
  have ht : ScalarJet (fun t : ℝ => t) 0 1 0 :=
    ⟨analyticAt_id,rfl,by simp,by simp⟩
  have hn : ScalarJet (fun t : ℝ => ‖t • v i‖^2) 0 0 (2*‖v i‖^2) := by
    have e : (fun t : ℝ => ‖t • v i‖^2) = fun t : ℝ => t*t*‖v i‖^2 := by
      funext t; rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq]
    rw [e]
    convert (ht.mul ht).mul (ScalarJet.const (‖v i‖^2)) using 1 <;> ring
  have hu : ScalarJet (fun t : ℝ => t*v i k) 0 (v i k) 0 := by
    simpa using ht.mul (ScalarJet.const (v i k))
  simp only [pentChart,zero_mode,zero_add,Pi.smul_apply,PiLp.smul_apply,PiLp.add_apply,
    smul_eq_mul]
  convert scalarChart (c := bipyramid i k) hn hu using 1; ring

private lemma gram_jet (v : Points 7) (i j : Fin 7) :
    ScalarJet (fun t : ℝ => ⟪pentChart 0 (t • v) i,pentChart 0 (t • v) j⟫)
      ⟪bipyramid i,bipyramid j⟫ (2*edgeD bipyramid v i j)
      (4*(2*⟪v i,v j⟫ - ⟪bipyramid i,bipyramid j⟫*(‖v i‖^2 + ‖v j‖^2))) := by
  have h (k : Fin 3) := (coord_jet v i k).mul (coord_jet v j k)
  simp only [edgeD,dotCoordinates]
  convert ((h 0).add (h 1)).add (h 2) using 1 <;> ring

lemma chart_hessian (hc : Configuration bipyramid) (v : Points 7) :
    deriv (deriv (fun t : ℝ => Energy (dot invOne) (pentChart 0 (t • v)))) 0 =
      4*secondVar invOne bipyramid v := by
  let I := fun i : Fin 7 => Finset.univ.filter (fun j : Fin 7 => i < j)
  let e := fun i j (t : ℝ) => dot invOne (pentChart 0 (t • v) i) (pentChart 0 (t • v) j)
  let c := fun i j => ⟪bipyramid i,bipyramid j⟫
  let d := fun i j => edgeD bipyramid v i j
  let a := fun i j => 2*⟪v i,v j⟫ - c i j*(‖v i‖^2 + ‖v j‖^2)
  have he (i j : Fin 7) (hj : j ∈ I i) :
      ScalarJet (e i j) (invOne (c i j)) (deriv invOne (c i j)*(2*d i j))
        (4*(iteratedDeriv 2 invOne (c i j)*(d i j)^2 + deriv invOne (c i j)*a i j)) := by
    have hf : AnalyticAt ℝ invOne (c i j) := by
      have hlt : c i j < 1 := inner_lt hc (Finset.mem_filter.mp hj).2.ne
      have h : AnalyticAt ℝ (fun x : ℝ => 1-x) (c i j) := analyticAt_const.sub analyticAt_id
      unfold invOne; simp only [one_div]; exact h.inv (sub_ne_zero.mpr hlt.ne')
    convert (gram_jet v i j).comp hf using 1 <;> first | rfl | (unfold c d a; ring)
  have hj := ScalarJet.sum Finset.univ (fun i _ => ScalarJet.sum (I i) (he i))
  simp only [secondVar,Finset.mul_sum]
  exact hj.second

end Sphere.Proofs.M618Work
