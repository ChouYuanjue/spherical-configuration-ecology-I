import SphereWork.M549.Feasible

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Divide the cost by W² outside a large compact interval. The new
expression is regular in the inverse angle and equals d when the
parameters vanish. This gives the O(δ²) bound without differentiating
the minimizer. -/

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

private abbrev Outer := ℝ × Coord × ℝ
private abbrev Box := ℝ × ℝ
private def wide (a : Outer) (b : Box) :=
  let h := P.J a.1
  let t := a.2.1
  let x := b.1
  let y := b.2
  let r := a.2.2
  (2*ℓ*(x^2+y^2) + x^4 * Jet.U h t.1 + y^4 * Jet.U h t.2.1 +
    x^2*y^2*Jet.V h t.1 t.2.1)*r^2 + x*y*r*Jet.C h t.1 t.2.1 +
    Jet.D h t.1 t.2.1 t.2.2

private lemma wide_cont (b : Box) : ContinuousAt (Function.uncurry P.wide) (0,b) := by
  have u (i : Outer × Box → ℝ) (hi : ContinuousAt i (0,b)) (e : i (0,b) = 0) :
      ContinuousAt (fun p => Jet.U (P.J p.1.1) (i p)) (0,b) := by
    have h := P.jet_smooth.smoothU.continuousAt
    rw [← show ((0:ℝ),i (0,b)) = (0,0) by rw [e]] at h
    exact h.comp (f := fun p => (p.1.1,i p)) (continuousAt_fst.fst.prodMk hi)
  have u₁ := u (fun p => p.1.2.1.1) (by fun_prop) rfl
  have u₂ := u (fun p => p.1.2.1.2.1) (by fun_prop) rfl
  let K := fun p : Outer × Box => (p.1.1,p.1.2.1.1,p.1.2.1.2.1)
  have ck : ContinuousAt K (0,b) := by unfold K; fun_prop
  have v := P.jet_smooth.smoothV.continuousAt.comp (f := K) ck
  have c := P.jet_smooth.smoothC.continuousAt.comp (f := K) ck
  have d := P.jet_smooth.smoothD.continuousAt.comp (f := fun p : Outer × Box => (p.1.1,p.1.2.1))
    (x := (0,b)) (by fun_prop)
  have x : ContinuousAt (fun p : Outer × Box => p.2.1) (0,b) := by fun_prop
  have y : ContinuousAt (fun p : Outer × Box => p.2.2) (0,b) := by fun_prop
  have r : ContinuousAt (fun p : Outer × Box => p.1.2.2) (0,b) := by fun_prop
  exact ((((((continuousAt_const.mul ((x.pow 2).add (y.pow 2))).add ((x.pow 4).mul u₁)).add
    ((y.pow 4).mul u₂)).add (((x.pow 2).mul (y.pow 2)).mul v)).mul (r.pow 2)).add
    (((x.mul y).mul r).mul c)).add d

private lemma wide_exact (δ : ℝ) (z : Coord) (hw : z.2.2 ≠ 0) :
    P.wide (δ,stretch δ z,z.2.2⁻¹) (uh z,vh z) = P.cost δ z * (z.2.2⁻¹)^2 := by
  dsimp only [cost,wide]
  field_simp

lemma angle_bound (R : ℝ) : ∃ r > 0, ∀ δ z, |δ| < r → ‖stretch δ z‖ < r →
    |uh z| ≤ R → |vh z| ≤ R → P.cost δ z ≤ 0 → |z.2.2| ≤ r⁻¹ := by
  have ev : ∀ᶠ a in 𝓝 (0:Outer), ∀ b ∈ Metric.closedBall (0:Box) R, 0 < P.wide a b := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro b _
    refine continuousAt_const.eventually_lt (P.wide_cont b) ?_
    simpa [Function.uncurry,wide,d] using P.dpos
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨r,hr,?_⟩
  intro δ z hd hu hx hy he
  by_contra! hw
  have inv : |z.2.2⁻¹| < r := by
    rw [abs_inv]
    simpa using (one_div_lt_one_div_of_lt (by positivity) hw)
  have nw : z.2.2 ≠ 0 := abs_pos.mp ((inv_pos.mpr hr).trans hw)
  have a : dist ((δ,stretch δ z,z.2.2⁻¹) : Outer) 0 < r := by
    simp only [dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt hd (max_lt hu inv)
  have b : (uh z,vh z) ∈ Metric.closedBall (0:Box) R := by
    simp [Metric.mem_closedBall,Prod.norm_def,hx,hy]
  have e := h a _ b
  rw [P.wide_exact δ z nw] at e
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _))) e

end Family

end Sphere.Proofs.M549Work
