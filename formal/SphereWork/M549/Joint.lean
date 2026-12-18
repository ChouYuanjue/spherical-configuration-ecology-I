import SphereWork.M549.Family

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Partial derivatives with the parameters kept in their domains.
This lets the subsequent compactness steps use a single neighborhood. -/

section
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → V → W} {p : U × V} {m n : WithTop ℕ∞}

lemma joint_fderiv (hf : ContDiffAt ℝ n (Function.uncurry f) p) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (fun z : U × V => fderiv ℝ (f z.1) z.2) p := by
  let H := fun y : U × V => f y.1
  have hh : ContDiffAt ℝ n (Function.uncurry H) (p,p.2) :=
    hf.comp (f := fun z : (U × V) × V => (z.1.1,z.2)) (p,p.2)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact hh.fderiv (g := Prod.snd) contDiffAt_snd hm

lemma joint_hess (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    ContinuousAt (fun z : U × V => fderiv ℝ (fderiv ℝ (f z.1)) z.2) p := by
  exact (joint_fderiv (f := fun t => fderiv ℝ (f t)) (m := 0) (n := 1)
    (joint_fderiv hf (by norm_num)) (by norm_num)).continuousAt

lemma fixed_smooth (hf : ContDiffAt ℝ n (Function.uncurry f) p) :
    ContDiffAt ℝ n (f p.1) p.2 :=
  hf.comp (f := fun x => (p.1,x)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
lemma uniform_at {P : U → V → Prop} {u : U} {v : V}
    (h : ∀ᶠ p in 𝓝 (u,v), P p.1 p.2) :
    ∃ r > 0, ∀ᶠ t in 𝓝 u, ∀ y, dist y v < r → P t y := by
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds u hr] with t ht y hy
  exact near (show dist (t,y) (u,v) < r from max_lt ht hy)

end

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

lemma deriv_joint (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (P.g p.1) p.2) (0,x) :=
  (partial_smooth (P.smooth x)).continuousAt

lemma deriv2_joint (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv 2 (P.g p.1) p.2) (0,x) := by
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  exact (partial_smooth (F := fun t => deriv (P.g t))
    (partial_smooth (P.smooth x))).continuousAt

section
variable {S : Type} [TopologicalSpace S] {p : S} {θ : S → ℝ}
    {X v : S → Points 8} (hθ : ContinuousAt θ p) (θ0 : θ p = 0)
    (hx : ContinuousAt X p) (hv : ContinuousAt v p)
include hθ θ0 hx hv

lemma first_joint :
    ContinuousAt (fun z => firstVar (P.g (θ z)) (X z) (v z)) p := by
  unfold firstVar
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hi : ContinuousAt (fun z => X z i) p := (continuous_apply i).continuousAt.comp hx
  have vi : ContinuousAt (fun z => v z i) p := (continuous_apply i).continuousAt.comp hv
  have vj : ContinuousAt (fun z => v z j) p := (continuous_apply j).continuousAt.comp hv
  have hj : ContinuousAt (fun z => X z j) p := (continuous_apply j).continuousAt.comp hx
  have r : ContinuousAt (fun z => deriv (P.g (θ z)) ⟪X z i,X z j⟫) p := by
    apply ContinuousAt.comp (g := fun y : ℝ × ℝ => deriv (P.g y.1) y.2)
      (f := fun z => (θ z,⟪X z i,X z j⟫)) _ (hθ.prodMk (hi.inner hj))
    rw [θ0]
    exact P.deriv_joint _
  have d : ContinuousAt (fun z => edgeD (X z) (v z) i j) p := (vi.inner hj).add (hi.inner vj)
  exact (r.mul d).tendsto

lemma second_joint :
    ContinuousAt (fun z => secondVar (P.g (θ z)) (X z) (v z)) p := by
  unfold secondVar
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hi : ContinuousAt (fun z => X z i) p := (continuous_apply i).continuousAt.comp hx
  have vi : ContinuousAt (fun z => v z i) p := (continuous_apply i).continuousAt.comp hv
  have vj : ContinuousAt (fun z => v z j) p := (continuous_apply j).continuousAt.comp hv
  have hj : ContinuousAt (fun z => X z j) p := (continuous_apply j).continuousAt.comp hx
  have a : ContinuousAt (fun z => (θ z,⟪X z i,X z j⟫)) p := hθ.prodMk (hi.inner hj)
  have r : ContinuousAt (fun z => deriv (P.g (θ z)) ⟪X z i,X z j⟫) p := by
    apply ContinuousAt.comp (g := fun y : ℝ × ℝ => deriv (P.g y.1) y.2)
      (f := fun z => (θ z,⟪X z i,X z j⟫)) _ a
    rw [θ0]
    exact P.deriv_joint _
  have s : ContinuousAt (fun z => iteratedDeriv 2 (P.g (θ z)) ⟪X z i,X z j⟫) p := by
    apply ContinuousAt.comp (g := fun y : ℝ × ℝ => iteratedDeriv 2 (P.g y.1) y.2)
      (f := fun z => (θ z,⟪X z i,X z j⟫)) _ a
    rw [θ0]
    exact P.deriv2_joint _
  have d : ContinuousAt (fun z => edgeD (X z) (v z) i j) p := by unfold edgeD; fun_prop
  exact ((s.mul (d.pow 2)).add (r.mul (show ContinuousAt (fun z =>
    2 * ⟪v z i,v z j⟫ - ⟪X z i,X z j⟫ * (‖v z i‖^2 + ‖v z j‖^2)) p from
      (continuousAt_const.mul (vi.inner vj)).sub ((hi.inner hj).mul ((vi.norm.pow 2).add (vj.norm.pow 2)))))).tendsto

end
end Family

end Sphere.Proofs.M549Work
