import SphereWork.M584.Action
import SphereWork.M584.Convex
import SphereWork.M584.Shape
import SphereWork.M584.Positive

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {f g : ℝ → ℝ} {X : Points 8} {D : ℝ}

def BestOn (f : ℝ → ℝ) (X : Points 8) (r : ℝ) (x : sectionSpace X) : Prop :=
  x ∈ closedBall (0 : sectionSpace X) r ∧
  ∀ y ∈ closedBall (0 : sectionSpace X) r,
    Energy (dot f) (sliceMap X x) ≤ Energy (dot f) (sliceMap X y) ∧
    (Energy (dot f) (sliceMap X x) = Energy (dot f) (sliceMap X y) → y = x)

lemma best_fixed {r : ℝ} {x : sectionSpace X} (best : BestOn f X r x) :
    fixedSlice X x.val := by
  have nx : normalSlice X x.val := x.property
  refine ⟨nx,?_⟩
  intro Q σ he i
  obtain ⟨hu,eu,es⟩ := act nx he
  let u : sectionSpace X := ⟨_,hu⟩
  have m : u ∈ closedBall (0 : sectionSpace X) r := by
    rw [mem_closedBall,dist_zero_right]
    exact eu.trans_le (mem_closedBall_zero_iff.mp best.1)
  have eq : u = x := (best.2 u m).2 (energy_move _ Q.symm σ es).symm
  have e : Q.symm (x.val (σ i)) = x.val i :=
    congrArg (fun a : sectionSpace X => a.val i) eq
  exact Q.symm_apply_eq.mp e

def Eligible (f : ℝ → ℝ) (Y : Points 8) : Prop :=
  Configuration Y ∧ Centered Y ∧ HasType Y D2d [4,4] ∧ EdgeRank Y 2 ∧
  ∀ v, normalSlice Y v → v ≠ 0 → 0 < secondVar f Y v

/-- The minimizer of the finite-penalty objective has all the symmetries
of the reference. In particular the remaining, possibly huge, penalty vanishes. -/
lemma choose_best (h501 : M501) (cx : Configuration X) (rk : FullRank X)
    (tx : HasType X D2d [4,4]) (rank : ∀ᶠ Y in 𝓝 X, Configuration Y →
      HasType Y D2d [4,4] → EdgeRank Y 2)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hp : ∀ v, normalSlice X v → v ≠ 0 → 0 < secondVar (addLine f D) X v) :
    ∃ r > 0, ∀ᶠ h in 𝓝 (0:ℝ), ∃ x : sectionSpace X,
      BestOn (adjusted f g D h) X r x ∧ Eligible (adjusted f g D h) (sliceMap X x) := by
  obtain ⟨s,_,hs,_,group,_⟩ := h501 _ _ _ _ cx rk tx
  have c : Continuous (fun z : ℝ × sectionSpace X => sliceMap X z.2) :=
    (slice_smooth cx).continuous.comp continuous_snd
  have e : Tendsto (fun z : ℝ × sectionSpace X => sliceMap X z.2) (𝓝 0) (𝓝 X) := by
    simpa only [Prod.snd_zero,slice_zero] using c.tendsto 0
  have joint : Tendsto (fun z : ℝ × sectionSpace X => (z.1,sliceMap X z.2)) (𝓝 0)
      (𝓝 (0,X)) := (continuous_fst.tendsto 0).prodMk_nhds e
  have ev : ∀ᶠ z in 𝓝 (0 : ℝ × sectionSpace X),
      (∀ w, w ≠ 0 → 0 < hessian (objective f g D X) z w) ∧
      (fixedSlice X z.2.val → Eligible (adjusted f g D z.1) (sliceMap X z.2)) := by
    filter_upwards [objective_pos hf hg cx hp, e.eventually rank,
      joint.eventually (positive_near hf hg hp),ball_mem_nhds (0 : ℝ × sectionSpace X) hs]
      with z hz rz pz sz
    refine ⟨hz,fun fixed => ?_⟩
    rw [mem_ball,dist_zero_right,Prod.norm_def] at sz
    obtain ⟨cy,ty⟩ := group _ fixed (max_lt_iff.mp sz).2
    exact ⟨cy,centered_of_type cy ty,ty,rz cy ty,pz⟩
  obtain ⟨d,hd,good⟩ := Metric.eventually_nhds_iff.mp ev
  let r := d/2
  have hr : 0 < r := half_pos hd
  refine ⟨r,hr,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) hd] with h small
  have test (x : sectionSpace X) (m : x ∈ closedBall (0 : sectionSpace X) r) :=
    good (y := (h,x)) (by
      rw [dist_zero_right,Prod.norm_def]
      rw [mem_ball,dist_zero_right] at small
      exact max_lt small ((mem_closedBall_zero_iff.mp m).trans_lt (half_lt_self hd)))
  obtain ⟨x,m,best⟩ := unique_ball (t := h) (objective_reg hf hg D cx) hr
    (fun x mx => (test x mx).1)
  have bx : BestOn (adjusted f g D h) X r x := ⟨m,best⟩
  exact ⟨x,bx,(test x m).2 (best_fixed bx)⟩

end Sphere.Proofs.M584Work
