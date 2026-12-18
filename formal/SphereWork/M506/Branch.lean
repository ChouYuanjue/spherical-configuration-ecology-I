import SphereWork.M506.Capture
import SphereWork.M506.Directions
import SphereWork.M506.Gram
import SphereWork.M506.Types

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n m r : ℕ} {X : Points n} {f : ℝ → ℝ}

/-- All branches use the same weights, but may use different directions
and different radii in their respective normal spaces. -/
structure Branch (X : Points n) (m r : ℕ) where
  p : Vec m → sectionSpace X
  B : Vec r →L[ℝ] Vec m
  δ : ℝ
  pos : 0 < δ
  radius : ℝ
  C : ℝ≥0
  lower : ∀ v ∈ ball (0:sectionSpace X) radius, ∀ u ∈ ball (0:sectionSpace X) radius,
    fixedSlice X u.val →
      dist v u ≤ C * dist (shape (sliceMap X v)) (shape (sliceMap X u))

def Branch.point (b : Branch X m r) (w : Vec m) := sliceMap X (b.p w)

structure Branch.Ready (b : Branch X m r) (f : ℝ → ℝ) (ε : ℝ) (w : Vec m) : Prop where
  smooth : ContDiffAt ℝ 2 b.p w
  directions : Function.Injective ((fderiv ℝ b.p w).comp b.B)
  immersion : Function.Injective (fderiv ℝ (sliceMap X) (b.p w))
  small : b.p w ∈ ball (0:sectionSpace X) b.radius
  config : Configuration (b.point w)
  near : dist (shape (b.point w)) (shape X) < ε
  rank : EdgeRank (b.point w) r
  captures : ∀ Y, Minimum (dot (withNodes f w)) Y → dist (shape X) (shape Y) < b.δ →
    Minimum (dot (withNodes f w)) (b.point w)
  fixed : Minimum (dot (withNodes f w)) (b.point w) → fixedSlice X (b.p w).val
  types : fixedSlice X (b.p w).val → ∀ G L, HasType X G L → HasType (b.point w) G L

theorem prepare (h501 : M501) (h502 : M502) (h125 : M125) (h129 : M129)
    (hf : ContDiff ℝ 3 f) (hx : Minimum (dot f) X) (hR : FullRank X)
    (hn : Nondegenerate f X) (hr : EdgeRank X r) (hm : n*n ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ b : Branch X m r, ∀ᶠ w in 𝓝 0, b.Ready f ε w := by
  have hc := hx.1
  obtain ⟨p,hp,hs,heq,hu⟩ := graph m h125 hf hx hn
  obtain ⟨B,hB⟩ := parameter_directions h502 h125 hf hc hm hr hp hs heq
  obtain ⟨d,hd,hcap⟩ := capture hc hp hs hu
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp (slice_config hc)
  obtain ⟨s,hS,hsa,C,hC⟩ := shape_slice_lower hc hR h129 ha (fun _ hv => ha' hv)
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa [hp] using hs.continuousAt.tendsto
  have ht' : Tendsto (fun w => sliceMap X (p w)) (𝓝 0) (𝓝 X) := by
    simpa only [Function.comp_def,slice_zero] using
      ((slice_smooth hc).continuous.tendsto 0).comp ht
  have hi : Function.Injective (fderiv ℝ (sliceMap X) 0) := by
    rw [(slice_strict hc).hasFDerivAt.fderiv]
    exact fun _ _ eq => Subtype.ext eq
  have hab : ∀ᶠ v in 𝓝 0, Function.Injective (fderiv ℝ (sliceMap X) v) :=
    ((slice_smooth hc).continuous_fderiv (by decide)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem hi)
  have hnear := (shape_lipschitz.continuous.tendsto X).comp ht'
  refine ⟨⟨p,B,d,hd,s,C,hC⟩,?_⟩
  filter_upwards [directions_near hs hB,ht.eventually hab,ht.eventually (ball_mem_nhds _ hS),
    hnear.eventually (ball_mem_nhds _ he),ht'.eventually (rank_near h502 hc hr),
    hcap,ht.eventually (type_near h501 hc hR)] with w hdir hi' hw hw' hRank hg htype
  have cy := ha' ((mem_ball.mp hw).trans_le hsa)
  exact ⟨hdir.1,hdir.2,hi',hw,cy,hw',hRank cy,hg.1,hg.2,htype⟩

end Sphere.Proofs.M506Work
