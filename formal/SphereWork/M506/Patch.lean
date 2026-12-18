import SphereWork.M506.Dimension
import SphereWork.M506.Branch

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory

variable {n k m r : ℕ} {X : Points n} {f : ℝ → ℝ} {ε : ℝ}

/-- Restrict the winning neighbourhood to the affine plane determined by
the probe directions. The centre need not be the original zero weight. -/
theorem patch (hf : FiniteSpectrum f k) (hc : Configuration X)
    {b : Branch X m r} {w : Vec m}
    (hw : ∀ᶠ z in 𝓝 w, b.Ready f ε z ∧ (∀ j, 0 < z j) ∧
      Minimum (dot (withNodes f z)) (b.point z)) :
    ∃ (p : Vec r → Points n) (U : Set (Vec r)),
      IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ 2 p U ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U,
        c * dist x y ≤ dist (shape (p x)) (shape (p y)) ∧
          dist (shape (p x)) (shape (p y)) ≤ C * dist x y) ∧
      Set.InjOn (fun x => shape (p x)) U ∧ dimH ((fun x => shape (p x)) '' U) = r ∧
      ∀ x ∈ U, FiniteRealizable (p x) ∧ dist (shape (p x)) (shape X) < ε ∧
        EdgeRank (p x) r ∧ Function.Injective (fderiv ℝ p x) ∧
        ∀ G L, HasType X G L → HasType (p x) G L := by
  let u (x : Vec r) := w + b.B x
  let q (x : Vec r) := b.p (u x)
  let p (x : Vec r) := sliceMap X (q x)
  let g (x : Vec r) := shape (p x)
  have h := hw.self_of_nhds.1
  have h0 : u 0 = w := by simp [u]
  have ht : Tendsto u (𝓝 0) (𝓝 w) := by
    have hu : Continuous u := continuous_const.add b.B.continuous
    exact h0 ▸ hu.tendsto 0
  have a : ContDiffAt ℝ 2 q 0 ∧ Function.Injective (fderiv ℝ q 0) :=
    at_center h.smooth h.directions
  have cs : ContDiff ℝ 2 (sliceMap X) := (slice_smooth hc).of_le (by decide)
  have hs : ContDiffAt ℝ 2 p 0 := cs.contDiffAt.comp 0 a.1
  have hi : Function.Injective (fderiv ℝ p 0) := by
    have hi' : Function.Injective (fderiv ℝ (sliceMap X) (q 0)) := by
      unfold q
      rw [h0]
      exact h.immersion
    have d := ((cs.differentiable (by decide) (q 0)).hasFDerivAt.comp 0
      (a.1.differentiableAt (by decide)).hasFDerivAt).fderiv
    change Function.Injective (fderiv ℝ (sliceMap X ∘ q) 0)
    rw [d]
    exact hi'.comp a.2
  have hder : ∀ᶠ x in 𝓝 0, Function.Injective (fderiv ℝ p x) :=
    (hs.continuousAt_fderiv (by decide)).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem hi)
  obtain ⟨s,hS,C,hC⟩ := lower a.1 a.2
  obtain ⟨K,V,hV,hK⟩ := (hs.hasStrictFDerivAt (hs.differentiableAt (by decide)).hasFDerivAt
    (by decide)).exists_lipschitzOnWith
  have he : ∀ᶠ x in 𝓝 (0:Vec r), x ∈ ball (0:Vec r) s ∧ x ∈ V :=
    inter_mem (ball_mem_nhds _ hS) hV
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually hw).and (hder.and ((hs.eventually (by decide)).and he)))
  let U := ball (0:Vec r) d
  have hl : LipschitzOnWith K g U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have le : dist (g x) (g y) ≤ dist (p x) (p y) := by
      simpa only [NNReal.coe_one,one_mul] using shape_lipschitz.dist_le_mul (p x) (p y)
    exact le.trans (hK.dist_le_mul x (hd' hx).2.2.2.2 y (hd' hy).2.2.2.2)
  have low : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ((C * b.C : ℝ≥0) : ℝ) * dist (g x) (g y) := by
    intro x hx y hy
    have ex := hd' hx
    have ey := hd' hy
    have ly : fixedSlice X (q y).val := ey.1.1.fixed ey.1.2.2
    have l : dist (q x) (q y) ≤ b.C * dist (g x) (g y) :=
      b.lower _ ex.1.1.small _ ey.1.1.small ly
    rw [NNReal.coe_mul,mul_assoc]
    exact (hC x ex.2.2.2.1 y ey.2.2.2.1).trans (mul_le_mul_of_nonneg_left l C.coe_nonneg)
  have ho : IsOpen U := isOpen_ball
  have hn : U.Nonempty := ⟨0,mem_ball_self hd⟩
  obtain ⟨lip,inj,dim⟩ := exact_dimension ho hn low hl
  refine ⟨p,U,ho,hn,fun _ hx => (hd' hx).2.2.1.contDiffWithinAt,lip,inj,dim,?_⟩
  intro x hx
  obtain ⟨⟨hr,hpos,hmin⟩,hinj,_⟩ := hd' hx
  exact ⟨finite_of_augmented_minimum hf hpos hmin,hr.near,hr.rank,hinj,
    hr.types (hr.fixed hmin)⟩

end Sphere.Proofs.M506Work
