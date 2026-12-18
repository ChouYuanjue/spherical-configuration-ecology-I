/- Adapted from SphereWork/M582/Tangent.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M564.Calculus

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- A basis lifts to a continuous family of bases near the initial point. -/
private lemma span_near {P V : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : P → Submodule ℝ V)
    (lift : ∀ v : V, ∃ F : P → V, ContinuousAt F p ∧ F p = v ∧ ∀ x, F x ∈ S x) :
    ∀ᶠ x in 𝓝 p, ∀ v : V, v ∈ S x := by
  let b := Module.finBasis ℝ V
  choose F c e m using fun i => lift (b i)
  have h : Tendsto (fun x i => F i x) (𝓝 p) (𝓝 (⇑b)) :=
    tendsto_pi_nhds.mpr fun i => (e i) ▸ (c i).tendsto
  filter_upwards [h.eventually b.linearIndependent.eventually] with x hx
  have s := hx.span_eq_top_of_card_eq_finrank' (by simp)
  have l : Submodule.span ℝ (Set.range (fun i => F i x)) ≤ S x :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => m i x)
  rw [s] at l
  exact fun v => l (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))

private def extra (n : ℕ) :
    Points n →ₗ[ℝ] (Vec n × skew) →ₗ[ℝ] Points n where
  toFun Y :=
    { toFun := fun (p : Vec n × skew) i => p.1 i • Y i + p.2.val (Y i)
      map_add' := by
        intro p r
        funext i
        change (p.1 i + r.1 i) • Y i + (p.2.val + r.2.val) (Y i) = _
        rw [add_smul,add_apply,add_add_add_comm]
        rfl
      map_smul' := by
        intro c p
        funext i
        change (c*p.1 i) • Y i + (c • p.2.val) (Y i) = c • (p.1 i • Y i + p.2.val (Y i))
        rw [mul_smul,smul_add]; rfl }
  map_add' := by
    intro Y Z
    apply LinearMap.ext
    intro p
    funext i
    change p.1 i • (Y i + Z i) + p.2.val (Y i + Z i) = _
    rw [smul_add,map_add,add_add_add_comm]
    rfl
  map_smul' := by
    intro c Y
    apply LinearMap.ext
    intro p
    funext i
    change p.1 i • (c • Y i) + p.2.val (c • Y i) = c • (p.1 i • Y i + p.2.val (Y i))
    rw [smul_comm,map_smul,smul_add]

namespace Coords

variable (C : Coords)

private lemma onto_subtype (w : V) :
    fderiv ℝ C.pts 0 (fderiv ℝ (param C.L) 0 w) = w.val := by
  have e : C.pts ∘ param C.L =ᶠ[𝓝 (0:V)] sliceMap B := by
    filter_upwards [C.left] with v hv
    rw [Function.comp_apply,pts,hv]
  have d₀ : HasFDerivAt C.pts (fderiv ℝ C.pts 0) (param C.L 0) := by
    rw [C.origin]
    exact (C.pts_reg.differentiableAt (by decide)).hasFDerivAt
  have h := d₀.comp 0 ((param_reg C.L).differentiable (by decide) 0).hasFDerivAt
  have d := h.unique ((slice_strict configured).hasFDerivAt.congr_of_eventuallyEq e)
  exact DFunLike.congr_fun d w

private lemma total_zero (v : Points 8) :
    ∃ a : Z, ∃ p : Vec 8 × skew, fderiv ℝ C.pts 0 a + extra 8 (C.pts 0) p = v := by
  obtain ⟨w,t,A,nw,h⟩ := splitAmbient configured v
  refine ⟨fderiv ℝ (param C.L) 0 ⟨w,nw⟩,(t,A),?_⟩
  rw [C.onto_subtype,C.pts_zero]
  funext i
  change w i + (t i • B i + A.val (B i)) = v i
  rw [← add_assoc,h]

private lemma total_surj :
    ∀ᶠ x in 𝓝 (0 : Z), ∀ v : Points 8, ∃ a : Z, ∃ p : Vec 8 × skew,
      fderiv ℝ C.pts x a + extra 8 (C.pts x) p = v := by
  let D := fderiv ℝ C.pts
  let S (x : Z) := LinearMap.range (D x).toLinearMap ⊔ LinearMap.range (extra 8 (C.pts x))
  have c : ContinuousAt D 0 := (C.pts_reg.fderiv_right (m := 1) (by decide)).continuousAt
  have s : ∀ᶠ x in 𝓝 (0 : Z), ∀ v : Points 8, v ∈ S x := by
    apply span_near S
    intro v
    obtain ⟨a,p,h⟩ := C.total_zero v
    refine ⟨fun x => D x a + extra 8 (C.pts x) p, ?_,h,fun x => ?_⟩
    · have ce := ((extra 8).flip p).continuous_of_finiteDimensional
      exact (c.clm_apply continuousAt_const).add (ce.continuousAt.comp C.pts_reg.continuousAt)
    · exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨p,rfl⟩,rfl⟩
  filter_upwards [s] with x hx
  intro v
  obtain ⟨_,⟨a,rfl⟩,_,⟨p,rfl⟩,eq⟩ := Submodule.mem_sup.mp (hx v)
  exact ⟨a,p,eq⟩

private lemma velocity_orth (x a : Z) (hx : ContDiffAt ℝ 2 C.pts x) (i : Fin 8) :
    ⟪C.pts x i, fderiv ℝ C.pts x a i⟫ = 0 := by
  have h := (hx.differentiableAt (by decide)).hasFDerivAt
  have d := hasDerivAt_pi.mp (h.comp_hasDerivAt_of_eq 0 (line_d x a 0) (by simp)) i
  have b := d.inner ℝ d
  have eq : (fun t : ℝ => ⟪C.pts (x+t • a) i,C.pts (x+t • a) i⟫) = fun _ => (1:ℝ) := by
    funext t; rw [real_inner_self_eq_norm_sq,C.unit _ i,one_pow]
  simp only [Function.comp_apply] at b
  rw [eq] at b
  have z := b.unique (hasDerivAt_const _ _)
  simp only [zero_smul,add_zero] at z
  rw [real_inner_comm (C.pts x i)] at z
  linarith

/-- The original normal coordinates still complement the rotation orbit at
neighbouring configurations. Radial directions have coefficient zero. -/
theorem velocities :
    ∀ᶠ x in 𝓝 (0 : Z), ∀ v, Tangent (C.pts x) v → ¬ Rotational (C.pts x) v →
      ∃ a : Z, ∃ A : skew, a ≠ 0 ∧
        ∀ i, v i = fderiv ℝ C.pts x a i + A.val (C.pts x i) := by
  filter_upwards [C.total_surj,C.pts_reg.eventually (by decide)] with x hx reg
  intro v t nr
  obtain ⟨a,⟨b,A⟩,ev⟩ := hx v
  have w (i) : v i = fderiv ℝ C.pts x a i + A.val (C.pts x i) := by
    have eq : v i = fderiv ℝ C.pts x a i +
        (b i • C.pts x i + A.val (C.pts x i)) := congrFun ev.symm i
    have sk := A.property (C.pts x i) (C.pts x i)
    rw [real_inner_comm (C.pts x i)] at sk
    have h := t i
    rw [eq,inner_add_right,inner_add_right,C.velocity_orth x a reg,real_inner_smul_right,
      real_inner_self_eq_norm_sq,C.unit x i] at h
    rw [eq,show b i = 0 by linarith,zero_smul,zero_add]
  refine ⟨a,A,fun z => nr ⟨A.val.toLinearMap,A.property,fun i => ?_⟩,w⟩
  rw [w,z,map_zero,Pi.zero_apply,zero_add]
  rfl

end Coords

end Sphere.Proofs.M564Work
