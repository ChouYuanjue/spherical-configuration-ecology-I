import SphereWork.M582.Chart

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- A basis lifts to a continuous family of bases near the initial point. -/
private lemma span_near {P V : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : P → Submodule ℝ V)
    (lift : ∀ v : V, ∃ F : P → V, Continuous F ∧ F p = v ∧ ∀ x, F x ∈ S x) :
    ∀ᶠ x in 𝓝 p, ∀ v : V, v ∈ S x := by
  let b := Module.finBasis ℝ V
  choose F c e m using fun i => lift (b i)
  have h : Tendsto (fun x i => F i x) (𝓝 p) (𝓝 (⇑b)) :=
    tendsto_pi_nhds.mpr fun i => (e i) ▸ (c i).tendsto p
  filter_upwards [h.eventually b.linearIndependent.eventually] with x hx
  have s := hx.span_eq_top_of_card_eq_finrank' (by simp)
  have l : Submodule.span ℝ (Set.range (fun i => F i x)) ≤ S x :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => m i x)
  rw [s] at l
  exact fun v => l (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))

variable {n d : ℕ} {X : Points n}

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

variable (e : Vec d ≃L[ℝ] sectionSpace X)

private lemma total_zero (cx : Configuration X) (v : Points n) :
    ∃ a : Vec d, ∃ p : Vec n × skew, fderiv ℝ (chart e) 0 a + extra n (chart e 0) p = v := by
  obtain ⟨w,t,A,nw,h⟩ := splitAmbient cx v
  obtain ⟨u,eu⟩ := e.surjective ⟨w,nw⟩
  refine ⟨u,(t,A),?_⟩
  rw [chart_d e cx,eu,chart_zero]
  funext i
  change w i + (t i • X i + A.val (X i)) = v i
  rw [← add_assoc,h]

private lemma total_surj (cx : Configuration X) :
    ∀ᶠ x in 𝓝 (0 : Vec d), ∀ v : Points n, ∃ a : Vec d, ∃ p : Vec n × skew,
      fderiv ℝ (chart e) x a + extra n (chart e x) p = v := by
  let D := fderiv ℝ (chart e)
  let S (x : Vec d) := LinearMap.range (D x).toLinearMap ⊔ LinearMap.range (extra n (chart e x))
  have c : Continuous D := (chart_reg e cx).continuous_fderiv (by decide)
  have s : ∀ᶠ x in 𝓝 (0 : Vec d), ∀ v : Points n, v ∈ S x := by
    apply span_near S
    intro v
    obtain ⟨a,p,h⟩ := total_zero e cx v
    refine ⟨fun x => D x a + extra n (chart e x) p, ?_,h,fun x => ?_⟩
    · have ce := ((extra n).flip p).continuous_of_finiteDimensional
      exact (c.clm_apply continuous_const).add (ce.comp (chart_reg e cx).continuous)
    · exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨p,rfl⟩,rfl⟩
  filter_upwards [s] with x hx
  intro v
  obtain ⟨_,⟨a,rfl⟩,_,⟨p,rfl⟩,eq⟩ := Submodule.mem_sup.mp (hx v)
  exact ⟨a,p,eq⟩

private lemma velocity_orth (cx : Configuration X) (x a : Vec d) (i : Fin n) :
    ⟪chart e x i, fderiv ℝ (chart e) x a i⟫ = 0 := by
  have h := ((chart_reg e cx).differentiable (by decide) x).hasFDerivAt
  have d := hasDerivAt_pi.mp (h.comp_hasDerivAt_of_eq 0 (line_d x a 0) (by simp)) i
  have b := d.inner ℝ d
  have eq : (fun t : ℝ => ⟪chart e (x+t • a) i,chart e (x+t • a) i⟫) = fun _ => (1:ℝ) := by
    funext t; rw [real_inner_self_eq_norm_sq,chart_unit e cx _ i,one_pow]
  simp only [Function.comp_apply] at b
  rw [eq] at b
  have z := b.unique (hasDerivAt_const _ _)
  simp only [zero_smul,add_zero] at z
  rw [real_inner_comm (chart e x i)] at z
  linarith

/-- The original normal coordinates still complement the rotation orbit at
neighbouring configurations. Radial directions have coefficient zero. -/
theorem velocities (cx : Configuration X) :
    ∀ᶠ x in 𝓝 (0 : Vec d), ∀ v, Tangent (chart e x) v → ¬ Rotational (chart e x) v →
      ∃ a : Vec d, ∃ A : skew, a ≠ 0 ∧
        ∀ i, v i = fderiv ℝ (chart e) x a i + A.val (chart e x i) := by
  filter_upwards [total_surj e cx] with x hx
  intro v t nr
  obtain ⟨a,⟨b,A⟩,ev⟩ := hx v
  have w (i) : v i = fderiv ℝ (chart e) x a i + A.val (chart e x i) := by
    have eq : v i = fderiv ℝ (chart e) x a i +
        (b i • chart e x i + A.val (chart e x i)) := congrFun ev.symm i
    have sk := A.property (chart e x i) (chart e x i)
    rw [real_inner_comm (chart e x i)] at sk
    have h := t i
    rw [eq,inner_add_right,inner_add_right,velocity_orth e cx,real_inner_smul_right,
      real_inner_self_eq_norm_sq,chart_unit e cx x i] at h
    rw [eq,show b i = 0 by linarith,zero_smul,zero_add]
  refine ⟨a,A,fun z => nr ⟨A.val.toLinearMap,A.property,fun i => ?_⟩,w⟩
  rw [w,z,map_zero,Pi.zero_apply,zero_add]
  rfl

end Sphere.Proofs.M582Work
