import SphereWork.M506.Graph

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n m r : ℕ} {X : Points n} {f : ℝ → ℝ}

/-- Use the probe responses themselves as weight directions. If such a
direction is killed by the branch differential, pairing the differentiated
stationarity identity with its generating velocity gives a sum of squares. -/
theorem parameter_directions (h502 : M502) (h125 : M125)
    (hf : ContDiff ℝ 3 f) (hc : Configuration X) (hm : n*n ≤ m) (hr : EdgeRank X r)
    {p : Vec m → sectionSpace X} (hp : p 0 = 0) (hs : ContDiffAt ℝ 2 p 0)
    (he : ∀ᶠ w in 𝓝 0, grad (family f X m) (w,p w) = 0) :
    ∃ B : Vec r →L[ℝ] Vec m, Function.Injective ((fderiv ℝ p 0).comp B) := by
  obtain ⟨v,hi⟩ := normal_probes h502 hc hm hr
  let V : Vec r →ₗ[ℝ] sectionSpace X :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.smul_sum,mul_smul] }
  let T := (probes m X).comp (sectionSpace X).subtype
  let B := (T.comp V).toContinuousLinearMap
  refine ⟨B,?_⟩
  have hker : ((fderiv ℝ p 0).comp B).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have d : ∑ j, B x j * B x j = 0 :=
      kernel_test h125 hf hc hp hs he (B x) hx (V x)
    have zero : B x = 0 := by
      funext j
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_self_nonneg (B x i))).mp d j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hz
    have e : T (∑ i, x i • v i) = 0 := zero
    rw [map_sum] at e
    simp only [map_smul] at e
    exact funext (Fintype.linearIndependent_iff.mp hi x e)
  exact LinearMap.ker_eq_bot.mp hker

theorem directions_near {V P Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] {q : P → Z} (hq : ContDiffAt ℝ 2 q 0) {B : V →L[ℝ] P}
    (hi : Function.Injective ((fderiv ℝ q 0).comp B)) :
    ∀ᶠ w in 𝓝 0, ContDiffAt ℝ 2 q w ∧ Function.Injective ((fderiv ℝ q w).comp B) := by
  have h : ContinuousAt (fun w => (fderiv ℝ q w).comp B) 0 :=
    (hq.continuousAt_fderiv (by decide)).clm_comp continuousAt_const
  exact (hq.eventually (by decide)).and (h.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hi))

lemma at_center {V P Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {q : P → Z} {w : P} (hq : ContDiffAt ℝ 2 q w) {B : V →L[ℝ] P}
    (hi : Function.Injective ((fderiv ℝ q w).comp B)) :
    ContDiffAt ℝ 2 (fun x => q (w + B x)) 0 ∧
    Function.Injective (fderiv ℝ (fun x => q (w + B x)) 0) := by
  have h : ContDiffAt ℝ 2 q (w + B 0) := by simpa
  have a : ContDiffAt ℝ 2 (fun x => w + B x) 0 := contDiffAt_const.add B.contDiff.contDiffAt
  refine ⟨h.comp 0 a,?_⟩
  have d : HasFDerivAt (fun x => w + B x) B 0 := B.hasFDerivAt.const_add w
  have e := ((h.differentiableAt (by decide)).hasFDerivAt.comp 0 d).fderiv
  rw [map_zero,add_zero] at e
  change Function.Injective (fderiv ℝ (q ∘ fun x => w + B x) 0)
  rw [e]
  exact hi

end Sphere.Proofs.M506Work
