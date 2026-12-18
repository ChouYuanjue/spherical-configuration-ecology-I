import SphereWork.M564.Rank

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Module

variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

private lemma axis_on (K : Submodule ℝ U) (A : U →ₗ[ℝ] ℝ)
    (k : finrank ℝ K ≤ 1) (u : U) (b : u ∈ K) (ne : A u ≠ 0) (v : U)
    (h : v ∈ K) (a : A v = 0) : v = 0 := by
  let D := A.domRestrict K
  have onto : LinearMap.range D = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨(t / A u) • (⟨u,b⟩ : K),?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ _ ne
  have r := D.finrank_range_add_finrank_ker
  rw [onto,finrank_top,finrank_self] at r
  have z : LinearMap.ker D = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact congrArg Subtype.val (LinearMap.ker_eq_bot'.mp z ⟨v,h⟩ a)

private lemma four_on (K : Submodule ℝ U) (A : U →ₗ[ℝ] Third)
    (dim : finrank ℝ K = 4) (inj : ∀ v ∈ K, A v = 0 → v = 0) :
    ∃ L : Third →L[ℝ] Vec 4, ∀ v ∈ K, L (A v) = 0 → v = 0 := by
  let C := A.domRestrict K
  have zero : LinearMap.ker C = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v,hv⟩ e
    exact Subtype.ext (inj v hv e)
  obtain ⟨J,j⟩ := C.exists_leftInverse_of_injective zero
  let q : K ≃ₗ[ℝ] Vec 4 := LinearEquiv.ofFinrankEq _ _ (by rw [dim]; simp [Vec])
  refine ⟨(q.toLinearMap.comp J).toContinuousLinearMap,fun v s t => ?_⟩
  let w : K := ⟨v,s⟩
  have eq : J (C w) = w := DFunLike.congr_fun j w
  have b : q (J (C w)) = 0 := t
  rw [eq] at b
  exact congrArg Subtype.val (q.map_eq_zero_iff.mp b)

private lemma detect (h332 : M332) (h422 : M422) (h562 : M562) (v : V)
    (h : lin both v = 0) (a : lin axis v = 0) : v = 0 := by
  obtain ⟨u,b,ne⟩ := twist_dir h332 h422
  exact axis_on _ (lin axis).toLinearMap (kernel_le h332 h562) u b ne v h a

private def two : V →ₗ[ℝ] Vec 8 × ℝ :=
  (lin strong).toLinearMap.prod (lin axis).toLinearMap

private lemma two_full (h332 : M332) (h422 : M422) (h562 : M562) :
    Function.Surjective two := by
  rintro ⟨x,t⟩
  obtain ⟨u,e⟩ := strong_onto h332 h562 x
  obtain ⟨v,f,a⟩ := twist_dir h332 h422
  rw [both_lin] at f
  have b : lin strong v = 0 := congrArg Prod.fst f
  refine ⟨u + ((t - lin axis u) / lin axis v) • v,?_⟩
  apply Prod.ext
  · change lin strong _ = x
    rw [map_add,map_smul,e,b,smul_zero,add_zero]
  · change lin axis _ = t
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ a,add_sub_cancel]

/-- Select four linear observations of the third tensor. Their differentials
separate the kernel left after fixing both the strong rows and the angle. -/
theorem select_four (h332 : M332) (h422 : M422) (h562 : M562) :
    ∃ L : Third →L[ℝ] Vec 4, ∀ v : V, lin strong v = 0 → L (lin cub v) = 0 →
      lin axis v = 0 → v = 0 := by
  let K := LinearMap.ker two
  have r := two.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (two_full h332 h422 h562),finrank_top,dimV,
    finrank_prod,finrank_self] at r
  have h : finrank ℝ (Vec 8) = 8 := by simp [Vec]
  have dim : finrank ℝ K = 4 := by unfold K; omega
  have inj (v : V) (hv : v ∈ K) (hc : lin cub v = 0) : v = 0 := by
    have hx : two v = 0 := hv
    have hs : lin strong v = 0 := congrArg Prod.fst hx
    have ha : lin axis v = 0 := congrArg Prod.snd hx
    exact detect h332 h422 h562 v (by rw [both_lin,hs,hc]; rfl) ha
  obtain ⟨L,l⟩ := four_on K (lin cub).toLinearMap dim inj
  exact ⟨L,fun v s t a => l v (show two v = 0 from Prod.ext s a) t⟩

end Sphere.Proofs.M564Work
