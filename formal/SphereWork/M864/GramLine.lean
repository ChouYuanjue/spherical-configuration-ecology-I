import SphereWork.M864.MotionBlock
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FunProp

/-! Realization of the fixed-kernel Gram line.  Diagonalize a single symmetric
operator once and vary only its positive square-root eigenvalues.  This
gives an explicit continuous lift to actual seven-point configurations. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology
open Filter

lemma killed_kernel_factors {X v : Points 7} (hX : FullRank X)
    (hv : ∀ z∈kernelSpace X, vertexMap v z=0) :
    ∃ B : E →ₗ[ℝ] E, ∀ i, v i=B (X i) := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hX))
  refine ⟨(vertexMap v).comp R,fun i => ?_⟩
  have hr (x : E) : vertexMap X (R x)=x := LinearMap.congr_fun hR x
  have hker : coeffBasis i-R (X i) ∈ kernelSpace X :=
    LinearMap.mem_ker.mpr (by rw [map_sub,vertexMap_basis,hr,sub_self])
  have h := hv _ hker
  rw [map_sub,vertexMap_basis,sub_eq_zero] at h
  exact h

lemma symmetric_direction {X v : Points 7} (hX : FullRank X)
    (hv : ∀ z∈kernelSpace X, vertexMap v z=0) :
    ∃ D : E →ₗ[ℝ] E, D.IsSymmetric ∧
      ∀ i j, ⟪D (X i),X j⟫=edgeD X v i j := by
  obtain ⟨B,hB⟩ := killed_kernel_factors hX hv
  refine ⟨B+B.adjoint,?_ ,?_⟩
  · intro x y
    simp only [LinearMap.add_apply,inner_add_left,inner_add_right,
      LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
    ring
  · intro i j
    unfold edgeD
    rw [hB i,hB j,LinearMap.add_apply,inner_add_left,LinearMap.adjoint_inner_left]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma sqrt_family (D : E →ₗ[ℝ] E) (hD : D.IsSymmetric) :
    ∃ F : ℝ → E →ₗ[ℝ] E, F 0=LinearMap.id ∧
      (∀ x : E, Continuous fun t => F t x) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ x y : E, ⟪F t x,F t y⟫ = ⟪x,y⟫ + t*⟪D x,y⟫ := by
  classical
  let b := hD.eigenvectorBasis (finrank_euclideanSpace_fin : Module.finrank ℝ E=3)
  let eig := hD.eigenvalues (finrank_euclideanSpace_fin : Module.finrank ℝ E=3)
  let F (t : ℝ) : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => √(1+t*eig i) • b i)
  have hf (t : ℝ) (i : Fin 3) : F t (b i)=√(1+t*eig i) • b i :=
    b.toBasis.constr_basis ℝ (fun j : Fin 3 => √(1+t*eig j) • b j) i
  have hd (i : Fin 3) : D (b i)=eig i • b i :=
    hD.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hzero : F 0=LinearMap.id := by
    apply b.toBasis.ext
    intro i
    change F 0 (b i)=b i
    rw [hf,zero_mul,add_zero,Real.sqrt_one,one_smul]
  have hc (x : E) : Continuous fun t => F t x := by
    have he (t : ℝ) : F t x=∑ i,(b.repr x i*√(1+t*eig i)) • b i := by
      calc
        F t x = F t (∑ i,b.repr x i • b i) := congrArg (F t) (b.sum_repr x).symm
        _ = _ := by simp only [map_sum,map_smul,hf,smul_smul]
    simp only [he]
    fun_prop
  refine ⟨F,hzero,hc,?_⟩
  have hpos (i : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ), 0<1+t*eig i := by
    have hc' : Continuous fun t : ℝ => 1+t*eig i := by fun_prop
    exact hc'.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0*eig i))
  filter_upwards [Filter.eventually_all.mpr hpos] with t ht
  have H : (F t).adjoint.comp (F t) = LinearMap.id + t • D := by
    apply b.toBasis.ext
    intro i
    apply b.repr.injective
    apply PiLp.ext
    intro j
    rw [b.repr_apply_apply,b.repr_apply_apply,real_inner_comm _ (b j),real_inner_comm _ (b j)]
    change ⟪(F t).adjoint (F t (b i)),b j⟫=⟪b i+t • D (b i),b j⟫
    rw [LinearMap.adjoint_inner_left,hf,hf,hd,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,b.inner_eq_ite]
    by_cases hij : i=j
    · subst j
      simp only [ite_true, eq_self, mul_one,←pow_two,Real.sq_sqrt (ht i).le]
    · simp only [if_neg hij,mul_zero,add_zero]
  intro x y
  have h := congrArg (fun A : E →ₗ[ℝ] E => ⟪A x,y⟫) H
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    LinearMap.adjoint_inner_left,inner_add_left,real_inner_smul_left] using h

lemma gram_line_path {X v : Points 7} (hX : Configuration X) (hX' : FullRank X)
    (hv : Tangent X v) (hkill : ∀ z∈kernelSpace X,vertexMap v z=0) :
    ∃ Y : ℝ → Points 7, Continuous Y ∧ Y 0=X ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Configuration (Y t) ∧
        gramEdges (Y t)=gramEdges X+t • edgeVelocity X v := by
  obtain ⟨D,hD,hde⟩ := symmetric_direction hX' hkill
  obtain ⟨F,hF0,hFc,hFb⟩ := sqrt_family D hD
  let Y (t : ℝ) : Points 7 := fun i => F t (X i)
  have hY0 : Y 0=X := by
    funext i
    change F 0 (X i)=X i
    rw [hF0]
    rfl
  have hYc : Continuous Y := continuous_pi (fun i => hFc (X i))
  have hm (ij : Fin 7 × Fin 7) : ∀ᶠ t in 𝓝 (0:ℝ),
      ij.1≠ij.2 → Y t ij.1≠Y t ij.2 := by
    by_cases he : ij.1=ij.2
    · exact Filter.Eventually.of_forall (fun _ h => (h he).elim)
    · have hi : IsOpen {t : ℝ | Y t ij.1≠Y t ij.2} :=
        (isClosed_eq ((continuous_apply ij.1).comp hYc)
          ((continuous_apply ij.2).comp hYc)).isOpen_compl
      have h0 : (0:ℝ) ∈ {t : ℝ | Y t ij.1≠Y t ij.2} := by
        change Y 0 ij.1≠Y 0 ij.2
        rw [hY0]
        exact fun h => he (hX.1 h)
      filter_upwards [hi.mem_nhds h0] with t ht _
      exact ht
  refine ⟨Y,hYc,hY0,?_⟩
  filter_upwards [hFb, Filter.eventually_all.mpr hm] with t ht hinj
  have hu (i : Fin 7) : ‖Y t i‖=1 := by
    have hd : edgeD X v i i=0 := by
      unfold edgeD
      rw [real_inner_comm (X i) (v i),hv i,zero_add]
    have hsq : ‖Y t i‖^2=1 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪F t (X i),F t (X i)⟫=1
      rw [ht,hde,hd,mul_zero,add_zero,real_inner_self_eq_norm_sq,hX.2,one_pow]
    nlinarith [norm_nonneg (Y t i)]
  refine ⟨⟨?_,hu⟩,?_⟩
  · intro i j hij
    by_contra h
    exact (hinj (i,j) h) hij
  · funext e
    change ⟪F t (X e.val.1),F t (X e.val.2)⟫ =
      ⟪X e.val.1,X e.val.2⟫+t*edgeD X v e.val.1 e.val.2
    rw [ht,hde]

end Sphere.Proofs.M864Work
