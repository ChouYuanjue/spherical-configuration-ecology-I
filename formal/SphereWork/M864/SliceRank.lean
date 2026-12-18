import SphereWork.M864.SliceForms
import SphereWork.M864.KernelPhi
import SphereWork.M864.BfullKernel
import SphereWork.M864.RankBounds
import Mathlib.Analysis.Matrix.Spectrum

/-! Rank bounds for the restricted compression map on the zero-mass slice. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- The coefficient space with its standard Euclidean inner product. -/
abbrev E7 := EuclideanSpace ℝ (Fin 7)

/-- The standard isometric identification `Vec 7 ≃ₗᵢ E7`. -/
noncomputable def toE7 : Vec 7 ≃ₗ[ℝ] E7 :=
  (WithLp.linearEquiv 2 ℝ (Fin 7 → ℝ)).symm

lemma toE7_apply (z : Vec 7) : toE7 z = WithLp.toLp 2 z := rfl

lemma inner_toE7 (z w : Vec 7) : ⟪toE7 z, toE7 w⟫ = coeffDot z w := by
  rw [toE7]
  change ⟪WithLp.toLp 2 z, WithLp.toLp 2 w⟫ = coeffDot z w
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, coeffDot, star_trivial]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The zero-mass slice transported to `E7`. -/
def K0E (X : Points 7) : Submodule ℝ E7 :=
  (kernelZeroSum X).map toE7.toLinearMap

noncomputable def eK0 (X : Points 7) : kernelZeroSum X ≃ₗ[ℝ] K0E X :=
  toE7.submoduleMap (kernelZeroSum X)

lemma eK0_apply (X : Points 7) (z : kernelZeroSum X) :
    (eK0 X z : E7) = toE7 z.val := rfl

lemma finrank_K0E (hM855 : M855) (X : Points 7) (hsmall : smallSeven X)
    (hX : FullRank X) (hex : ∃ z : Vec 7, z ∈ kernelSpace X ∧ coeffSum z ≠ 0) :
    Module.finrank ℝ (K0E X) = 3 := by
  rw [← (eK0 X).finrank_eq]
  exact zeroSum_finrank_three X hX hex

lemma inner_K0E_coeffDot (X : Points 7) (z w : kernelZeroSum X) :
    ⟪eK0 X z, eK0 X w⟫ = coeffDot z.val w.val := by
  change ⟪toE7 z.val, toE7 w.val⟫ = _
  exact inner_toE7 z.val w.val

/-- Metric form evaluated through the standard basis equals the induced inner product. -/
lemma metricForm_eq_inner (X : Points 7) (z w : kernelZeroSum X) :
    metricForm X z w = ⟪eK0 X z, eK0 X w⟫ := by
  rw [inner_K0E_coeffDot]
  rfl


lemma edgeBilinear_add_left (a : EdgeSpace 7) (z1 z2 w : Vec 7) :
    edgeBilinear a (z1 + z2) w = edgeBilinear a z1 w + edgeBilinear a z2 w := by
  unfold edgeBilinear
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma edgeBilinear_add_right (a : EdgeSpace 7) (z w1 w2 : Vec 7) :
    edgeBilinear a z (w1 + w2) = edgeBilinear a z w1 + edgeBilinear a z w2 := by
  unfold edgeBilinear
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma edgeBilinear_smul_left (a : EdgeSpace 7) (c : ℝ) (z w : Vec 7) :
    edgeBilinear a (c • z) w = c * edgeBilinear a z w := by
  unfold edgeBilinear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma edgeBilinear_smul_right (a : EdgeSpace 7) (c : ℝ) (z w : Vec 7) :
    edgeBilinear a z (c • w) = c * edgeBilinear a z w := by
  unfold edgeBilinear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma edgeBilinear_symm (a : EdgeSpace 7) (z w : Vec 7) :
    edgeBilinear a z w = edgeBilinear a w z := by
  unfold edgeBilinear
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma sliceForms_bilinear_symm {X : Points 7}
    {b : kernelZeroSum X → kernelZeroSum X → ℝ} (hb : b ∈ sliceForms X) :
    (∀ z1 z2 w, b (z1 + z2) w = b z1 w + b z2 w) ∧
    (∀ z w1 w2, b z (w1 + w2) = b z w1 + b z w2) ∧
    (∀ c z w, b (c • z) w = c * b z w) ∧
    (∀ c z w, b z (c • w) = c * b z w) ∧
    (∀ z w, b z w = b w z) := by
  rw [mem_sliceForms_iff] at hb
  obtain ⟨a, ha, hba⟩ := hb
  have hcomp (z w : kernelZeroSum X) : b z w = edgeBilinear a z.val w.val := by
    have h := congrFun (congrFun hba z) w
    simpa [restrictK, compress] using h.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z1 z2 w
    rw [hcomp, hcomp, hcomp]
    have hz : ((z1 + z2 : kernelZeroSum X).val : Vec 7) = z1.val + z2.val := rfl
    rw [hz, edgeBilinear_add_left]
  · intro z w1 w2
    rw [hcomp, hcomp, hcomp]
    have hw : ((w1 + w2 : kernelZeroSum X).val : Vec 7) = w1.val + w2.val := rfl
    rw [hw, edgeBilinear_add_right]
  · intro c z w
    rw [hcomp, hcomp]
    have hz : ((c • z : kernelZeroSum X).val : Vec 7) = c • z.val := rfl
    rw [hz, edgeBilinear_smul_left]
  · intro c z w
    rw [hcomp, hcomp]
    have hw : ((c • w : kernelZeroSum X).val : Vec 7) = c • w.val := rfl
    rw [hw, edgeBilinear_smul_right]
  · intro z w
    rw [hcomp, hcomp, edgeBilinear_symm]

lemma mass_nonzero_exists (hM855 : M855) (X : Points 7) (hsmall : smallSeven X) :
    ∃ z : Vec 7, z ∈ kernelSpace X ∧ coeffSum z ≠ 0 := by
  have hX := fullRank_of_small hM855 X hsmall
  exact mass_nonzero_on_kernel X hsmall hX

/-- Any orthonormal basis of the three-dimensional zero-mass slice. -/
lemma exists_orthonormal_basis_K0 (hM855 : M855) (X : Points 7) (hsmall : smallSeven X) :
    ∃ e : Fin 3 → kernelZeroSum X,
      (∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0) ∧
      (∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e)) := by
  have hX := fullRank_of_small hM855 X hsmall
  obtain ⟨w0, hw0K, hw0S⟩ := mass_nonzero_exists hM855 X hsmall
  have hdim : Module.finrank ℝ (K0E X) = 3 :=
    finrank_K0E hM855 X hsmall hX ⟨w0, hw0K, hw0S⟩
  let b : OrthonormalBasis (Fin 3) ℝ (K0E X) :=
    (stdOrthonormalBasis ℝ (K0E X)).reindex (finCongr hdim)
  let e : Fin 3 → kernelZeroSum X := fun i => (eK0 X).symm (b i)
  have heK (i : Fin 3) : eK0 X (e i) = b i := (eK0 X).apply_symm_apply (b i)
  refine ⟨e, ?_, ?_⟩
  · intro i j
    rw [metricForm_eq_inner, heK, heK]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  · intro z
    have htop : Submodule.span ℝ (Set.range (fun i : Fin 3 => b i)) = ⊤ := by
      simpa [OrthonormalBasis.coe_toBasis] using b.toBasis.span_eq
    have hz : eK0 X z ∈ Submodule.span ℝ (Set.range (fun i : Fin 3 => b i)) := by
      rw [htop]; trivial
    have hmem : (eK0 X).symm (eK0 X z) ∈ Submodule.map (eK0 X).symm.toLinearMap
        (Submodule.span ℝ (Set.range (fun i : Fin 3 => b i))) :=
      ⟨eK0 X z, hz, rfl⟩
    rw [Submodule.map_span] at hmem
    have himg : ((eK0 X).symm : K0E X →ₗ[ℝ] kernelZeroSum X) ''
        Set.range (fun i : Fin 3 => b i) = Set.range e := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩
    rw [himg] at hmem
    simpa [(eK0 X).symm_apply_apply z] using hmem


lemma span_eq_top_of_orthonormal_fin3 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (w : Fin 3 → V) (hw : Orthonormal ℝ w) (hdim : Module.finrank ℝ V = 3) :
    Submodule.span ℝ (Set.range w) = ⊤ := by
  have hli := hw.linearIndependent
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact hdim.symm

/-- Diagonalize a form in `sliceForms` simultaneously with the metric form. -/
lemma exists_diag_basis_of_sliceForm (hM855 : M855) (X : Points 7) (hsmall : smallSeven X)
    {B : kernelZeroSum X → kernelZeroSum X → ℝ} (hB : B ∈ sliceForms X) :
    ∃ (e : Fin 3 → kernelZeroSum X) (δ : Fin 3 → ℝ),
      (∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0) ∧
      (∀ i j, B (e i) (e j) = if i = j then δ i else 0) ∧
      (∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e)) ∧
      Monotone δ := by
  classical
  have hX := fullRank_of_small hM855 X hsmall
  obtain ⟨w0, hw0K, hw0S⟩ := mass_nonzero_exists hM855 X hsmall
  have hdim : Module.finrank ℝ (K0E X) = 3 :=
    finrank_K0E hM855 X hsmall hX ⟨w0, hw0K, hw0S⟩
  let b : OrthonormalBasis (Fin 3) ℝ (K0E X) :=
    (stdOrthonormalBasis ℝ (K0E X)).reindex (finCongr hdim)
  have hbortho : ∀ p q : Fin 3, ⟪b p, b q⟫ = if p = q then (1:ℝ) else 0 :=
    fun p q => (orthonormal_iff_ite.mp b.orthonormal) p q
  -- bilinearity of B
  obtain ⟨haddL, haddR, hsmulL, hsmulR, hsymm⟩ := sliceForms_bilinear_symm hB
  let blin : kernelZeroSum X →ₗ[ℝ] (kernelZeroSum X →ₗ[ℝ] ℝ) :=
    { toFun := fun z =>
        { toFun := fun w => B z w
          map_add' := fun w1 w2 => haddR z w1 w2
          map_smul' := fun c w => hsmulR c z w }
      map_add' := by
        intro z1 z2
        apply LinearMap.ext; intro w
        exact haddL z1 z2 w
      map_smul' := by
        intro c z
        apply LinearMap.ext; intro w
        exact hsmulL c z w }
  -- matrix of B in b
  let M : Mat3 := fun p q => B ((eK0 X).symm (b p)) ((eK0 X).symm (b q))
  have hMsym : ∀ p q : Fin 3, M p q = M q p := by
    intro p q
    exact hsymm _ _
  have hMherm : M.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply, hMsym i j]
  let U : Mat3 := (hMherm.eigenvectorUnitary : Mat3)
  let lam : Fin 3 → ℝ := hMherm.eigenvalues
  have hU_star : star U = U.transpose := by
    ext i j; simp [Matrix.star_apply, Matrix.transpose_apply]
  have hU_mem := hMherm.eigenvectorUnitary.prop
  rw [Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hU_left : U.transpose * U = 1 := by simpa [U, hU_star] using hU_mem
  have hspec : M = U * Matrix.diagonal lam * U.transpose := by
    have h := hMherm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hmu : RCLike.ofReal ∘ lam = lam := by funext k; simp
    rw [hmu] at h
    change M = U * Matrix.diagonal lam * star U at h
    rwa [hU_star] at h
  have hU_ortho : ∀ k l : Fin 3, ∑ i : Fin 3, U i k * U i l = if k = l then (1:ℝ) else 0 := by
    intro k l
    have h := congrArg (fun Z : Mat3 => Z k l) hU_left
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  -- new orthonormal vectors
  let w : Fin 3 → K0E X := fun i => ∑ p : Fin 3, U p i • b p
  have hw_ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : ∀ p q : Fin 3, ⟪b p, b q⟫ = if p = q then (1:ℝ) else 0 := hbortho
    have hexp : ⟪w i, w j⟫ = ∑ p : Fin 3, ∑ q : Fin 3,
        (U p i * U q j) * ⟪b p, b q⟫ := by
      unfold w
      rw [Submodule.coe_inner]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [real_inner_smul_left, inner_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [real_inner_smul_right]
      simp only [Submodule.coe_inner]
      ring
    calc
      ⟪w i, w j⟫ = ∑ p : Fin 3, ∑ q : Fin 3,
          (U p i * U q j) * ⟪b p, b q⟫ := hexp
      _ = ∑ p : Fin 3, U p i * U p j := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_eq_single p]
        · simp [hinner p p]
        · intro q _ hqp
          simp [hinner p q, Ne.symm hqp]
        · simp
      _ = if i = j then (1:ℝ) else 0 := hU_ortho i j
  -- expansion of pulled-back vectors
  let z : Fin 3 → kernelZeroSum X := fun p => (eK0 X).symm (b p)
  let e : Fin 3 → kernelZeroSum X := fun i => (eK0 X).symm (w i)
  have hze (i : Fin 3) : e i = ∑ p : Fin 3, U p i • z p := by
    change (eK0 X).symm (w i) = _
    rw [show w i = ∑ p : Fin 3, U p i • b p from rfl]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [map_smul]
  have hB_e (i j : Fin 3) : B (e i) (e j) =
      ∑ p : Fin 3, ∑ q : Fin 3, U p i * U q j * M p q := by
    rw [hze i, hze j]
    have h1 : blin (∑ p : Fin 3, U p i • z p) =
        ∑ p : Fin 3, U p i • blin (z p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_smul]
    change blin (∑ p : Fin 3, U p i • z p) (∑ q : Fin 3, U q j • z q) = _
    rw [h1]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_smul]
    have hzpq : blin (z p) (z q) = M p q := rfl
    rw [hzpq]
    simp only [smul_eq_mul]
    ring
  -- matrix identity
  have hN : U.transpose * M * U = Matrix.diagonal lam := by
    calc
      U.transpose * M * U = U.transpose * (U * Matrix.diagonal lam * U.transpose) * U := by
        rw [hspec]
      _ = (U.transpose * U) * Matrix.diagonal lam * (U.transpose * U) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by
        rw [hU_left]; simp
  have hmetric_e : ∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0 := by
    intro i j
    rw [metricForm_eq_inner]
    change ⟪eK0 X (e i), eK0 X (e j)⟫ = _
    rw [show e i = (eK0 X).symm (w i) from rfl, show e j = (eK0 X).symm (w j) from rfl]
    rw [(eK0 X).apply_symm_apply, (eK0 X).apply_symm_apply]
    exact (orthonormal_iff_ite.mp hw_ortho) i j
  have hB_diag : ∀ i j, B (e i) (e j) = if i = j then lam i else 0 := by
    intro i j
    rw [hB_e i j]
    have hsum_eq : (∑ p : Fin 3, ∑ q : Fin 3, U p i * U q j * M p q) =
        (U.transpose * M * U) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_))
      ring
    rw [hsum_eq, hN, Matrix.diagonal_apply]
  let σ := Tuple.sort lam
  let e' : Fin 3 → kernelZeroSum X := fun i => e (σ i)
  let δ : Fin 3 → ℝ := fun i => lam (σ i)
  have hw'_ortho : Orthonormal ℝ (fun i => w (σ i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [(orthonormal_iff_ite.mp hw_ortho) (σ i) (σ j)]
    simp [(Equiv.injective σ).eq_iff]
  refine ⟨e', δ, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [show e' i = e (σ i) from rfl, show e' j = e (σ j) from rfl, hmetric_e]
    simp [(Equiv.injective σ).eq_iff]
  · intro i j
    rw [show e' i = e (σ i) from rfl, show e' j = e (σ j) from rfl, hB_diag]
    by_cases hij : i = j
    · subst hij; simp [δ]
    · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hσ]
  · intro z0
    have hw_span : Submodule.span ℝ (Set.range (fun i => w (σ i))) = ⊤ :=
      span_eq_top_of_orthonormal_fin3 (fun i => w (σ i)) hw'_ortho hdim
    have hz : eK0 X z0 ∈ Submodule.span ℝ (Set.range (fun i => w (σ i))) := by
      rw [hw_span]; trivial
    have hmem : (eK0 X).symm (eK0 X z0) ∈ Submodule.map (eK0 X).symm.toLinearMap
        (Submodule.span ℝ (Set.range (fun i => w (σ i)))) := ⟨eK0 X z0, hz, rfl⟩
    rw [Submodule.map_span] at hmem
    have himg : ((eK0 X).symm : K0E X →ₗ[ℝ] kernelZeroSum X) ''
        Set.range (fun i => w (σ i)) = Set.range e' := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨w (σ i), ⟨i, rfl⟩, rfl⟩
    rw [himg] at hmem
    simpa [(eK0 X).symm_apply_apply z0] using hmem
  · exact Tuple.monotone_sort lam

end Sphere.Proofs.M864Work
