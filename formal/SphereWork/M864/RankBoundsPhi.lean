import SphereWork.M864.ConformalRank
import SphereWork.M864.BfullKernel

/-! Rank bounds for `PhiLin : blockIntersection X → (K₀ → E)`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- Matrix of `Phi a` relative to a basis `e` of `K₀` and the standard basis of `E`. -/
def matPhi (X : Points 7) (e : Fin 3 → kernelZeroSum X) :
    blockIntersection X →ₗ[ℝ] Mat3 where
  toFun a := fun j i => (Phi X a (e i)) j
  map_add' a b := by
    ext j i
    change (Phi X (a + b) (e i)) j = (Phi X a (e i)) j + (Phi X b (e i)) j
    rw [Phi_add]
    simp [LinearMap.add_apply, PiLp.add_apply]
  map_smul' c a := by
    ext j i
    change (Phi X (c • a) (e i)) j = c * (Phi X a (e i)) j
    rw [Phi_smul]
    simp [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]

@[simp] lemma matPhi_apply (X : Points 7) (e : Fin 3 → kernelZeroSum X)
    (a : blockIntersection X) (j i : Fin 3) :
    matPhi X e a j i = (Phi X a (e i)) j := rfl

lemma matPhi_ker_eq (X : Points 7) (e : Fin 3 → kernelZeroSum X)
    (hspan : ∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e)) :
    (matPhi X e).ker = (PhiLin X).ker := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    have hz := hspan z
    have hvec (i : Fin 3) : Phi X a (e i) = 0 := by
      apply PiLp.ext
      intro j
      have := congrFun (congrFun h j) i
      simpa [matPhi_apply] using this
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro y ⟨i, rfl⟩
      exact hvec i
    · simp
    · intro y1 y2 _ _ h1 h2
      simp [map_add, h1, h2]
    · intro c y _ h1
      simp [map_smul, h1]
  · intro h
    ext j i
    have h0 := LinearMap.congr_fun h (e i)
    have hvec : Phi X a (e i) = 0 := by simpa [Phi, PhiLin] using h0
    simp [matPhi_apply, hvec]

lemma finrank_range_matPhi_eq (X : Points 7) (e : Fin 3 → kernelZeroSum X)
    (hspan : ∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e)) :
    Module.finrank ℝ (matPhi X e).range = Module.finrank ℝ (PhiLin X).range := by
  have hk := matPhi_ker_eq X e hspan
  have h1 := LinearMap.finrank_range_add_finrank_ker (matPhi X e)
  have h2 := LinearMap.finrank_range_add_finrank_ker (PhiLin X)
  rw [← hk] at h2
  omega

lemma sum_coord_mul_eq_inner (u v : E) :
    (∑ k : Fin 3, u k * v k) = ⟪u, v⟫ := by
  rw [innerCoordinates3]
  simp [Fin.sum_univ_three, mul_comm]

/-- The matrix of an element of `Phi`'s range is conformal when `sliceForms` is ≤ 1. -/
lemma matPhi_conformal_of_dim_le_one (hM855 : M855) (hM862 : M862) (hM863 : M863)
    (X : Points 7) (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3)
    (hdim1 : Module.finrank ℝ (sliceForms X) ≤ 1)
    (e : Fin 3 → kernelZeroSum X)
    (he_metric : ∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0) :
    ∀ A ∈ (matPhi X e).range, ∃ c : ℝ, Aᵀ * A = c • (1 : Mat3) := by
  classical
  intro A hA
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hA
  haveI : FiniteDimensional ℝ (sliceForms X) := finiteDimensional_sliceForms X
  have hX := fullRank_of_small hM855 X hsmall
  have hmetric_mem : metricForm X ∈ sliceForms X := metricForm_mem_sliceForms X hsmall.1
  have hmetric_ne : metricForm X ≠ 0 := metricForm_ne_zero hM855 X hsmall
  have hfrM : Module.finrank ℝ (Submodule.span ℝ ({metricForm X} : Set _)) = 1 := by
    simpa using finrank_span_singleton (K := ℝ)
      (V := kernelZeroSum X → kernelZeroSum X → ℝ) (v := metricForm X) hmetric_ne
  have hspan_metric : Submodule.span ℝ ({metricForm X} : Set _) ≤ sliceForms X :=
    Submodule.span_le.mpr (by
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst q
      exact hmetric_mem)
  have hslice_eq : sliceForms X = Submodule.span ℝ ({metricForm X} : Set _) := by
    have hfrS : Module.finrank ℝ (sliceForms X) = 1 := by
      have hleM : Module.finrank ℝ (Submodule.span ℝ ({metricForm X} : Set _)) ≤
          Module.finrank ℝ (sliceForms X) := Submodule.finrank_mono hspan_metric
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hspan_metric (by omega)).symm
  have hqmem : (fun z w : kernelZeroSum X => ⟪Phi X a z, Phi X a w⟫) ∈ sliceForms X :=
    phiForm_mem_sliceForms hM862 hsmall hp a
  rw [hslice_eq] at hqmem
  rw [Submodule.mem_span_singleton] at hqmem
  obtain ⟨c, hc⟩ := hqmem
  refine ⟨c, ?_⟩
  ext i j
  have hmat : (matPhi X e a)ᵀ * matPhi X e a = fun p q =>
      ∑ k : Fin 3, matPhi X e a k p * matPhi X e a k q := by
    ext p q
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hmat]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : (∑ k : Fin 3, matPhi X e a k i * matPhi X e a k j) =
      ⟪Phi X a (e i), Phi X a (e j)⟫ := by
    rw [innerCoordinates3]
    simp only [Fin.sum_univ_three, matPhi_apply]
  rw [h1]
  have h2 := congrFun (congrFun hc (e i)) (e j)
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2, he_metric i j]

lemma rank_Phi_le_one_of_finrank_le_one (hM855 : M855) (hM862 : M862) (hM863 : M863)
    (X : Points 7) (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3)
    (hdim1 : Module.finrank ℝ (sliceForms X) ≤ 1) :
    Module.finrank ℝ (PhiLin X).range ≤ 1 := by
  obtain ⟨e, he_metric, hspan⟩ := exists_orthonormal_basis_K0 hM855 X hsmall
  have hW := matPhi_conformal_of_dim_le_one hM855 hM862 hM863 X hsmall hp hbr hdim1 e he_metric
  have hle := finrank_conformal_subspace_le_one (matPhi X e).range hW
  rwa [finrank_range_matPhi_eq X e hspan] at hle


lemma col_coeffs_of_basis (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (e : Fin 3 → kernelZeroSum X) (δ : Fin 3 → ℝ) (B1)
    (hbasis : ∀ q ∈ sliceForms X, ∃ α β : ℝ, q = α • metricForm X + β • B1)
    (he_metric : ∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0)
    (he_B1 : ∀ i j, B1 (e i) (e j) = if i = j then δ i else 0)
    (a : blockIntersection X) :
    ∃ α β : ℝ, ∀ i j : Fin 3,
      ⟪phiCol X e i a, phiCol X e j a⟫ = if i = j then α + β * δ i else 0 := by
  classical
  have hq := phiForm_mem_sliceForms hM862 hsmall hp a
  obtain ⟨α, β, hαβ⟩ := hbasis _ hq
  refine ⟨α, β, fun i j => ?_⟩
  have h := congrFun (congrFun hαβ (e i)) (e j)
  have hR : (α • metricForm X + β • B1) (e i) (e j) =
      α * metricForm X (e i) (e j) + β * B1 (e i) (e j) := by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hR, he_metric i j, he_B1 i j] at h
  change ⟪Phi X a (e i), Phi X a (e j)⟫ = if i = j then α + β * δ i else 0
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma col_orth_of_basis (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (e : Fin 3 → kernelZeroSum X) (δ : Fin 3 → ℝ) (B1)
    (hbasis : ∀ q ∈ sliceForms X, ∃ α β : ℝ, q = α • metricForm X + β • B1)
    (he_metric : ∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0)
    (he_B1 : ∀ i j, B1 (e i) (e j) = if i = j then δ i else 0) :
    ∀ i j : Fin 3, i ≠ j → ∀ a : blockIntersection X,
      ⟪phiCol X e i a, phiCol X e j a⟫ = 0 := by
  intro i j hij a
  obtain ⟨α, β, h⟩ := col_coeffs_of_basis hM862 hsmall hp e δ B1 hbasis he_metric he_B1 a
  rw [h i j, if_neg hij]

/-- Reindexing the three column maps by a permutation preserves the rank. -/
lemma finrank_colMap_reindex_perm {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E) (σ : Equiv.Perm (Fin 3)) :
    Module.finrank ℝ (colMap (fun i => l (σ i))).range =
      Module.finrank ℝ (colMap l).range := by
  have hker : (colMap (fun i => l (σ i))).ker = (colMap l).ker := by
    ext u
    rw [colMap_ker, colMap_ker]
    constructor
    · intro h i
      obtain ⟨j, hj⟩ := σ.surjective i
      rw [← hj]
      exact h j
    · intro h i
      exact h (σ i)
  have h1 := LinearMap.finrank_range_add_finrank_ker (colMap (fun i => l (σ i)))
  have h2 := LinearMap.finrank_range_add_finrank_ker (colMap l)
  rw [hker] at h1
  omega

/-- Distinct eigenvalues bound the rank of `Phi` by two. -/
lemma rank_Phi_le_two_of_distinct (hM862 : M862) (hM855 : M855) (hM863 : M863)
    (X : Points 7) (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3)
    (e : Fin 3 → kernelZeroSum X) (δ : Fin 3 → ℝ) (B1)
    (hbasis : ∀ q ∈ sliceForms X, ∃ α β : ℝ, q = α • metricForm X + β • B1)
    (he_metric : ∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0)
    (he_B1 : ∀ i j, B1 (e i) (e j) = if i = j then δ i else 0)
    (hspan : ∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e))
    (hmono : Monotone δ) (hinj : Function.Injective δ) :
    Module.finrank ℝ (PhiLin X).range ≤ 2 := by
  classical
  let l : Fin 3 → blockIntersection X →ₗ[ℝ] E := phiCol X e
  have horth : ∀ i j : Fin 3, i ≠ j → ∀ a, ⟪l i a, l j a⟫ = 0 :=
    col_orth_of_basis hM862 hsmall hp e δ B1 hbasis he_metric he_B1
  have h01le : δ 0 ≤ δ 1 := hmono (by decide : (0 : Fin 3) ≤ 1)
  have h12le : δ 1 ≤ δ 2 := hmono (by decide : (1 : Fin 3) ≤ 2)
  have h01ne : δ 0 ≠ δ 1 := fun h => by
    have := hinj h
    norm_num at this
  have h12ne : δ 1 ≠ δ 2 := fun h => by
    have := hinj h
    norm_num at this
  have h01 : δ 0 < δ 1 := lt_of_le_of_ne h01le h01ne
  have h12 : δ 1 < δ 2 := lt_of_le_of_ne h12le h12ne
  have hden : 0 < δ 2 - δ 0 := by linarith
  let η : ℝ := (δ 2 - δ 1) / (δ 2 - δ 0)
  have hη0 : 0 < η := by
    apply div_pos <;> linarith
  have hη1 : η < 1 := by
    rw [div_lt_one hden]
    linarith
  have hηrel : δ 1 = η * δ 0 + (1 - η) * δ 2 := by
    dsimp [η]
    field_simp [hden.ne']
    ring
  have hrel : ∀ a : blockIntersection X,
      ⟪l 1 a, l 1 a⟫ = η * ⟪l 0 a, l 0 a⟫ + (1 - η) * ⟪l 2 a, l 2 a⟫ := by
    intro a
    obtain ⟨α, β, hcoef⟩ :=
      col_coeffs_of_basis hM862 hsmall hp e δ B1 hbasis he_metric he_B1 a
    have h0 := hcoef 0 0
    have h1 := hcoef 1 1
    have h2 := hcoef 2 2
    simp only [↓reduceIte] at h0 h1 h2
    change ⟪l 1 a, l 1 a⟫ = η * ⟪l 0 a, l 0 a⟫ + (1 - η) * ⟪l 2 a, l 2 a⟫
    rw [h1, h0, h2, hηrel]
    ring
  have hle := distinct_rank_le_two l η hη0 hη1 horth hrel
  rw [finrank_range_PhiLin_eq_colMap X e hspan]
  exact hle

/-- Repeated eigenvalues bound the rank of `Phi` by three. -/
lemma rank_Phi_le_three_of_not_injective (hM862 : M862) (hM855 : M855) (hM863 : M863)
    (X : Points 7) (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3)
    (e : Fin 3 → kernelZeroSum X) (δ : Fin 3 → ℝ) (B1)
    (hbasis : ∀ q ∈ sliceForms X, ∃ α β : ℝ, q = α • metricForm X + β • B1)
    (he_metric : ∀ i j, metricForm X (e i) (e j) = if i = j then (1:ℝ) else 0)
    (he_B1 : ∀ i j, B1 (e i) (e j) = if i = j then δ i else 0)
    (hspan : ∀ z : kernelZeroSum X, z ∈ Submodule.span ℝ (Set.range e))
    (hmono : Monotone δ) (hnotinj : ¬ Function.Injective δ) :
    Module.finrank ℝ (PhiLin X).range ≤ 3 := by
  classical
  let l : Fin 3 → blockIntersection X →ₗ[ℝ] E := phiCol X e
  have horth : ∀ i j : Fin 3, i ≠ j → ∀ a, ⟪l i a, l j a⟫ = 0 :=
    col_orth_of_basis hM862 hsmall hp e δ B1 hbasis he_metric he_B1
  have h01le : δ 0 ≤ δ 1 := hmono (by decide : (0 : Fin 3) ≤ 1)
  have h12le : δ 1 ≤ δ 2 := hmono (by decide : (1 : Fin 3) ≤ 2)
  have heq_or : δ 0 = δ 1 ∨ δ 1 = δ 2 := by
    by_contra h
    push_neg at h
    have h01 : δ 0 < δ 1 := lt_of_le_of_ne h01le h.1
    have h12 : δ 1 < δ 2 := lt_of_le_of_ne h12le h.2
    apply hnotinj
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  rcases heq_or with h01 | h12
  · have heq : ∀ a : blockIntersection X, ⟪l 0 a, l 0 a⟫ = ⟪l 1 a, l 1 a⟫ := by
      intro a
      obtain ⟨α, β, hcoef⟩ :=
        col_coeffs_of_basis hM862 hsmall hp e δ B1 hbasis he_metric he_B1 a
      have h0 := hcoef 0 0
      have h1 := hcoef 1 1
      simp only [↓reduceIte] at h0 h1
      change ⟪l 0 a, l 0 a⟫ = ⟪l 1 a, l 1 a⟫
      rw [h0, h1, h01]
    have hle := repeated_rank_le_three l horth heq
    rw [finrank_range_PhiLin_eq_colMap X e hspan]
    exact hle
  · -- reindex by the 3-cycle 0 ↦ 1 ↦ 2 ↦ 0
    let σfun : Fin 3 → Fin 3 := ![1, 2, 0]
    have hσbij : Function.Bijective σfun := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [σfun] at hij ⊢
      · intro i
        fin_cases i
        · exact ⟨2, by simp [σfun]⟩
        · exact ⟨0, by simp [σfun]⟩
        · exact ⟨1, by simp [σfun]⟩
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σfun hσbij
    have hσ0 : σ 0 = 1 := by simp [σ, σfun]
    have hσ1 : σ 1 = 2 := by simp [σ, σfun]
    have hσ2 : σ 2 = 0 := by simp [σ, σfun]
    let l' : Fin 3 → blockIntersection X →ₗ[ℝ] E := fun i => l (σ i)
    have horth' : ∀ i j : Fin 3, i ≠ j → ∀ a, ⟪l' i a, l' j a⟫ = 0 := by
      intro i j hij a
      exact horth (σ i) (σ j) (fun h => hij (σ.injective h)) a
    have heq' : ∀ a : blockIntersection X, ⟪l' 0 a, l' 0 a⟫ = ⟪l' 1 a, l' 1 a⟫ := by
      intro a
      have h0 := hσ0
      have h1 := hσ1
      change ⟪l (σ 0) a, l (σ 0) a⟫ = ⟪l (σ 1) a, l (σ 1) a⟫
      rw [h0, h1]
      obtain ⟨α, β, hcoef⟩ :=
        col_coeffs_of_basis hM862 hsmall hp e δ B1 hbasis he_metric he_B1 a
      have h1' := hcoef 1 1
      have h2' := hcoef 2 2
      simp only [↓reduceIte] at h1' h2'
      rw [h1', h2', h12]
    have hle := repeated_rank_le_three l' horth' heq'
    have heqrange := finrank_colMap_reindex_perm l σ
    rw [finrank_range_PhiLin_eq_colMap X e hspan]
    rw [← heqrange]
    exact hle

end Sphere.Proofs.M864Work
