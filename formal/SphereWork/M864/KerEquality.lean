import SphereWork.M864.ColumnPlane
import SphereWork.M864.ColumnRank
import SphereWork.M864.SliceRank
import SphereWork.M864.OuterRankSix

/-! Equality case of the repeated-eigenvalue branch: when the slice space is
two-dimensional and the column rank equals three, the kernel of `Phi` is
contained in the kernel of `Bfull`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- Cast a vector of `kernelSet7 X` to `kernelSpace X`. -/
def ksToK (X : Points 7) (z : kernelSet7 X) : kernelSpace X :=
  ⟨z.val, by
    change z.val ∈ (kernelSpace X : Set (Vec 7))
    rw [kernelSpace_set]
    exact z.property⟩

@[simp] lemma ksToK_val (X : Points 7) (z : kernelSet7 X) : (ksToK X z).val = z.val := rfl

/-- Twice the inner-product form of `Phi a` on the zero-mass slice. -/
def phiForm2 (X : Points 7) (a : blockIntersection X) :
    kernelZeroSum X → kernelZeroSum X → ℝ :=
  fun z w => 2 * ⟪Phi X a z, Phi X a w⟫

lemma phiForm2_mem_sliceForms (hM862 : M862) {X : Points 7}
    (hsmall : smallSeven X) (hp : persistentAt X) (a : blockIntersection X) :
    phiForm2 X a ∈ sliceForms X := by
  have h := (sliceForms X).smul_mem (2 : ℝ) (phiForm_mem_sliceForms hM862 hsmall hp a)
  convert h using 1
  funext z w
  simp [phiForm2]

/-- The kernel of `restrictK` on the compression range is the mass line when
the slice image is two-dimensional and the block rank is three. -/
lemma ker_restrictK_on_range_eq_span_mass (hM855 : M855)
    {X : Points 7} (hsmall : smallSeven X) (hX : FullRank X) (hbr : blockRank7 X = 3)
    (hslice2 : Module.finrank ℝ (sliceForms X) = 2) :
    ((groupedCompression X).range ⊓ LinearMap.ker (restrictK X)) =
      Submodule.span ℝ {massRestriction X} := by
  classical
  let H := (groupedCompression X).range
  let R : H →ₗ[ℝ] (kernelZeroSum X → kernelZeroSum X → ℝ) :=
    (restrictK X).domRestrict H
  have hrange : R.range = sliceForms X := by
    ext b
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, c.property, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  have hHdim : Module.finrank ℝ H = 3 := by
    have h1 := compression_dimension_formula X hX
    have h2 := groupedCompression_range X
    rw [← h2] at h1
    rw [h1, hbr]
  have hmassH : massRestriction X ∈ H := mass_mem_groupedRange X hsmall.1
  have hmassker : massRestriction X ∈ LinearMap.ker (restrictK X) :=
    massRestriction_mem_kernel_restrictK X
  have hmassne : massRestriction X ≠ 0 := massRestriction_ne_zero hM855 X hsmall
  let x0 : H := ⟨massRestriction X, hmassH⟩
  have hx0ne : x0 ≠ 0 := by
    intro h
    apply hmassne
    exact congrArg Subtype.val h
  have hx0ker : x0 ∈ R.ker := by
    rw [LinearMap.mem_ker]
    change restrictK X (massRestriction X) = 0
    exact LinearMap.mem_ker.mp hmassker
  have hkerdim : Module.finrank ℝ R.ker = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker R
    rw [hrange, hslice2, hHdim] at h
    omega
  have hspan_le : Submodule.span ℝ ({x0} : Set H) ≤ R.ker := by
    rw [Submodule.span_le]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hx0ker
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({x0} : Set H)) = 1 := by
    have := finrank_span_singleton (K := ℝ) (V := H) (v := x0) hx0ne
    simpa using this
  have hker_eq : R.ker = Submodule.span ℝ ({x0} : Set H) :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)).symm
  ext Q
  constructor
  · rintro ⟨hQH, hQker⟩
    let QH : H := ⟨Q, hQH⟩
    have hQHker : QH ∈ R.ker := by
      rw [LinearMap.mem_ker]
      change restrictK X Q = 0
      exact LinearMap.mem_ker.mp hQker
    rw [hker_eq] at hQHker
    rw [Submodule.mem_span_singleton] at hQHker
    obtain ⟨c, hc⟩ := hQHker
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    have := congrArg (fun z : H => (z : kernelSet7 X → kernelSet7 X → ℝ)) hc
    simpa [QH, x0] using this
  · intro hQ
    rw [Submodule.mem_span_singleton] at hQ
    obtain ⟨c, rfl⟩ := hQ
    constructor
    · exact H.smul_mem c hmassH
    · exact LinearMap.mem_ker.mpr (by
        rw [map_smul, LinearMap.mem_ker.mp hmassker, smul_zero])

/-- The `M862` quadratic form on the full kernel attached to `a`. -/
def qForm (X : Points 7) (a : blockIntersection X) :
    kernelSet7 X → kernelSet7 X → ℝ :=
  fun z w => 2 * ⟪Bfull X a (ksToK X z), Bfull X a (ksToK X w)⟫

lemma qForm_mem_range (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (a : blockIntersection X) :
    qForm X a ∈ (groupedCompression X).range := by
  obtain ⟨a', ha', hform⟩ :=
    hM862 X hsmall hp (velJ X a) (velJ_allowed X a).1 (velJ_allowed X a).2
  refine ⟨⟨a', ha'⟩, ?_⟩
  funext z w
  change edgeBilinear a' z.val w.val = qForm X a z w
  have hz : z.val ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace z.property
  have hw : w.val ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace w.property
  rw [hform z.val hz w.val hw]
  simp [qForm, Bfull_apply, vertexMap_apply]

lemma restrictK_qForm (X : Points 7) (a : blockIntersection X)
    (z w : kernelZeroSum X) :
    restrictK X (qForm X a) z w = phiForm2 X a z w := by
  simp only [restrictK, LinearMap.coe_mk, AddHom.coe_mk, qForm, phiForm2,
    Bfull_apply, Phi_apply]
  rfl

/-- The columns of `Phi` in a diagonalizing basis are pointwise orthogonal. -/
lemma phiCol_orth (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (e : Fin 3 → kernelZeroSum X)
    (B : kernelZeroSum X → kernelZeroSum X → ℝ) (hBmem : B ∈ sliceForms X)
    (hBbasis : ∀ b ∈ sliceForms X, ∃ α β : ℝ, b = α • metricForm X + β • B)
    (hmetric : ∀ i j : Fin 3, metricForm X (e i) (e j) = if i = j then 1 else 0)
    (δ : Fin 3 → ℝ)
    (hdiag : ∀ i j : Fin 3, B (e i) (e j) = if i = j then δ i else 0)
    (i j : Fin 3) (hij : i ≠ j) (a : blockIntersection X) :
    ⟪phiCol X e i a, phiCol X e j a⟫ = 0 := by
  have hmem : phiForm2 X a ∈ sliceForms X := phiForm2_mem_sliceForms hM862 hsmall hp a
  obtain ⟨α, β, hdecomp⟩ := hBbasis (phiForm2 X a) hmem
  have h := congrFun (congrFun hdecomp (e i)) (e j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [hmetric, if_neg hij, mul_zero, hdiag i j, if_neg hij, mul_zero, add_zero] at h
  change 2 * ⟪Phi X a (e i), Phi X a (e j)⟫ = 0 at h
  have hinner : ⟪Phi X a (e i), Phi X a (e j)⟫ = 0 := by linarith
  simpa [phiCol_apply] using hinner

/-- Equal eigenvalues of the first two diagonal entries give equal column norms. -/
lemma phiCol_norm_eq (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (e : Fin 3 → kernelZeroSum X)
    (B : kernelZeroSum X → kernelZeroSum X → ℝ) (hBmem : B ∈ sliceForms X)
    (hBbasis : ∀ b ∈ sliceForms X, ∃ α β : ℝ, b = α • metricForm X + β • B)
    (hmetric : ∀ i j : Fin 3, metricForm X (e i) (e j) = if i = j then 1 else 0)
    (δ : Fin 3 → ℝ)
    (hdiag : ∀ i j : Fin 3, B (e i) (e j) = if i = j then δ i else 0)
    (i j : Fin 3) (hδ : δ i = δ j) (a : blockIntersection X) :
    ⟪phiCol X e i a, phiCol X e i a⟫ = ⟪phiCol X e j a, phiCol X e j a⟫ := by
  have hmem : phiForm2 X a ∈ sliceForms X := phiForm2_mem_sliceForms hM862 hsmall hp a
  obtain ⟨α, β, hdecomp⟩ := hBbasis (phiForm2 X a) hmem
  have ei := congrFun (congrFun hdecomp (e i)) (e i)
  have ej := congrFun (congrFun hdecomp (e j)) (e j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ei ej
  rw [hmetric i i, if_pos rfl, mul_one, hdiag i i, if_pos rfl] at ei
  rw [hmetric j j, if_pos rfl, mul_one, hdiag j j, if_pos rfl, ← hδ] at ej
  change 2 * ⟪Phi X a (e i), Phi X a (e i)⟫ = α + β * δ i at ei
  change 2 * ⟪Phi X a (e j), Phi X a (e j)⟫ = α + β * δ i at ej
  have h2 : 2 * ⟪Phi X a (e i), Phi X a (e i)⟫ =
      2 * ⟪Phi X a (e j), Phi X a (e j)⟫ := by rw [ei, ej]
  have hinner : ⟪Phi X a (e i), Phi X a (e i)⟫ =
      ⟪Phi X a (e j), Phi X a (e j)⟫ := by linarith
  simpa [phiCol_apply] using hinner

/-- Equality case: if the slice space is two-dimensional, the repeated
eigenvalue diagonalization has column rank three, then `ker Phi ⊆ ker Bfull`. -/
theorem ker_PhiLin_le_ker_BfullLin_of_rank_three
    (hM855 : M855) (hM862 : M862) (hM863 : M863)
    {X : Points 7} (hsmall : smallSeven X) (hp : persistentAt X)
    (hbr : blockRank7 X = 3)
    (hslice2 : Module.finrank ℝ (sliceForms X) = 2)
    (e : Fin 3 → kernelZeroSum X)
    (B : kernelZeroSum X → kernelZeroSum X → ℝ) (hBmem : B ∈ sliceForms X)
    (hBbasis : ∀ b ∈ sliceForms X, ∃ α β : ℝ, b = α • metricForm X + β • B)
    (hmetric : ∀ i j : Fin 3, metricForm X (e i) (e j) = if i = j then 1 else 0)
    (δ : Fin 3 → ℝ)
    (hdiag : ∀ i j : Fin 3, B (e i) (e j) = if i = j then δ i else 0)
    (i j : Fin 3) (hij : i ≠ j) (hδ : δ i = δ j)
    (hrank : Module.finrank ℝ (colMap (phiCol X e)).range = 3) :
    (PhiLin X).ker ≤ (BfullLin X).ker := by
  classical
  intro a0 ha0
  rw [LinearMap.mem_ker] at ha0 ⊢
  have hX : FullRank X := fullRank_of_small hM855 X hsmall
  obtain ⟨w0, hw0K, hw0S⟩ := mass_nonzero_on_kernel X hsmall hX
  let wK : kernelSpace X := ⟨w0, hw0K⟩
  let u0 : E := Bfull X a0 wK
  -- the key orthogonality of `u0` with all values of `Phi`
  have horth_u0 : ∀ (a : blockIntersection X) (z : kernelZeroSum X),
      ⟪Phi X a z, u0⟫ = 0 := by
    intro a z
    have hQmem : qForm X (a + a0) ∈ (groupedCompression X).range :=
      qForm_mem_range hM862 hsmall hp (a + a0)
    have hQamem : qForm X a ∈ (groupedCompression X).range :=
      qForm_mem_range hM862 hsmall hp a
    have hzero : ∀ z' : kernelZeroSum X, Phi X a0 z' = 0 := by
      intro z'
      change PhiLin X a0 z' = 0
      rw [ha0]; rfl
    have hQker : qForm X (a + a0) - qForm X a ∈
        ((groupedCompression X).range ⊓ LinearMap.ker (restrictK X)) := by
      refine ⟨(groupedCompression X).range.sub_mem hQmem hQamem, ?_⟩
      refine LinearMap.mem_ker.mpr ?_
      rw [LinearMap.map_sub]
      apply sub_eq_zero.mpr
      funext z' w'
      rw [restrictK_qForm, restrictK_qForm]
      simp [phiForm2, Phi_add, hzero]
    rw [ker_restrictK_on_range_eq_span_mass hM855 hsmall hX hbr hslice2] at hQker
    rw [Submodule.mem_span_singleton] at hQker
    obtain ⟨c, hc⟩ := hQker
    let z7 : kernelSet7 X := ⟨z.val, mem_kernelSet_of_mem_kernelSpace z.property.1⟩
    let w7 : kernelSet7 X := ⟨w0, mem_kernelSet_of_mem_kernelSpace hw0K⟩
    have heval := congrFun (congrFun hc z7) w7
    simp only [Pi.sub_apply, Pi.smul_apply, qForm, massRestriction, smul_eq_mul] at heval
    have hzsum : coeffSum z.val = 0 := coeffSum_eq_zero_of_mem_kernelZeroSum (X := X) (z := z)
    rw [hzsum, zero_mul, mul_zero] at heval
    -- simplify the left side
    have hzK : ksToK X z7 = ⟨z.val, z.property.1⟩ := rfl
    have hwK' : ksToK X w7 = wK := by
      apply Subtype.ext
      rfl
    rw [hzK, hwK'] at heval
    have hz0 : Bfull X a0 ⟨z.val, z.property.1⟩ = 0 := by
      change Phi X a0 z = 0
      exact hzero z
    have hBaddz : Bfull X (a + a0) ⟨z.val, z.property.1⟩ = Bfull X a ⟨z.val, z.property.1⟩ := by
      rw [Bfull_add]
      simp [hz0]
    rw [hBaddz, Bfull_add] at heval
    simp only [LinearMap.add_apply] at heval
    have hinner_eq : 2 * ⟪Bfull X a ⟨z.val, z.property.1⟩, Bfull X a0 wK⟫ = 0 := by
      rw [inner_add_right] at heval
      linarith
    have hPhi : Bfull X a ⟨z.val, z.property.1⟩ = Phi X a z := rfl
    rw [hPhi] at hinner_eq
    linarith
  -- columns are orthogonal and the first two have equal norms
  have horth : ∀ i j : Fin 3, i ≠ j → ∀ a : blockIntersection X,
      ⟪phiCol X e i a, phiCol X e j a⟫ = 0 := by
    intro i j hij a
    exact phiCol_orth hM862 hsmall hp e B hBmem hBbasis hmetric δ hdiag i j hij a
  have heq : ∀ a : blockIntersection X,
      ⟪phiCol X e i a, phiCol X e i a⟫ = ⟪phiCol X e j a, phiCol X e j a⟫ := by
    intro a
    exact phiCol_norm_eq hM862 hsmall hp e B hBmem hBbasis hmetric δ hdiag i j hδ a
  have hperp : ∀ i (a : blockIntersection X), ⟪phiCol X e i a, u0⟫ = 0 := by
    intro i a
    have h := horth_u0 a (e i)
    simpa [phiCol_apply] using h
  have hu0 : u0 = 0 := by
    by_contra hu0ne
    obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j <;> simp_all
      · exact ⟨(2 : Fin 3), by simp, by simp⟩
      · exact ⟨(1 : Fin 3), by simp, by simp⟩
      · exact ⟨(2 : Fin 3), by simp, by simp⟩
      · exact ⟨(0 : Fin 3), by simp, by simp⟩
      · exact ⟨(1 : Fin 3), by simp, by simp⟩
      · exact ⟨(0 : Fin 3), by simp, by simp⟩
    have hle := plane_rank_le_two_indices (phiCol X e) i j k hij hjk hik horth heq hu0ne hperp
    omega
  -- conclude `Bfull a0 = 0`
  apply LinearMap.ext
  intro z
  change Bfull X a0 z = 0
  have hfac := Bfull_factor_of_Phi_zero X hw0K hw0S a0 (by
    change PhiLin X a0 = 0
    exact ha0) z
  rw [hfac]
  have hu0' : Bfull X a0 ⟨w0, hw0K⟩ = 0 := by
    simpa [u0, wK] using hu0
  rw [hu0', smul_zero, smul_zero]

end Sphere.Proofs.M864Work
