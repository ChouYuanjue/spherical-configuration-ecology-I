import SphereWork.M864.KerEquality
import SphereWork.M864.ColumnRank
import SphereWork.M864.SliceRank
import SphereWork.M864.OuterRankSix
import SphereWork.M864.RankBounds
import SphereWork.M864.ConformalRank

/-! Final rank bounds for the restricted compression map `Phi`, including
the repeated/distinct eigenvalue column rank dichotomy and the assembly of
`tangentRank7 ≤ 4`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix
set_option maxHeartbeats 1600000

/-- If the column norms are affine functions of three pairwise distinct
eigenvalues, the joint column rank is at most two. -/
lemma rank_le_two_of_eigen_distinct {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (l : Fin 3 → U →ₗ[ℝ] E) (δ : Fin 3 → ℝ)
    (hδinj : Function.Injective δ)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (hnormform : ∀ u, ∃ α β : ℝ, ∀ i, ⟪l i u, l i u⟫ = α + β * δ i) :
    Module.finrank ℝ (colMap l).range ≤ 2 := by
  have h01 : δ 0 ≠ δ 1 := fun h => by
    have := hδinj h; exact absurd this (by simp)
  have h12 : δ 1 ≠ δ 2 := fun h => by
    have := hδinj h; exact absurd this (by simp)
  have h02 : δ 0 ≠ δ 2 := fun h => by
    have := hδinj h; exact absurd this (by simp)
  have hcase : ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ δ a < δ b ∧ δ b < δ c := by
    rcases lt_or_gt_of_ne h01 with h01lt | h01gt
    · rcases lt_or_gt_of_ne h12 with h12lt | h12gt
      · exact ⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), by simp, by simp, by simp, h01lt, h12lt⟩
      · rcases lt_or_gt_of_ne h02 with h02lt | h02gt
        · exact ⟨(0 : Fin 3), (2 : Fin 3), (1 : Fin 3), by simp, by simp, by simp, h02lt, h12gt⟩
        · exact ⟨(2 : Fin 3), (0 : Fin 3), (1 : Fin 3), by simp, by simp, by simp, h02gt, h01lt⟩
    · rcases lt_or_gt_of_ne h02 with h02lt | h02gt
      · rcases lt_or_gt_of_ne h12 with h12lt | h12gt
        · exact ⟨(1 : Fin 3), (0 : Fin 3), (2 : Fin 3), by simp, by simp, by simp, h01gt, h02lt⟩
        · linarith
      · rcases lt_or_gt_of_ne h12 with h12lt | h12gt
        · exact ⟨(1 : Fin 3), (2 : Fin 3), (0 : Fin 3), by simp, by simp, by simp, h12lt, h02gt⟩
        · exact ⟨(2 : Fin 3), (1 : Fin 3), (0 : Fin 3), by simp, by simp, by simp, h12gt, h01gt⟩
  obtain ⟨a, b, c, hab, hbc, hac, hltab, hltbc⟩ := hcase
  let l' : Fin 3 → U →ₗ[ℝ] E := ![l a, l b, l c]
  let η : ℝ := (δ c - δ b) / (δ c - δ a)
  have hden : 0 < δ c - δ a := by linarith
  have hη0 : 0 < η := by
    apply div_pos <;> linarith
  have hη1 : η < 1 := by
    rw [div_lt_one hden]
    linarith
  have hδb : δ b = η * δ a + (1 - η) * δ c := by
    simp only [η]
    field_simp [ne_of_gt hden]
    ring
  have horth' : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l' i u, l' j u⟫ = 0 := by
    intro i j hij u
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [l'] using horth a b hab u
    · simpa [l'] using horth a c hac u
    · simpa [l'] using (by rw [real_inner_comm (l a u) (l b u)]; exact horth a b hab u)
    · exact absurd rfl hij
    · simpa [l'] using horth b c hbc u
    · simpa [l'] using (by rw [real_inner_comm (l a u) (l c u)]; exact horth a c hac u)
    · simpa [l'] using (by rw [real_inner_comm (l b u) (l c u)]; exact horth b c hbc u)
    · exact absurd rfl hij
  have hrel : ∀ u, ⟪l' 1 u, l' 1 u⟫ =
      η * ⟪l' 0 u, l' 0 u⟫ + (1 - η) * ⟪l' 2 u, l' 2 u⟫ := by
    intro u
    obtain ⟨α, β, hαβ⟩ := hnormform u
    simp only [l', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [hαβ a, hαβ b, hαβ c, hδb]
    ring
  have hle := distinct_rank_le_two l' η hη0 hη1 horth' hrel
  rw [finrank_colMap_triple l a b c hab hbc hac] at hle
  exact hle

/-- If two of the three eigenvalues coincide, the joint column rank is at
most three. -/
lemma rank_le_three_of_eigen_repeated {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (l : Fin 3 → U →ₗ[ℝ] E) (δ : Fin 3 → ℝ)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (hnorm : ∀ (u : U) (i j : Fin 3), δ i = δ j →
      ⟪l i u, l i u⟫ = ⟪l j u, l j u⟫)
    (hex : ∃ i j : Fin 3, i ≠ j ∧ δ i = δ j) :
    Module.finrank ℝ (colMap l).range ≤ 3 := by
  obtain ⟨i, j, hij, hδij⟩ := hex
  have htriple : ∃ a : Fin 3, ∃ b : Fin 3, ∃ c : Fin 3,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ δ a = δ b := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), by simp, by simp, by simp, hδij⟩
    · exact ⟨(0 : Fin 3), (2 : Fin 3), (1 : Fin 3), by simp, by simp, by simp, hδij⟩
    · exact ⟨(1 : Fin 3), (0 : Fin 3), (2 : Fin 3), by simp, by simp, by simp, hδij⟩
    · exact absurd rfl hij
    · exact ⟨(1 : Fin 3), (2 : Fin 3), (0 : Fin 3), by simp, by simp, by simp, hδij⟩
    · exact ⟨(2 : Fin 3), (0 : Fin 3), (1 : Fin 3), by simp, by simp, by simp, hδij⟩
    · exact ⟨(2 : Fin 3), (1 : Fin 3), (0 : Fin 3), by simp, by simp, by simp, hδij⟩
    · exact absurd rfl hij
  obtain ⟨a, b, c, hab, hbc, hac, hδab⟩ := htriple
  let l' : Fin 3 → U →ₗ[ℝ] E := ![l a, l b, l c]
  have horth' : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l' i u, l' j u⟫ = 0 := by
    intro i j hij u
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [l'] using horth a b hab u
    · simpa [l'] using horth a c hac u
    · simpa [l'] using (by rw [real_inner_comm (l a u) (l b u)]; exact horth a b hab u)
    · exact absurd rfl hij
    · simpa [l'] using horth b c hbc u
    · simpa [l'] using (by rw [real_inner_comm (l a u) (l c u)]; exact horth a c hac u)
    · simpa [l'] using (by rw [real_inner_comm (l b u) (l c u)]; exact horth b c hbc u)
    · exact absurd rfl hij
  have heq' : ∀ u, ⟪l' 0 u, l' 0 u⟫ = ⟪l' 1 u, l' 1 u⟫ := by
    intro u
    simp only [l', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact hnorm u a b hδab
  have hle := repeated_rank_le_three l' horth' heq'
  rw [finrank_colMap_triple l a b c hab hbc hac] at hle
  exact hle

/-- Pointwise norm formula for the columns from a diagonalized slice form. -/
lemma phiCol_norm_form (hM862 : M862) {X : Points 7} (hsmall : smallSeven X)
    (hp : persistentAt X) (e : Fin 3 → kernelZeroSum X)
    (B : kernelZeroSum X → kernelZeroSum X → ℝ) (hBmem : B ∈ sliceForms X)
    (hBbasis : ∀ b ∈ sliceForms X, ∃ α β : ℝ, b = α • metricForm X + β • B)
    (hmetric : ∀ i j : Fin 3, metricForm X (e i) (e j) = if i = j then 1 else 0)
    (δ : Fin 3 → ℝ)
    (hdiag : ∀ i j : Fin 3, B (e i) (e j) = if i = j then δ i else 0)
    (a : blockIntersection X) :
    ∃ α β : ℝ, ∀ i : Fin 3,
      ⟪phiCol X e i a, phiCol X e i a⟫ = α + β * δ i := by
  have hmem : phiForm2 X a ∈ sliceForms X := phiForm2_mem_sliceForms hM862 hsmall hp a
  obtain ⟨α, β, hdecomp⟩ := hBbasis (phiForm2 X a) hmem
  refine ⟨α / 2, β / 2, ?_⟩
  intro i
  have h := congrFun (congrFun hdecomp (e i)) (e i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [hmetric i i, if_pos rfl, mul_one, hdiag i i, if_pos rfl] at h
  change 2 * ⟪Phi X a (e i), Phi X a (e i)⟫ = α + β * δ i at h
  have hinner : ⟪phiCol X e i a, phiCol X e i a⟫ = ⟪Phi X a (e i), Phi X a (e i)⟫ := by
    simp [phiCol_apply]
  rw [hinner]
  linarith

lemma linMat_matEnd (A : Mat3) (i j : Fin 3) : linMat (matEnd A) i j = A j i := by
  simp only [linMat, matEnd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.toLpLin_apply]
  have hb : (basis3 i).ofLp = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    fin_cases i <;> funext k <;> fin_cases k <;> simp [basis3, xyz]
  rw [hb]
  simp [Matrix.mulVec]

lemma linMat_conformal (f : E →ₗ[ℝ] E) {c : ℝ}
    (hbilin : ∀ x y : E, ⟪f x, f y⟫ = c * ⟪x, y⟫) :
    (linMat f) * (linMat f)ᵀ = c • (1 : Mat3) := by
  ext i j
  have heq := hbilin (basis3 i) (basis3 j)
  rw [inner_basis3_basis3] at heq
  have hl : ⟪f (basis3 i), f (basis3 j)⟫ = (linMat f * (linMat f)ᵀ) i j := by
    rw [innerCoordinates3]
    simp only [linMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rw [← hl, heq]
  simp [Matrix.smul_apply, Matrix.one_apply]

/-- In the one-dimensional slice case, the range of `Phi` has dimension at
most one (conformal column obstruction). -/
lemma finrank_range_Phi_le_one_of_slice_le_one (hM855 : M855) (hM862 : M862)
    (hM863 : M863) {X : Points 7} (hsmall : smallSeven X) (hp : persistentAt X)
    (hbr : blockRank7 X = 3) (hslice1 : Module.finrank ℝ (sliceForms X) ≤ 1) :
    Module.finrank ℝ (PhiLin X).range ≤ 1 := by
  classical
  haveI : FiniteDimensional ℝ (sliceForms X) := finiteDimensional_sliceForms X
  have hX : FullRank X := fullRank_of_small hM855 X hsmall
  have hmetric_mem : metricForm X ∈ sliceForms X := metricForm_mem_sliceForms X hsmall.1
  have hmetric_ne : metricForm X ≠ 0 := metricForm_ne_zero hM855 X hsmall
  let Mspan : Submodule ℝ (kernelZeroSum X → kernelZeroSum X → ℝ) :=
    Submodule.span ℝ ({metricForm X} : Set (kernelZeroSum X → kernelZeroSum X → ℝ))
  have hfrM : Module.finrank ℝ Mspan = 1 := by
    simpa [Mspan] using finrank_span_singleton (K := ℝ)
      (V := kernelZeroSum X → kernelZeroSum X → ℝ) (v := metricForm X) hmetric_ne
  have hm_le : Mspan ≤ sliceForms X := by
    rw [Submodule.span_le]
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact hmetric_mem
  have hfrS : Module.finrank ℝ (sliceForms X) = 1 := by
    have hle := Submodule.finrank_mono hm_le
    omega
  have hslice_eq : sliceForms X = Mspan :=
    (Submodule.eq_of_le_of_finrank_eq hm_le (by rw [hfrM, hfrS])).symm
  have hcoef : ∀ a : blockIntersection X, ∃ c : ℝ, phiForm2 X a = c • metricForm X := by
    intro a
    have hmem : phiForm2 X a ∈ sliceForms X := phiForm2_mem_sliceForms hM862 hsmall hp a
    rw [hslice_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨w0, hw0K, hw0S⟩ := mass_nonzero_on_kernel X hsmall hX
  have hK0E : Module.finrank ℝ (K0E X) = 3 :=
    finrank_K0E hM855 X hsmall hX ⟨w0, hw0K, hw0S⟩
  let b : OrthonormalBasis (Fin 3) ℝ (K0E X) :=
    (stdOrthonormalBasis ℝ (K0E X)).reindex (finCongr hK0E)
  let φ : kernelZeroSum X ≃ₗ[ℝ] E := (eK0 X).trans b.repr.toLinearEquiv
  have hφinner : ∀ z w : kernelZeroSum X, ⟪φ z, φ w⟫ = metricForm X z w := by
    intro z w
    change ⟪b.repr (eK0 X z), b.repr (eK0 X w)⟫ = metricForm X z w
    rw [b.repr.inner_map_map, inner_K0E_coeffDot]
    rfl
  let ψ : (kernelZeroSum X →ₗ[ℝ] E) ≃ₗ[ℝ] (E →ₗ[ℝ] E) :=
    { toFun := fun f => f.comp φ.symm.toLinearMap
      invFun := fun g => g.comp φ.toLinearMap
      map_add' := by intro f g; ext x; rfl
      map_smul' := by intro c f; ext x; rfl
      left_inv := by intro f; ext z; simp
      right_inv := by intro g; ext x; simp }
  let W : Submodule ℝ (E →ₗ[ℝ] E) :=
    Submodule.map ψ.toLinearMap (PhiLin X).range
  let Wm : Submodule ℝ Mat3 :=
    Submodule.map (matEnd.symm : (E →ₗ[ℝ] E) ≃ₗ[ℝ] Mat3).toLinearMap W
  have hconf : ∀ A ∈ Wm, ∃ c : ℝ, Aᵀ * A = c • (1 : Mat3) := by
    intro A hA
    obtain ⟨T, hTW, rfl⟩ := Submodule.mem_map.mp hA
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hTW
    rw [LinearMap.mem_range] at hf
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, hc⟩ := hcoef a
    have hbilin : ∀ x y : E,
        ⟪(ψ (PhiLin X a)) x, (ψ (PhiLin X a)) y⟫ = (c / 2) * ⟪x, y⟫ := by
      intro x y
      change ⟪Phi X a (φ.symm x), Phi X a (φ.symm y)⟫ = (c / 2) * ⟪x, y⟫
      have h := congrFun (congrFun hc (φ.symm x)) (φ.symm y)
      simp only [phiForm2, Pi.smul_apply, smul_eq_mul] at h
      have hinner := hφinner (φ.symm x) (φ.symm y)
      have hxy : metricForm X (φ.symm x) (φ.symm y) = ⟪x, y⟫ := by
        rw [← hinner, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hxy] at h
      linarith
    have hm := linMat_conformal (ψ (PhiLin X a)) hbilin
    have hTlin : linMat (ψ (PhiLin X a)) = (matEnd.symm (ψ (PhiLin X a)))ᵀ := by
      ext i j
      rw [Matrix.transpose_apply]
      have h := linMat_matEnd (matEnd.symm (ψ (PhiLin X a))) i j
      simpa using h
    rw [hTlin] at hm
    refine ⟨c / 2, ?_⟩
    simpa [Matrix.transpose_transpose] using hm
  have hle := finrank_conformal_subspace_le_one Wm hconf
  have hfr1 : Module.finrank ℝ Wm = Module.finrank ℝ W := by
    simpa [Wm] using LinearEquiv.finrank_map_eq matEnd.symm W
  have hfr2 : Module.finrank ℝ W = Module.finrank ℝ (PhiLin X).range := by
    simpa [W] using LinearEquiv.finrank_map_eq ψ (PhiLin X).range
  omega

/-- First inequality of M864: when the block rank is three, the tangent rank
is at most four. -/
theorem tangentRank7_le_four (hM855 : M855) (hM862 : M862) (hM863 : M863)
    {X : Points 7} (hsmall : smallSeven X) (hp : persistentAt X)
    (hbr : blockRank7 X = 3) :
    tangentRank7 X ≤ 4 := by
  classical
  haveI : FiniteDimensional ℝ (sliceForms X) := finiteDimensional_sliceForms X
  have hX : FullRank X := fullRank_of_small hM855 X hsmall
  have hkerPhi : Module.finrank ℝ (PhiLin X).ker ≤ 2 :=
    finrank_ker_Phi_le_two hM855 hsmall hX
  have hslice_le : Module.finrank ℝ (sliceForms X) ≤ 2 :=
    sliceForms_finrank_le_two hM855 hM863 X hsmall hp hbr
  have hdimU : Module.finrank ℝ (blockIntersection X) =
      Module.finrank ℝ (PhiLin X).range + Module.finrank ℝ (PhiLin X).ker := by
    have h := LinearMap.finrank_range_add_finrank_ker (PhiLin X)
    change Module.finrank ℝ (blockIntersection X) =
      Module.finrank ℝ (PhiLin X).range + Module.finrank ℝ (PhiLin X).ker
    rw [← h]
  change Module.finrank ℝ (blockIntersection X) ≤ 4
  by_cases hslice1 : Module.finrank ℝ (sliceForms X) ≤ 1
  · have hr := finrank_range_Phi_le_one_of_slice_le_one hM855 hM862 hM863 hsmall hp hbr hslice1
    omega
  · have hslice2 : Module.finrank ℝ (sliceForms X) = 2 := by omega
    rcases sliceForms_basis_dichotomy hM855 hM863 X hsmall hp hbr with hle1 | hdata
    · exact absurd hle1 hslice1
    obtain ⟨B1, hB1mem, hB1not, hBbasis⟩ := hdata
    obtain ⟨e, δ, hmetric, hdiag, hspan, hmono⟩ :=
      exists_diag_basis_of_sliceForm hM855 X hsmall hB1mem
    have horth : ∀ i j : Fin 3, i ≠ j → ∀ a : blockIntersection X,
        ⟪phiCol X e i a, phiCol X e j a⟫ = 0 := by
      intro i j hij a
      exact phiCol_orth hM862 hsmall hp e B1 hB1mem hBbasis hmetric δ hdiag i j hij a
    have hnorm : ∀ (u : blockIntersection X) (i j : Fin 3), δ i = δ j →
        ⟪phiCol X e i u, phiCol X e i u⟫ = ⟪phiCol X e j u, phiCol X e j u⟫ := by
      intro u i j hδ
      exact phiCol_norm_eq hM862 hsmall hp e B1 hB1mem hBbasis hmetric δ hdiag i j hδ u
    have hnormform : ∀ a : blockIntersection X, ∃ α β : ℝ, ∀ i : Fin 3,
        ⟪phiCol X e i a, phiCol X e i a⟫ = α + β * δ i := by
      intro a
      exact phiCol_norm_form hM862 hsmall hp e B1 hB1mem hBbasis hmetric δ hdiag a
    have hrank_eq : Module.finrank ℝ (PhiLin X).range =
        Module.finrank ℝ (colMap (phiCol X e)).range :=
      finrank_range_PhiLin_eq_colMap X e hspan
    by_cases hinj : Function.Injective δ
    · have hrle : Module.finrank ℝ (colMap (phiCol X e)).range ≤ 2 :=
        rank_le_two_of_eigen_distinct (phiCol X e) δ hinj horth hnormform
      omega
    · have hex : ∃ i j : Fin 3, i ≠ j ∧ δ i = δ j := by
        by_contra h
        push_neg at h
        apply hinj
        intro i j hij
        by_contra hne
        exact h i j hne hij
      have hrle3 : Module.finrank ℝ (colMap (phiCol X e)).range ≤ 3 :=
        rank_le_three_of_eigen_repeated (phiCol X e) δ horth hnorm hex
      by_cases hr2 : Module.finrank ℝ (PhiLin X).range ≤ 2
      · omega
      · have hr3 : Module.finrank ℝ (PhiLin X).range = 3 := by omega
        have hcolrank : Module.finrank ℝ (colMap (phiCol X e)).range = 3 := by
          rw [← hrank_eq]; exact hr3
        obtain ⟨i, j, hij, hδij⟩ := hex
        have hker_le : (PhiLin X).ker ≤ (BfullLin X).ker := by
          exact ker_PhiLin_le_ker_BfullLin_of_rank_three hM855 hM862 hM863 hsmall hp hbr
            hslice2 e B1 hB1mem hBbasis hmetric δ hdiag i j hij hδij hcolrank
        have hker1 : Module.finrank ℝ (PhiLin X).ker ≤ 1 := by
          have h1 := Submodule.finrank_mono hker_le
          have h2 := finrank_ker_BfullLin_le X hX
          have h3 : 5 ≤ outerRank X := (hM855 X hsmall).2.2.2
          omega
        omega

end Sphere.Proofs.M864Work

