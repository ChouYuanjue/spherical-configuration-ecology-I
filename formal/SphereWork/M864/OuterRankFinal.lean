import SphereWork.M864.RankFinal
import SphereWork.M864.KernelSlice
import SphereWork.M864.OuterRankSix
import SphereWork.M864.CommonLine

/-! The second M864 rank bound: if the outer-product rank is maximal (`6`),
the tangent rank is at most three. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- If `outerRank X = 6`, then `tangentRank7 X ≤ 3`. -/
theorem tangentRank7_le_three_of_outerRank_six (hM855 : M855) (hM862 : M862)
    (hM863 : M863) {X : Points 7} (hsmall : smallSeven X) (hp : persistentAt X)
    (hbr : blockRank7 X = 3) (hout : outerRank X = 6) :
    tangentRank7 X ≤ 3 := by
  classical
  haveI : FiniteDimensional ℝ (sliceForms X) := finiteDimensional_sliceForms X
  have hX : FullRank X := fullRank_of_small hM855 X hsmall
  have hle4 : tangentRank7 X ≤ 4 :=
    tangentRank7_le_four hM855 hM862 hM863 hsmall hp hbr
  by_contra hgt
  dsimp [tangentRank7] at hgt
  have hle4' : Module.finrank ℝ (blockIntersection X) ≤ 4 := hle4
  have hd4 : Module.finrank ℝ (blockIntersection X) = 4 := by omega
  have hker_le : Module.finrank ℝ (PhiLin X).ker ≤ 2 :=
    finrank_ker_Phi_le_two hM855 hsmall hX
  have hrn := LinearMap.finrank_range_add_finrank_ker (PhiLin X)
  by_cases hslice1 : Module.finrank ℝ (sliceForms X) ≤ 1
  · have hr := rank_Phi_le_one_of_finrank_le_one hM855 hM862 hM863 X hsmall hp hbr hslice1
    omega
  · have hslice2 : Module.finrank ℝ (sliceForms X) = 2 := by
      have hle := sliceForms_finrank_le_two hM855 hM863 X hsmall hp hbr
      omega
    obtain ⟨B1, hB1mem, hB1not, hBbasis⟩ :=
      (sliceForms_basis_dichotomy hM855 hM863 X hsmall hp hbr).resolve_left hslice1
    obtain ⟨e, δ, hmetric, hdiag, hspan, hmono⟩ :=
      exists_diag_basis_of_sliceForm hM855 X hsmall hB1mem
    have horth : ∀ i j : Fin 3, i ≠ j → ∀ a : blockIntersection X,
        ⟪phiCol X e i a, phiCol X e j a⟫ = 0 := by
      intro i j hij a
      exact phiCol_orth hM862 hsmall hp e B1 hB1mem hBbasis hmetric δ hdiag i j hij a
    have hnormform : ∀ a : blockIntersection X, ∃ α β : ℝ, ∀ i : Fin 3,
        ⟪phiCol X e i a, phiCol X e i a⟫ = α + β * δ i := by
      intro a
      exact phiCol_norm_form hM862 hsmall hp e B1 hB1mem hBbasis hmetric δ hdiag a
    have hrank_eq : Module.finrank ℝ (PhiLin X).range =
        Module.finrank ℝ (colMap (phiCol X e)).range :=
      finrank_range_PhiLin_eq_colMap X e hspan
    -- Bound the rank of `Phi` by two (or contradict `d = 4` in the rank-3 repeated case).
    have hrankPhi_le2 : Module.finrank ℝ (PhiLin X).range ≤ 2 := by
      by_cases hinj : Function.Injective δ
      · have hrle : Module.finrank ℝ (colMap (phiCol X e)).range ≤ 2 :=
          rank_le_two_of_eigen_distinct (phiCol X e) δ hinj horth hnormform
        omega
      · by_contra hnot
        push_neg at hnot
        have hrle3 : Module.finrank ℝ (colMap (phiCol X e)).range ≤ 3 :=
          rank_le_three_of_eigen_repeated (phiCol X e) δ horth
            (by
              intro u i j hδ
              exact phiCol_norm_eq hM862 hsmall hp e B1 hB1mem hBbasis hmetric δ hdiag i j hδ u)
            (by
              by_contra h
              push_neg at h
              apply hinj
              intro i j hij
              by_contra hne
              exact h i j hne hij)
        have hr3 : Module.finrank ℝ (PhiLin X).range = 3 := by omega
        have hcolrank : Module.finrank ℝ (colMap (phiCol X e)).range = 3 := by
          rw [← hrank_eq]; exact hr3
        have hex : ∃ i j : Fin 3, i ≠ j ∧ δ i = δ j := by
          by_contra h
          push_neg at h
          apply hinj
          intro i j hij
          by_contra hne
          exact h i j hne hij
        obtain ⟨i, j, hij, hδij⟩ := hex
        have hsub := ker_PhiLin_le_ker_BfullLin_of_rank_three hM855 hM862 hM863
          hsmall hp hbr hslice2 e B1 hB1mem hBbasis hmetric δ hdiag i j hij hδij hcolrank
        have hker0 : Module.finrank ℝ (PhiLin X).ker = 0 := by
          have h1 := Submodule.finrank_mono hsub
          have h2 := finrank_ker_BfullLin_le X hX
          have h3 : 5 ≤ outerRank X := (hM855 X hsmall).2.2.2
          omega
        omega
    have hrankPhi : Module.finrank ℝ (PhiLin X).range = 2 := by omega
    have hkerPhi : Module.finrank ℝ (PhiLin X).ker = 2 := by omega
    -- Orthogonality of the kernel image in `E` with all values of `Phi`.
    obtain ⟨w0, hw0K, hw0S⟩ := mass_nonzero_on_kernel X hsmall hX
    let wK : kernelSpace X := ⟨w0, hw0K⟩
    let uLin : (PhiLin X).ker →ₗ[ℝ] E :=
      { toFun := fun a => (coeffSum w0)⁻¹ • Bfull X a.val wK
        map_add' := by
          intro a b
          change (coeffSum w0)⁻¹ • Bfull X (a.val + b.val) wK =
            (coeffSum w0)⁻¹ • Bfull X a.val wK + (coeffSum w0)⁻¹ • Bfull X b.val wK
          rw [Bfull_add, LinearMap.add_apply, smul_add]
        map_smul' := by
          intro c a
          change (coeffSum w0)⁻¹ • Bfull X (c • a.val) wK =
            c • ((coeffSum w0)⁻¹ • Bfull X a.val wK)
          rw [Bfull_smul, LinearMap.smul_apply, smul_smul, smul_smul]
          rw [mul_comm (coeffSum w0)⁻¹ c] }
    have huLin_inj : Function.Injective uLin := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hBw0 : Bfull X a.val wK = 0 := by
        have h := congrArg (fun v : E => coeffSum w0 • v) ha
        simpa [uLin, smul_smul, hw0S] using h
      have hPhi0 : Phi X a.val = 0 := by
        have h := LinearMap.mem_ker.mp a.property
        simpa [Phi, PhiLin] using h
      have hK0zero : ∀ z : kernelZeroSum X,
          Bfull X a.val ⟨z.val, z.property.1⟩ = 0 := by
        intro z
        have h := congrArg (fun f : kernelZeroSum X →ₗ[ℝ] E => f z) hPhi0
        simpa [Phi, PhiLin, precompSubtype, pointMapLinear, vertexMap_apply] using h
      have hlin0 : BfullLin X a.val = 0 := by
        apply LinearMap.ext
        intro z
        change Bfull X a.val z = 0
        let c : ℝ := coeffSum z.val / coeffSum w0
        let z0v : Vec 7 := z.val - c • w0
        have hz0K : z0v ∈ kernelSpace X := by
          apply LinearMap.mem_ker.mpr
          rw [map_sub, map_smul]
          have hz : vertexMap X z.val = 0 := LinearMap.mem_ker.mp z.property
          have hw : vertexMap X w0 = 0 := LinearMap.mem_ker.mp hw0K
          rw [hz, hw, smul_zero, sub_zero]
        have hz0S : coeffSum z0v = 0 := by
          simp only [z0v, map_sub, map_smul]
          change coeffSum z.val - c * coeffSum w0 = 0
          simp only [c]
          rw [div_mul_cancel₀ _ hw0S, sub_self]
        let z0 : kernelZeroSum X := ⟨z0v, hz0K, hz0S⟩
        have hdecomp : z = (⟨z0v, hz0K⟩ : kernelSpace X) + c • wK := by
          apply Subtype.ext
          simp only [Submodule.coe_add, Submodule.coe_smul, z0v, c, wK]
          abel
        rw [hdecomp, map_add, map_smul]
        have hz0val : Bfull X a.val (⟨z0v, hz0K⟩ : kernelSpace X) = 0 := by
          have := hK0zero z0
          simpa [z0] using this
        rw [hz0val, hBw0, zero_add, smul_zero]
      have hmem : a.val ∈ (BfullLin X).ker := LinearMap.mem_ker.mpr hlin0
      rw [ker_BfullLin_eq_bot_of_outerRank_six X hX hout] at hmem
      exact Subtype.ext (by simpa using hmem)
    have hu_range_dim : Module.finrank ℝ uLin.range = 2 := by
      rw [LinearMap.finrank_range_of_inj huLin_inj]
      exact hkerPhi
    let L : Submodule ℝ E := uLin.rangeᗮ
    have hLdim : Module.finrank ℝ L = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal uLin.range (𝕜 := ℝ)
      rw [hu_range_dim, finrank_euclideanSpace_fin] at hsum
      dsimp [L]
      omega
    have hPhi_mem_L : ∀ (b : blockIntersection X) (z : kernelZeroSum X),
        Phi X b z ∈ L := by
      intro b z
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨a, rfl⟩ := hu
      have hcs := kernel_Phi_orth_values hM862 hM855 hM863 X hsmall hp hbr hslice2
        hw0K hw0S a.property b z
      have hBset : BfullSet X b ⟨z.val, mem_kernelSet_of_mem_kernelSpace z.property.1⟩ =
          Phi X b z := by
        simp [BfullSet, Phi_apply]
      rw [hBset] at hcs
      simpa [uLin, wK] using hcs
    have hLne : L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hLdim
      norm_num at hLdim
    obtain ⟨v0, hv0L, hv0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    have hLspan : L = Submodule.span ℝ ({v0} : Set E) := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact hv0L
      · rw [finrank_span_singleton hv0ne, hLdim]
    have hline : ∃ v0 : E, ∀ i a, ∃ c : ℝ, phiCol X e i a = c • v0 := by
      refine ⟨v0, fun i a => ?_⟩
      have hmem : phiCol X e i a ∈ L := by
        rw [phiCol_apply]
        exact hPhi_mem_L a (e i)
      rw [hLspan, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    have hle1 := finrank_colMap_le_one_of_common_line (phiCol X e) horth hline
    have hle1' : Module.finrank ℝ (PhiLin X).range ≤ 1 := by
      rw [hrank_eq]
      exact hle1
    omega

end Sphere.Proofs.M864Work
