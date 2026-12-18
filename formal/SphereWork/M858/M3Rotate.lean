import SphereWork.M858.M3Block

/-! Gram-matrix invariance, orthogonal transfer of `gramTangent` and `preservesClasses`,
    and rotation curves for M858. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-! ### Gram equality and orthogonal transfer -/

lemma inner_eq_of_gramEdges_eq {X Z : Points 7} (hX : Configuration X) (hZ : Configuration Z)
    (hgr : ∀ e : ChordIndex 7, gramEdges X e = gramEdges Z e) (i j : Fin 7) :
    ⟪X i, X j⟫ = ⟪Z i, Z j⟫ := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact hgr ⟨(i, j), h⟩
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX.2 i, hZ.2 i]
  · simpa [gramEdges, real_inner_comm] using hgr ⟨(j, i), h⟩

lemma vertexMap_inner (A : Points 7) (c d : Vec 7) :
    ⟪vertexMap A c, vertexMap A d⟫ = ∑ i, ∑ j, c i * d j * ⟪A i, A j⟫ := by
  have h := matrixForm_of_dot A A c d
  simpa [vertexMap_apply] using h.symm

lemma gramTangent_eq_of_gramEdges_eq {X Z : Points 7}
    (hfullX : FullRank X) (hfullZ : FullRank Z)
    (hXc : Configuration X) (hZc : Configuration Z)
    (hgr : ∀ e : ChordIndex 7, gramEdges X e = gramEdges Z e) :
    gramTangent X = gramTangent Z := by
  have hinnerAll (i j : Fin 7) : ⟪X i, X j⟫ = ⟪Z i, Z j⟫ :=
    inner_eq_of_gramEdges_eq hXc hZc hgr i j
  obtain ⟨G, hG⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hfullX))
  have hGX (x : E) : vertexMap X (G x) = x := LinearMap.congr_fun hG x
  let T : E →ₗ[ℝ] E := (vertexMap Z).comp G
  have hcZ : ∀ c : Vec 7, vertexMap X c = 0 → vertexMap Z c = 0 := by
    intro c hc
    have horth (k : Fin 7) : ⟪vertexMap Z c, Z k⟫ = 0 := by
      have h1 : ⟪vertexMap Z c, Z k⟫ = ∑ i, c i * ⟪Z i, Z k⟫ := by
        rw [show vertexMap Z c = ∑ i, c i • Z i from vertexMap_apply Z c, sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left]
      have h2 : ⟪vertexMap X c, X k⟫ = ∑ i, c i * ⟪X i, X k⟫ := by
        rw [show vertexMap X c = ∑ i, c i • X i from vertexMap_apply X c, sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left]
      rw [h1]
      have hsum_eq : ∑ i, c i * ⟪Z i, Z k⟫ = ∑ i, c i * ⟪X i, X k⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hinnerAll i k]
      rw [hsum_eq, ← h2, hc, inner_zero_left]
    have hmem : vertexMap Z c ∈ Submodule.span ℝ (Set.range Z) := by
      rw [hfullZ]; exact Submodule.mem_top
    have hzz : ⟪vertexMap Z c, vertexMap Z c⟫ = 0 := by
      refine Submodule.span_induction (p := fun x _ => ⟪vertexMap Z c, x⟫ = 0) ?_ ?_ ?_ ?_ hmem
      · rintro x ⟨k, rfl⟩; exact horth k
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hnorm : ‖vertexMap Z c‖ ^ 2 = 0 := by rwa [real_inner_self_eq_norm_sq] at hzz
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (vertexMap Z c)])
  have hTX (i : Fin 7) : T (X i) = Z i := by
    have hdiff : vertexMap X (G (X i) - coeffBasis i) = 0 := by
      rw [map_sub, hGX, vertexMap_basis, sub_self]
    have hdiffZ : vertexMap Z (G (X i) - coeffBasis i) = 0 := hcZ _ hdiff
    have hadd : vertexMap Z (G (X i)) = vertexMap Z (coeffBasis i) := by
      have := hdiffZ
      rw [map_sub, sub_eq_zero] at this
      exact this
    change vertexMap Z (G (X i)) = Z i
    rw [hadd, vertexMap_basis]
  have hTv (c : Vec 7) : T (vertexMap X c) = vertexMap Z c := by
    rw [show vertexMap X c = ∑ i, c i • X i from vertexMap_apply X c,
      show vertexMap Z c = ∑ i, c i • Z i from vertexMap_apply Z c, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hTX i]
  have hTinner : ∀ x y : E, ⟪T x, T y⟫ = ⟪x, y⟫ := by
    intro x y
    have hx : x = vertexMap X (G x) := (hGX x).symm
    have hy : y = vertexMap X (G y) := (hGX y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    rw [hTv, hTv, vertexMap_inner Z, vertexMap_inner X]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hinnerAll i j]
  have hTinj : Function.Injective T := by
    intro x y hxy
    have hsub : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hinner : ⟪x - y, x - y⟫ = 0 := by
      rw [← hTinner (x - y) (x - y), hsub]
      simp
    have hnorm : ‖x - y‖ ^ 2 = 0 := by rwa [real_inner_self_eq_norm_sq] at hinner
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
  have hTsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp hTinj
  apply le_antisymm
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := exists_velocity_of_mem_gramTangent hb
    let w : Points 7 := fun i => T (v i)
    have hw : Tangent Z w := by
      intro i
      have hxi := hTinner (X i) (v i)
      rw [hTX i] at hxi
      change ⟪Z i, T (v i)⟫ = 0
      rw [hxi]
      exact hv i
    refine Submodule.subset_span ⟨w, hw, ?_⟩
    funext e
    unfold edgeVelocity edgeD
    change ⟪v e.val.1, X e.val.2⟫ + ⟪X e.val.1, v e.val.2⟫ =
      ⟪w e.val.1, Z e.val.2⟫ + ⟪Z e.val.1, w e.val.2⟫
    have hw1 : w e.val.1 = T (v e.val.1) := rfl
    have hw2 : w e.val.2 = T (v e.val.2) := rfl
    rw [hw1, hw2, ← hTX e.val.2, ← hTX e.val.1,
      hTinner (v e.val.1) (X e.val.2), hTinner (X e.val.1) (v e.val.2)]
  · intro b hb
    obtain ⟨w, hw, rfl⟩ := exists_velocity_of_mem_gramTangent hb
    choose v hv using fun i => hTsurj (w i)
    have hvt : Tangent X v := by
      intro i
      have h := hTinner (X i) (v i)
      rw [hTX i, hv i] at h
      rw [← h]
      exact hw i
    refine Submodule.subset_span ⟨v, hvt, ?_⟩
    funext e
    have e1 : ⟪w e.val.1, Z e.val.2⟫ = ⟪v e.val.1, X e.val.2⟫ := by
      rw [← hv e.val.1, ← hTX e.val.2]
      exact hTinner _ _
    have e2 : ⟪Z e.val.1, w e.val.2⟫ = ⟪X e.val.1, v e.val.2⟫ := by
      rw [← hTX e.val.1, ← hv e.val.2]
      exact hTinner _ _
    unfold edgeVelocity edgeD
    rw [e1, e2]

lemma edgeClasses_eq_of_gramEdges_eq {X Z : Points 7}
    (hgr : ∀ e : ChordIndex 7, gramEdges X e = gramEdges Z e) :
    edgeClasses X = edgeClasses Z := by
  apply le_antisymm <;> intro b hb
  · rw [mem_edgeClass_iff] at hb ⊢
    intro e f hef
    apply hb
    rw [hgr e, hgr f]
    exact hef
  · rw [mem_edgeClass_iff] at hb ⊢
    intro e f hef
    apply hb
    rw [← hgr e, ← hgr f]
    exact hef

lemma preservesClasses_of_gramEdges_eq {X Z : Points 7}
    (hfullX : FullRank X) (hfullZ : FullRank Z)
    (hXc : Configuration X) (hZc : Configuration Z)
    (hgr : ∀ e : ChordIndex 7, gramEdges X e = gramEdges Z e)
    (hpres : preservesClasses X (edgeClasses X)) :
    preservesClasses Z (edgeClasses Z) := by
  have hgt := gramTangent_eq_of_gramEdges_eq hfullX hfullZ hXc hZc hgr
  have hcl := edgeClasses_eq_of_gramEdges_eq hgr
  intro b hbZ
  have hbX : b ∈ edgeClasses X := by rwa [hcl]
  obtain ⟨w, hwW, hwS, hwperp⟩ := hpres b hbX
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [← hgt]; exact hwW
  · rw [← hcl]; exact hwS
  · intro v hvZ
    apply hwperp
    rwa [hgt]

end Sphere.Proofs.M858Work
