import SphereWork.M864.BfullKernel

/-! Consequences of the outer-product rank bound for the kernel of `Bfull`.
When `outerRank X = 6` the evaluation map on symmetric `3 × 3` forms is
injective, hence `BfullLin X` has trivial kernel.  In general its kernel has
dimension at most `6 - outerRank X`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

lemma Hmat_add (X : Points 7) (a b : blockIntersection X) :
    Hmat X (a + b) = fun i j => Hmat X a i j + Hmat X b i j := by
  funext i j
  exact edgeMatrix_add a.val b.val i j

lemma Hmat_smul (X : Points 7) (c : ℝ) (a : blockIntersection X) :
    Hmat X (c • a) = fun i j => c * Hmat X a i j := by
  funext i j
  exact edgeMatrix_smul c a.val i j

lemma matrixForm_add_fun {F G : Fin 7 → Fin 7 → ℝ} (z w : Vec 7) :
    matrixForm (fun i j => F i j + G i j) z w =
      matrixForm F z w + matrixForm G z w := by
  simp [matrixForm, mul_add, Finset.sum_add_distrib]

lemma matrixForm_smul_fun (c : ℝ) {F : Fin 7 → Fin 7 → ℝ} (z w : Vec 7) :
    matrixForm (fun i j => c * F i j) z w = c * matrixForm F z w := by
  simp only [matrixForm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma matrixForm_add_right (F : Fin 7 → Fin 7 → ℝ) (a b c : Vec 7) :
    matrixForm F a (b + c) = matrixForm F a b + matrixForm F a c := by
  simp [matrixForm, mul_add, add_mul, Finset.sum_add_distrib]

lemma matrixForm_smul_right (F : Fin 7 → Fin 7 → ℝ) (r : ℝ) (a b : Vec 7) :
    matrixForm F a (r • b) = r * matrixForm F a b := by
  simp only [matrixForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- If `Bfull a = 0`, then the symmetric matrix `Hmat a` kills the whole
point kernel `K = kernelSpace X`. -/
lemma matVec_Hmat_eq_zero_of_Bfull_zero (X : Points 7) (a : blockIntersection X)
    (hB : Bfull X a = 0) {z : Vec 7} (hz : z ∈ kernelSpace X) :
    matVec (Hmat X a) z = 0 := by
  let zK : kernelSpace X := ⟨z, hz⟩
  have h0 : Bfull X a zK = 0 := by
    rw [hB]
    rfl
  have he := edgeMatrix_vec_eq_Bfull X a zK
  funext i
  have hi := congrFun he i
  change (∑ j, edgeMatrix a.val i j * z j) = 0
  change (∑ j, edgeMatrix a.val i j * z j) = ⟪X i, Bfull X a zK⟫ at hi
  rw [hi, h0, inner_zero_right]

lemma matrixForm_Hmat_eq_zero_of_Bfull_zero (X : Points 7) (a : blockIntersection X)
    (hB : Bfull X a = 0) {z w : Vec 7} (hz : z ∈ kernelSpace X) :
    matrixForm (Hmat X a) z w = 0 := by
  rw [← coeffDot_matVec_eq_matrixForm (Hmat_symm X a)]
  rw [matVec_Hmat_eq_zero_of_Bfull_zero X a hB hz]
  simp [coeffDot]

/-- The linear map sending `a` in `blockIntersection X` evaluated against a
right inverse of `vertexMap X` to a symmetric `3 × 3` matrix. -/
def bfullSym3Lin (X : Points 7) (R : E →ₗ[ℝ] Vec 7) :
    blockIntersection X →ₗ[ℝ] sym3Sub where
  toFun a :=
    ⟨fun i j => matrixForm (Hmat X a) (R (basis3 i)) (R (basis3 j)), by
      ext i j
      change matrixForm (Hmat X a) (R (basis3 j)) (R (basis3 i)) =
        matrixForm (Hmat X a) (R (basis3 i)) (R (basis3 j))
      exact (matrixForm_symm_of_symm (Hmat_symm X a) _ _).symm⟩
  map_add' a b := by
    apply Subtype.ext
    ext i j
    change matrixForm (Hmat X (a + b)) (R (basis3 i)) (R (basis3 j)) =
      matrixForm (Hmat X a) (R (basis3 i)) (R (basis3 j)) +
        matrixForm (Hmat X b) (R (basis3 i)) (R (basis3 j))
    rw [Hmat_add, matrixForm_add_fun]
  map_smul' c a := by
    apply Subtype.ext
    ext i j
    change matrixForm (Hmat X (c • a)) (R (basis3 i)) (R (basis3 j)) =
      c * matrixForm (Hmat X a) (R (basis3 i)) (R (basis3 j))
    rw [Hmat_smul, matrixForm_smul_fun]

lemma bfullSym3Lin_apply (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (i j : Fin 3) :
    (bfullSym3Lin X R a).val i j =
      matrixForm (Hmat X a) (R (basis3 i)) (R (basis3 j)) := rfl

/-- The diagonal evaluation of `bfullSym3Lin X R a` equals the diagonal entries
of `Hmat a` when `Bfull a = 0`. -/
lemma quad3_bfullSym3Lin_eq_diag (X : Points 7) (hX : FullRank X)
    (R : E →ₗ[ℝ] Vec 7) (hR : ∀ x : E, vertexMap X (R x) = x)
    (a : blockIntersection X) (hB : Bfull X a = 0) (i : Fin 7) :
    quad3 (bfullSym3Lin X R a) (X i) = Hmat X a i i := by
  have hk : coeffBasis i - R (X i) ∈ kernelSpace X := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, vertexMap_basis, hR, sub_self]
  have hkill := matVec_Hmat_eq_zero_of_Bfull_zero X a hB hk
  have hkillL : ∀ w : Vec 7, matrixForm (Hmat X a) (coeffBasis i - R (X i)) w = 0 := by
    intro w
    rw [← coeffDot_matVec_eq_matrixForm (Hmat_symm X a), hkill]
    simp [coeffDot]
  have hkillR : ∀ w : Vec 7,
      matrixForm (Hmat X a) w (coeffBasis i - R (X i)) = 0 := by
    intro w
    rw [matrixForm_symm_of_symm (Hmat_symm X a), hkillL w]
  have hdecomp : coeffBasis i = (coeffBasis i - R (X i)) + R (X i) := by abel
  have hmat : matrixForm (Hmat X a) (coeffBasis i) (coeffBasis i) =
      matrixForm (Hmat X a) (R (X i)) (R (X i)) := by
    rw [hdecomp, matrixForm_add_left, matrixForm_add_right, matrixForm_add_right]
    rw [hkillL (coeffBasis i - R (X i)), hkillL (R (X i)), hkillR (R (X i))]
    ring
  rw [← matrixForm_basis (Hmat X a) i i]
  rw [hmat]
  have hRexp : R (X i) = X i 0 • R (basis3 0) + X i 1 • R (basis3 1) +
      X i 2 • R (basis3 2) := by
    conv_lhs => rw [← coordinateExpansion3 (X i)]
    simp only [map_add, map_smul]
  rw [hRexp]
  simp only [matrixForm_add_left, matrixForm_add_right, matrixForm_smul_left,
    matrixForm_smul_right, bfullSym3Lin_apply, quad3, Fin.sum_univ_three]
  ring

/-- `bfullSym3Lin` lands in the kernel of the diagonal evaluation when
`Bfull a = 0`. -/
lemma bfullSym3Lin_mem_ker (X : Points 7) (hX : FullRank X)
    (R : E →ₗ[ℝ] Vec 7) (hR : ∀ x : E, vertexMap X (R x) = x)
    (a : blockIntersection X) (hB : Bfull X a = 0) :
    bfullSym3Lin X R a ∈ (eval3Lin X).ker := by
  rw [LinearMap.mem_ker]
  funext i
  rw [eval3Lin_apply, quad3_bfullSym3Lin_eq_diag X hX R hR a hB i]
  exact Hmat_diag X a i

/-- Expansion of `matrixForm` at two vectors produced by a right inverse of
`vertexMap X`. -/
lemma matrixForm_R_eq_quad3 (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (x y : E) :
    matrixForm (Hmat X a) (R x) (R y) =
      ∑ p : Fin 3, ∑ q : Fin 3,
        x p * (bfullSym3Lin X R a).val p q * y q := by
  have hRexp : ∀ z : E, R z = z 0 • R (basis3 0) + z 1 • R (basis3 1) +
      z 2 • R (basis3 2) := by
    intro z
    conv_lhs => rw [← coordinateExpansion3 z]
    simp only [map_add, map_smul]
  rw [hRexp x, hRexp y]
  simp only [matrixForm_add_left, matrixForm_add_right, matrixForm_smul_left,
    matrixForm_smul_right, bfullSym3Lin_apply, Fin.sum_univ_three]
  ring

/-- The induced map from the kernel of `BfullLin` to the kernel of the
diagonal evaluation `eval3Lin` is injective. -/
lemma bfullSym3Lin_injective_on_ker (X : Points 7) (hX : FullRank X)
    (R : E →ₗ[ℝ] Vec 7) (hR : ∀ x : E, vertexMap X (R x) = x) :
    Function.Injective (fun a : (BfullLin X).ker =>
      (⟨bfullSym3Lin X R a.val,
        bfullSym3Lin_mem_ker X hX R hR a.val (LinearMap.mem_ker.mp a.property)⟩ :
        (eval3Lin X).ker)) := by
  intro a b hab
  have hval : bfullSym3Lin X R a.val = bfullSym3Lin X R b.val := by
    exact congrArg (fun y : (eval3Lin X).ker => y.val) hab
  have hdiff : bfullSym3Lin X R (a.val - b.val) = 0 := by
    rw [map_sub, hval, sub_self]
  have hBdiff : Bfull X (a.val - b.val) = 0 := by
    change BfullLin X (a.val - b.val) = 0
    rw [map_sub]
    have ha : BfullLin X a.val = 0 := LinearMap.mem_ker.mp a.property
    have hb : BfullLin X b.val = 0 := LinearMap.mem_ker.mp b.property
    rw [ha, hb, sub_self]
  let a' : blockIntersection X := a.val - b.val
  have hB' : Bfull X a' = 0 := hBdiff
  have hmatForm0 : ∀ u v : Vec 7, matrixForm (Hmat X a') u v = 0 := by
    intro u v
    have hku : u - R (vertexMap X u) ∈ kernelSpace X := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hR, sub_self]
    have hkv : v - R (vertexMap X v) ∈ kernelSpace X := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hR, sub_self]
    have hu_eq : u = (u - R (vertexMap X u)) + R (vertexMap X u) := by abel
    have hv_eq : v = (v - R (vertexMap X v)) + R (vertexMap X v) := by abel
    have h1 : matrixForm (Hmat X a') u v =
        matrixForm (Hmat X a') (R (vertexMap X u)) v := by
      conv_lhs => rw [hu_eq]
      rw [matrixForm_add_left, matrixForm_Hmat_eq_zero_of_Bfull_zero X a' hB' hku,
        zero_add]
    have h2 : matrixForm (Hmat X a') (R (vertexMap X u)) v =
        matrixForm (Hmat X a') (R (vertexMap X u)) (R (vertexMap X v)) := by
      conv_lhs => rw [hv_eq]
      rw [matrixForm_add_right]
      have hz : matrixForm (Hmat X a') (R (vertexMap X u))
          (v - R (vertexMap X v)) = 0 := by
        rw [matrixForm_symm_of_symm (Hmat_symm X a')]
        exact matrixForm_Hmat_eq_zero_of_Bfull_zero X a' hB' hkv
      rw [hz, zero_add]
    rw [h1, h2, matrixForm_R_eq_quad3]
    refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun q _ => ?_))
    have hpq : (bfullSym3Lin X R a').val p q = 0 := by
      have := congrArg (fun y : sym3Sub => y.val p q) hdiff
      simpa [a'] using this
    simp [hpq]
  have hmat0 : Hmat X a' = 0 := by
    funext i j
    have h := hmatForm0 (coeffBasis i) (coeffBasis j)
    rwa [matrixForm_basis] at h
  have he : ∀ e : ChordIndex 7, (a.val).val e = (b.val).val e := by
    intro e
    have h := congrFun (congrFun hmat0 e.val.1) e.val.2
    rw [Hmat_edge] at h
    have h' : (a.val).val e - (b.val).val e = 0 := by
      simpa [a'] using h
    exact sub_eq_zero.mp h'
  apply Subtype.ext
  apply Subtype.ext
  funext e
  exact he e

/-- When the outer-product rank is maximal (`6`), `BfullLin X` is injective. -/
theorem ker_BfullLin_eq_bot_of_outerRank_six (X : Points 7) (hX : FullRank X)
    (hout : outerRank X = 6) : (BfullLin X).ker = ⊥ := by
  have h := finrank_ker_BfullLin_le X hX
  rw [hout, Nat.sub_self] at h
  have h0 : Module.finrank ℝ (BfullLin X).ker = 0 := Nat.eq_zero_of_le_zero h
  exact Submodule.finrank_eq_zero.mp h0

end Sphere.Proofs.M864Work
