import SphereWork.M864.BfullBound
import SphereWork.M864.RankBounds

/-! Kernel bound for `BfullLin` via symmetric 3×3 matrices and the
outer-product rank. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- The endomorphism `x ↦ ∑ z_i v_i` for `z = R x`, attached to an edge
element through the chosen velocity lift. -/
def Baux (X : Points 7) (R : E →ₗ[ℝ] Vec 7) :
    blockIntersection X →ₗ[ℝ] (E →ₗ[ℝ] E) where
  toFun a := (pointMapLinear (velJ X a)).comp R
  map_add' a b := by
    apply LinearMap.ext; intro x
    simp [LinearMap.comp_apply, map_add]
  map_smul' c a := by
    apply LinearMap.ext; intro x
    simp [LinearMap.comp_apply, map_smul]

@[simp] lemma Baux_apply (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (x : E) :
    Baux X R a x = vertexMap (velJ X a) (R x) := rfl

/-- Matrix of the symmetric part `B + Bᵀ` of an endomorphism. -/
def symMat (B : E →ₗ[ℝ] E) : Mat3 :=
  fun p q => ⟪B (basis3 p), basis3 q⟫ + ⟪basis3 p, B (basis3 q)⟫

lemma symMat_symm (B : E →ₗ[ℝ] E) : (symMat B)ᵀ = symMat B := by
  ext p q
  simp only [Matrix.transpose_apply, symMat]
  rw [real_inner_comm (B (basis3 q)) (basis3 p),
    real_inner_comm (basis3 q) (B (basis3 p))]
  ring

lemma symMat_add (B C : E →ₗ[ℝ] E) :
    symMat (B + C) = symMat B + symMat C := by
  ext p q
  simp only [symMat, Matrix.add_apply, LinearMap.add_apply, inner_add_left,
    inner_add_right]
  ring

lemma symMat_smul (c : ℝ) (B : E →ₗ[ℝ] E) :
    symMat (c • B) = c • symMat B := by
  ext p q
  simp only [symMat, Matrix.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  ring

/-- Matrix of the symmetric part of `Baux`, as an element of `sym3Sub`. -/
def symDirLin (X : Points 7) (R : E →ₗ[ℝ] Vec 7) :
    blockIntersection X →ₗ[ℝ] sym3Sub where
  toFun a := ⟨symMat (Baux X R a), (mem_sym3Sub).mpr (symMat_symm (Baux X R a))⟩
  map_add' a b := by
    apply Subtype.ext
    change symMat (Baux X R (a + b)) = symMat (Baux X R a) + symMat (Baux X R b)
    rw [map_add, symMat_add]
  map_smul' c a := by
    apply Subtype.ext
    change symMat (Baux X R (c • a)) = c • symMat (Baux X R a)
    rw [map_smul, symMat_smul]

lemma inner_B_eq_sum (B : E →ₗ[ℝ] E) (x : E) :
    ⟪B x, x⟫ = ∑ p : Fin 3, ∑ q : Fin 3,
      x p * x q * ⟪B (basis3 p), basis3 q⟫ := by
  have hBx : B x = ∑ q : Fin 3, x q • B (basis3 q) := by
    conv_lhs => rw [← coordinateExpansion3 x]
    simp [Fin.sum_univ_three, map_add, map_smul]
  have hxx : x = ∑ p : Fin 3, x p • basis3 p := by
    simpa [Fin.sum_univ_three] using (coordinateExpansion3 x).symm
  calc
    ⟪B x, x⟫ = ⟪∑ q : Fin 3, x q • B (basis3 q), x⟫ := by rw [hBx]
    _ = ⟪∑ q : Fin 3, x q • B (basis3 q),
        ∑ p : Fin 3, x p • basis3 p⟫ := by
      exact congrArg (fun y : E => ⟪∑ q : Fin 3, x q • B (basis3 q), y⟫) hxx
    _ = ∑ q : Fin 3, ∑ p : Fin 3,
        x q * x p * ⟪B (basis3 q), basis3 p⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [real_inner_smul_left, inner_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [real_inner_smul_right]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      ring

lemma quad3_symMat (B : E →ₗ[ℝ] E) (x : E) :
    quad3 ⟨symMat B, (mem_sym3Sub).mpr (symMat_symm B)⟩ x = 2 * ⟪B x, x⟫ := by
  rw [inner_B_eq_sum]
  unfold quad3
  simp only [symMat, mul_add, add_mul, Finset.sum_add_distrib]
  have hfirst : (∑ a : Fin 3, ∑ b : Fin 3,
        x a * ⟪B (basis3 a), basis3 b⟫ * x b) =
      ∑ p : Fin 3, ∑ q : Fin 3, x p * x q * ⟪B (basis3 p), basis3 q⟫ := by
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    ring
  have hsecond : (∑ a : Fin 3, ∑ b : Fin 3,
        x a * ⟪basis3 a, B (basis3 b)⟫ * x b) =
      ∑ p : Fin 3, ∑ q : Fin 3, x p * x q * ⟪B (basis3 p), basis3 q⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rw [real_inner_comm (basis3 q) (B (basis3 p))]
    ring
  rw [hfirst, hsecond]
  ring


lemma inner_B_sum (B : E →ₗ[ℝ] E) (u v : E) :
    ⟪B u, v⟫ = ∑ p : Fin 3, ∑ q : Fin 3,
      u p * v q * ⟪B (basis3 p), basis3 q⟫ := by
  have hBu : B u = ∑ p : Fin 3, u p • B (basis3 p) := by
    conv_lhs => rw [← coordinateExpansion3 u]
    simp [Fin.sum_univ_three, map_add, map_smul]
  have hv : v = ∑ q : Fin 3, v q • basis3 q := by
    simpa [Fin.sum_univ_three] using (coordinateExpansion3 v).symm
  calc
    ⟪B u, v⟫ = ⟪∑ p : Fin 3, u p • B (basis3 p), v⟫ := by rw [hBu]
    _ = ⟪∑ p : Fin 3, u p • B (basis3 p),
        ∑ q : Fin 3, v q • basis3 q⟫ := by
      exact congrArg (fun y : E => ⟪∑ p : Fin 3, u p • B (basis3 p), y⟫) hv
    _ = ∑ p : Fin 3, ∑ q : Fin 3,
        u p * v q * ⟪B (basis3 p), basis3 q⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [real_inner_smul_left, inner_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [real_inner_smul_right]
      ring

lemma inner_symMat (B : E →ₗ[ℝ] E) (u v : E) :
    ⟪B u, v⟫ + ⟪u, B v⟫ =
      ∑ p : Fin 3, ∑ q : Fin 3, u p * v q * symMat B p q := by
  rw [inner_B_sum B u v]
  have h2 : ⟪u, B v⟫ = ∑ p : Fin 3, ∑ q : Fin 3,
      u p * v q * ⟪basis3 p, B (basis3 q)⟫ := by
    rw [real_inner_comm, inner_B_sum B v u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rw [real_inner_comm (B (basis3 q)) (basis3 p)]
    ring
  rw [h2]
  simp only [symMat, mul_add, Finset.sum_add_distrib]

lemma Baux_eq_velJ_of_mem_ker (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (hR : ∀ x, vertexMap X (R x) = x)
    {a : blockIntersection X} (ha : a ∈ (BfullLin X).ker) (i : Fin 7) :
    Baux X R a (X i) = velJ X a i := by
  let z : Vec 7 := R (X i) - coeffBasis i
  have hz : z ∈ kernelSpace X := by
    apply LinearMap.mem_ker.mpr
    change vertexMap X (R (X i) - coeffBasis i) = 0
    rw [map_sub, hR, vertexMap_basis X i, sub_self]
  have hlin : BfullLin X a = 0 := LinearMap.mem_ker.mp ha
  have hzero : Bfull X a ⟨z, hz⟩ = 0 := by
    have h := LinearMap.congr_fun hlin ⟨z, hz⟩
    simpa [Bfull] using h
  rw [Bfull_apply] at hzero
  have hvz : vertexMap (velJ X a) z = 0 := hzero
  change vertexMap (velJ X a) (R (X i) - coeffBasis i) = 0 at hvz
  rw [map_sub, vertexMap_basis] at hvz
  exact sub_eq_zero.mp hvz

lemma eval3Lin_symDir_eq_zero (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (hR : ∀ x, vertexMap X (R x) = x)
    {a : blockIntersection X} (ha : a ∈ (BfullLin X).ker) :
    eval3Lin X (symDirLin X R a) = 0 := by
  funext i
  change quad3 ⟨symMat (Baux X R a), _⟩ (X i) = 0
  rw [quad3_symMat]
  rw [Baux_eq_velJ_of_mem_ker X R hR ha i]
  have ht := (velJ_allowed X a).1 i
  rw [real_inner_comm]
  simp [ht]

def bfullKerToEvalKer (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (hR : ∀ x, vertexMap X (R x) = x) :
    (BfullLin X).ker →ₗ[ℝ] (eval3Lin X).ker where
  toFun a := ⟨symDirLin X R a.val, by
    rw [LinearMap.mem_ker]
    exact eval3Lin_symDir_eq_zero X R hR a.property⟩
  map_add' a b := by
    apply Subtype.ext
    simp [map_add]
  map_smul' c a := by
    apply Subtype.ext
    simp [map_smul]

lemma bfullKerToEvalKer_injective (X : Points 7) (R : E →ₗ[ℝ] Vec 7)
    (hR : ∀ x, vertexMap X (R x) = x) :
    Function.Injective (bfullKerToEvalKer X R hR) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply Subtype.ext
  have hmat : symMat (Baux X R a.val) = 0 := by
    have h := congrArg (fun y : (eval3Lin X).ker => y.val) ha
    simpa [bfullKerToEvalKer, symDirLin] using h
  apply Subtype.ext
  funext e
  obtain ⟨⟨i, j⟩, hij⟩ := e
  change (a.val : blockIntersection X).val ⟨(i, j), hij⟩ = 0
  have hev : (a.val : blockIntersection X).val ⟨(i, j), hij⟩ =
      edgeD X (velJ X a.val) i j := by
    have h := congrFun (velJ_edgeVelocity X a.val) ⟨(i, j), hij⟩
    simpa [edgeVelocity] using h.symm
  rw [hev]
  unfold edgeD
  rw [← Baux_eq_velJ_of_mem_ker X R hR (a := a.val) a.property i,
    ← Baux_eq_velJ_of_mem_ker X R hR (a := a.val) a.property j]
  rw [inner_symMat]
  simp [hmat]

lemma finrank_ker_BfullLin_le (X : Points 7) (hX : FullRank X) :
    Module.finrank ℝ (BfullLin X).ker ≤ 6 - outerRank X := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hX))
  have hR' (x : E) : vertexMap X (R x) = x := LinearMap.congr_fun hR x
  have hinj := bfullKerToEvalKer_injective X R hR'
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_ker_eval3Lin X] at hle

lemma BfullLin_injective_of_outerRank_six {X : Points 7} (hX : FullRank X)
    (h : outerRank X = 6) : Function.Injective (BfullLin X) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  have hfin : Module.finrank ℝ (BfullLin X).ker = 0 := by
    have hb := finrank_ker_BfullLin_le X hX
    rw [h] at hb
    omega
  have : a ∈ (⊥ : Submodule ℝ (blockIntersection X)) := by
    rw [← Submodule.finrank_eq_zero.mp hfin]
    exact ha
  simpa using this

end Sphere.Proofs.M864Work
