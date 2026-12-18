import SphereWork.M858.Rotation
import SphereWork.M858.TangentKernel
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Analytic continuation of the kernel-vanishing criterion for edge matrices. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-- Matrix of the coordinates of seven points. -/
def pointMat (Y : Points 7) : Matrix (Fin 7) (Fin 3) ℝ :=
  fun i a => Y i a

/-- The 3×3 Gram matrix of the coordinate matrix. -/
def gram3 (Y : Points 7) : Matrix (Fin 3) (Fin 3) ℝ :=
  (pointMat Y)ᵀ * pointMat Y

/-- The determinant-scaled orthogonal projection onto the kernel of `pointMat`. -/
def projTilde (Y : Points 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  (gram3 Y).det • (1 : Matrix (Fin 7) (Fin 7) ℝ) -
    pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ

lemma vertexMap_apply_coord (Y : Points 7) (z : Vec 7) (a : Fin 3) :
    (vertexMap Y z) a = ∑ i, z i * Y i a := by
  have h' := congrArg (fun x : E => x a) (vertexMap_apply Y z)
  simp only [vertexMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
  simpa using h'

lemma mulVec_transpose_apply_coord (Y : Points 7) (z : Vec 7) (a : Fin 3) :
    ((pointMat Y)ᵀ *ᵥ z) a = ∑ i, z i * Y i a := by
  simp [Matrix.mulVec, dotProduct, pointMat, mul_comm]

lemma vertexMap_eq_zero_iff_mulVec (Y : Points 7) (z : Vec 7) :
    vertexMap Y z = 0 ↔ (pointMat Y)ᵀ *ᵥ z = 0 := by
  constructor
  · intro h
    funext a
    rw [mulVec_transpose_apply_coord (Y := Y) (z := z) a]
    have h' := congrArg (fun x : E => x a) h
    simpa [vertexMap_apply_coord] using h'
  · intro h
    apply PiLp.ext
    intro a
    rw [PiLp.zero_apply, vertexMap_apply_coord]
    have h' := congrFun h a
    rw [mulVec_transpose_apply_coord] at h'
    simpa using h'

lemma matrixForm_eq_dotProduct_mulVec (F : Fin 7 → Fin 7 → ℝ) (z w : Vec 7) :
    matrixForm F z w = z ⬝ᵥ (Matrix.of F *ᵥ w) := by
  simp only [matrixForm, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma gram3_transpose (Y : Points 7) : (gram3 Y)ᵀ = gram3 Y := by
  simp [gram3, Matrix.transpose_mul]

lemma pointMat_transpose_mul_pointMat (Y : Points 7) :
    pointMat Y * (pointMat Y)ᵀ = Matrix.of (fun i j : Fin 7 => ⟪Y i, Y j⟫) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, pointMat, Matrix.of_apply]
  rw [Cap.coord_inner (Y i) (Y j)]
  simp only [Fin.sum_univ_three]

lemma adjugate_transpose_eq (Y : Points 7) :
    ((gram3 Y).adjugate)ᵀ = (gram3 Y).adjugate := by
  rw [Matrix.adjugate_transpose, gram3_transpose]

lemma projTilde_transpose (Y : Points 7) : (projTilde Y)ᵀ = projTilde Y := by
  simp only [projTilde, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ)ᵀ =
      pointMat Y * ((gram3 Y).adjugate)ᵀ * (pointMat Y)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, adjugate_transpose_eq]

lemma projTilde_mul_pointMat (Y : Points 7) :
    projTilde Y * pointMat Y = 0 := by
  simp only [projTilde, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have h : pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ * pointMat Y =
      (gram3 Y).det • pointMat Y := by
    have h1 : pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ * pointMat Y =
        pointMat Y * ((gram3 Y).adjugate * gram3 Y) := by
      simp only [gram3, Matrix.mul_assoc]
    rw [h1, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [h, sub_eq_zero]

lemma transpose_pointMat_mul_projTilde (Y : Points 7) :
    (pointMat Y)ᵀ * projTilde Y = 0 := by
  simp only [projTilde, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  have h : (pointMat Y)ᵀ * (pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ) =
      (gram3 Y).det • (pointMat Y)ᵀ := by
    have h1 : (pointMat Y)ᵀ * (pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ) =
        gram3 Y * (gram3 Y).adjugate * (pointMat Y)ᵀ := by
      simp only [gram3, Matrix.mul_assoc]
    rw [h1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  rw [h, sub_eq_zero]

/-- If `vertexMap Y z = 0`, the scaled projection acts on `z` as multiplication by `det`. -/
lemma projTilde_mulVec_eq_smul (Y : Points 7) {z : Vec 7} (hz : vertexMap Y z = 0) :
    projTilde Y *ᵥ z = (gram3 Y).det • z := by
  have hz' : (pointMat Y)ᵀ *ᵥ z = 0 := (vertexMap_eq_zero_iff_mulVec Y z).mp hz
  have h1 : (pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ) *ᵥ z = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz', Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have h2 : projTilde Y *ᵥ z =
      (gram3 Y).det • ((1 : Matrix (Fin 7) (Fin 7) ℝ) *ᵥ z) -
        (pointMat Y * (gram3 Y).adjugate * (pointMat Y)ᵀ) *ᵥ z := by
    simp [projTilde, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [h2, h1, Matrix.one_mulVec, sub_zero]

/-- `FullRank Y` implies the 3×3 Gram matrix has nonzero determinant. -/
lemma det_gram3_ne_zero {Y : Points 7} (hY : FullRank Y) : (gram3 Y).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let z : E := ∑ a : Fin 3, v a • basis3 a
  have hzY (i : Fin 7) : ⟪z, Y i⟫ = ∑ a : Fin 3, v a * Y i a := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro a _
    rw [real_inner_smul_left]
    have hb : ⟪basis3 a, Y i⟫ = Y i a := by
      rw [innerCoordinates3]
      fin_cases a <;> simp [basis3, xyz]
    rw [hb]
  have hgram (a b : Fin 3) : gram3 Y a b = ∑ i : Fin 7, Y i a * Y i b := by
    simp [gram3, Matrix.mul_apply, Matrix.transpose_apply, pointMat]
  have hG (a : Fin 3) : ∑ b : Fin 3, (∑ i : Fin 7, Y i a * Y i b) * v b = 0 := by
    have h := congrFun hv0 a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    simpa [hgram] using h
  have hsum0 : ∑ i : Fin 7, (⟪z, Y i⟫) ^ 2 = 0 := by
    have hsq : ∑ i : Fin 7, (⟪z, Y i⟫) ^ 2 =
        ∑ a : Fin 3, (∑ b : Fin 3, (∑ i : Fin 7, Y i a * Y i b) * v b) * v a := by
      calc
        ∑ i : Fin 7, (⟪z, Y i⟫) ^ 2
            = ∑ i : Fin 7, (∑ a : Fin 3, v a * Y i a) * (∑ b : Fin 3, v b * Y i b) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hzY i, sq]
        _ = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 7, Y i a * Y i b) * (v a * v b) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = ∑ a : Fin 3, (∑ b : Fin 3, (∑ i : Fin 7, Y i a * Y i b) * v b) * v a := by
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro b _
              ring
    rw [hsq]
    simp only [hG, zero_mul, Finset.sum_const_zero]
  have hzY0 (i : Fin 7) : ⟪z, Y i⟫ = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (⟪z, Y i⟫))).mp hsum0
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (this i (Finset.mem_univ i))
  have hmem : z ∈ Submodule.span ℝ (Set.range Y) := by rw [hY]; exact Submodule.mem_top
  have horth : ⟪z, z⟫ = 0 := by
    refine Submodule.span_induction (p := fun x _ => ⟪z, x⟫ = 0) ?_ ?_ ?_ ?_ hmem
    · rintro x ⟨i, rfl⟩; exact hzY0 i
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hz0 : z = 0 := by
    have hnorm : ‖z‖ ^ 2 = 0 := by rwa [real_inner_self_eq_norm_sq] at horth
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  apply hvne
  funext a
  have hza : z a = v a := by
    fin_cases a <;> simp [z, basis3, xyz, Fin.sum_univ_three]
  have hcoord := congrArg (fun x : E => x a) hz0
  rw [PiLp.zero_apply] at hcoord
  simpa [hza] using hcoord

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

/-! ### Analyticity of the projection along rotation curves -/

/-- Analyticity of the determinant of a curve of 3×3 matrices. -/
lemma analyticAt_det3 {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {θ0 : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) θ0) :
    AnalyticAt ℝ (fun t => (A t).det) θ0 := by
  have hfun : (fun t => (A t).det) =
      fun t => (A t) 0 0 * (A t) 1 1 * (A t) 2 2 - (A t) 0 0 * (A t) 1 2 * (A t) 2 1
      - (A t) 0 1 * (A t) 1 0 * (A t) 2 2 + (A t) 0 1 * (A t) 1 2 * (A t) 2 0
      + (A t) 0 2 * (A t) 1 0 * (A t) 2 1 - (A t) 0 2 * (A t) 1 1 * (A t) 2 0 := by
    funext t
    exact Matrix.det_fin_three (A t)
  rw [hfun]
  fun_prop

/-- Analyticity of entries of the adjugate of a curve of 3×3 matrices. -/
lemma analyticAt_adjugate3 {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {θ0 : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) θ0) (i j : Fin 3) :
    AnalyticAt ℝ (fun t => (A t).adjugate i j) θ0 := by
  have hfun : (fun t => (A t).adjugate i j) =
      match i, j with
      | 0, 0 => fun t => (A t) 1 1 * (A t) 2 2 - (A t) 1 2 * (A t) 2 1
      | 0, 1 => fun t => -((A t) 0 1 * (A t) 2 2) + (A t) 0 2 * (A t) 2 1
      | 0, 2 => fun t => (A t) 0 1 * (A t) 1 2 - (A t) 0 2 * (A t) 1 1
      | 1, 0 => fun t => -((A t) 1 0 * (A t) 2 2) + (A t) 1 2 * (A t) 2 0
      | 1, 1 => fun t => (A t) 0 0 * (A t) 2 2 - (A t) 0 2 * (A t) 2 0
      | 1, 2 => fun t => -((A t) 0 0 * (A t) 1 2) + (A t) 0 2 * (A t) 1 0
      | 2, 0 => fun t => (A t) 1 0 * (A t) 2 1 - (A t) 1 1 * (A t) 2 0
      | 2, 1 => fun t => -((A t) 0 0 * (A t) 2 1) + (A t) 0 1 * (A t) 2 0
      | 2, 2 => fun t => (A t) 0 0 * (A t) 1 1 - (A t) 0 1 * (A t) 1 0 := by
    funext t
    have := congrFun (congrFun (Matrix.adjugate_fin_three (A t)) i) j
    fin_cases i <;> fin_cases j <;> simpa using this
  rw [hfun]
  fin_cases i <;> fin_cases j <;> fun_prop

/-- Analyticity of matrix multiplication for curves of matrices. -/
lemma analyticAt_mat_mul {ι κ μ : Type*} [Fintype κ]
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ} {θ0 : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) θ0)
    (hB : ∀ i j, AnalyticAt ℝ (fun t => B t i j) θ0) :
    ∀ i j, AnalyticAt ℝ (fun t => (A t * B t) i j) θ0 := by
  intro i j
  have hfun : (fun t => (A t * B t) i j) =
      fun t => ∑ k, A t i k * B t k j := by
    funext t
    rw [Matrix.mul_apply]
  rw [hfun]
  exact Finset.analyticAt_fun_sum _ (fun k _ => (hA i k).mul (hB k j))

lemma analyticAt_projTilde {Y : ℝ → Points 7} {θ0 : ℝ}
    (hY : ∀ i a, AnalyticAt ℝ (fun t => Y t i a) θ0) (i j : Fin 7) :
    AnalyticAt ℝ (fun t => projTilde (Y t) i j) θ0 := by
  have hgram_entry (a b : Fin 3) :
      AnalyticAt ℝ (fun t => gram3 (Y t) a b) θ0 := by
    have hfun : (fun t => gram3 (Y t) a b) =
        fun t => ∑ k : Fin 7, Y t k a * Y t k b := by
      funext t
      simp [gram3, Matrix.mul_apply, Matrix.transpose_apply, pointMat]
    rw [hfun]
    exact Finset.analyticAt_fun_sum _ (fun k _ => (hY k a).mul (hY k b))
  have hdet : AnalyticAt ℝ (fun t => (gram3 (Y t)).det) θ0 :=
    analyticAt_det3 hgram_entry
  have hadj (a b : Fin 3) :
      AnalyticAt ℝ (fun t => (gram3 (Y t)).adjugate a b) θ0 :=
    analyticAt_adjugate3 hgram_entry a b
  have hpt : ∀ (i : Fin 7) (a : Fin 3),
      AnalyticAt ℝ (fun t => (pointMat (Y t)) i a) θ0 := by
    intro i a
    simpa [pointMat] using hY i a
  have hptT : ∀ (a : Fin 3) (i : Fin 7),
      AnalyticAt ℝ (fun t => ((pointMat (Y t))ᵀ) a i) θ0 := by
    intro a i
    simpa [pointMat] using hY i a
  have hprod1 := analyticAt_mat_mul hpt hadj
  have hprod2 := analyticAt_mat_mul hprod1 hptT
  have hscalar : AnalyticAt ℝ
      (fun t => ((gram3 (Y t)).det • (1 : Matrix (Fin 7) (Fin 7) ℝ)) i j) θ0 := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    exact hdet.mul analyticAt_const
  have hsub := hscalar.sub (hprod2 i j)
  have hfun2 : (fun t => projTilde (Y t) i j) =
      fun t => ((gram3 (Y t)).det • (1 : Matrix (Fin 7) (Fin 7) ℝ)) i j -
        (pointMat (Y t) * (gram3 (Y t)).adjugate * (pointMat (Y t))ᵀ) i j := by
    funext t
    simp [projTilde, Matrix.sub_apply]
  rw [hfun2]
  exact AnalyticAt.congr (f := fun t => ((gram3 (Y t)).det • (1 : Matrix (Fin 7) (Fin 7) ℝ)) i j -
        (pointMat (Y t) * (gram3 (Y t)).adjugate * (pointMat (Y t))ᵀ) i j) hsub
    (Filter.Eventually.of_forall (fun t => rfl))

/-- Rotating the points indexed by `S` around the unit axis `u`. -/
def rotPoints (S : Finset (Fin 7)) (u : E) (θ : ℝ) (X : Points 7) : Points 7 :=
  fun i => if i ∈ S then rotAxis u θ (X i) else X i

lemma analyticAt_rotPoints_coord (S : Finset (Fin 7)) (u : E) (X : Points 7) (θ0 : ℝ) :
    ∀ i a, AnalyticAt ℝ (fun t => rotPoints S u t X i a) θ0 := by
  intro i a
  by_cases hi : i ∈ S
  · simp only [rotPoints, if_pos hi]
    exact analyticAt_rotAxis_coord u (X i) a θ0
  · simp only [rotPoints, if_neg hi]
    exact analyticAt_const

/-- The edge vector as a matrix (repackage the definitional `Fin 7 → Fin 7 → ℝ`). -/
def edgeMat (b : EdgeSpace 7) : Matrix (Fin 7) (Fin 7) ℝ := edgeMatrix b

/-- The projected edge-vector matrix `P_kerG · b · P_kerG` without division by `det`. -/
def projMat (b : EdgeSpace 7) (Y : Points 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  projTilde Y * edgeMat b * projTilde Y

lemma analyticAt_projMat (b : EdgeSpace 7) {Y : ℝ → Points 7} {θ0 : ℝ}
    (hY : ∀ i a, AnalyticAt ℝ (fun t => Y t i a) θ0) (i j : Fin 7) :
    AnalyticAt ℝ (fun t => projMat b (Y t) i j) θ0 := by
  have hP := analyticAt_projTilde hY
  have hB : ∀ i j : Fin 7, AnalyticAt ℝ (fun t => (edgeMat b) i j) θ0 :=
    fun i j => analyticAt_const
  exact analyticAt_mat_mul (analyticAt_mat_mul hP hB) hP i j

/-- Identity principle along a rotation curve for the projected matrix. -/
lemma projMat_eq_zero_of_eventually_zero {b : EdgeSpace 7} {S : Finset (Fin 7)}
    {u : E} {X : Points 7}
    (hevent : ∀ᶠ θ in 𝓝 (0 : ℝ), projMat b (rotPoints S u θ X) = 0) :
    ∀ θ : ℝ, projMat b (rotPoints S u θ X) = 0 := by
  intro θ
  ext i j
  have hana : AnalyticOnNhd ℝ (fun t => projMat b (rotPoints S u t X) i j) Set.univ :=
    fun t _ => analyticAt_projMat b (analyticAt_rotPoints_coord S u X t) i j
  have hzero : (fun t => projMat b (rotPoints S u t X) i j) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [hevent] with t ht
    exact congrFun (congrFun ht i) j
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (f := fun t => projMat b (rotPoints S u t X) i j)
    (g := fun _ : ℝ => 0) hana analyticOnNhd_const hzero
  exact congrFun heq θ

/-! ### Matrix criterion for `compress` -/

lemma dotProduct_mulVec_mulVec (A B : Matrix (Fin 7) (Fin 7) ℝ) (u v : Vec 7) :
    u ⬝ᵥ ((A * B) *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ (B *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma dotProduct_proj_sandwich (P B : Matrix (Fin 7) (Fin 7) ℝ) (hP : Pᵀ = P)
    (z w : Vec 7) :
    (P *ᵥ z) ⬝ᵥ (B *ᵥ (P *ᵥ w)) = z ⬝ᵥ ((P * B * P) *ᵥ w) := by
  have hstep (X : Vec 7) : (P *ᵥ z) ⬝ᵥ X = z ⬝ᵥ (P *ᵥ X) := by
    have hzP : P *ᵥ z = z ᵥ* P := by
      simpa [hP] using Matrix.mulVec_transpose P z
    rw [hzP]
    exact (Matrix.dotProduct_mulVec z P X).symm
  rw [hstep]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma matrix_eq_zero_of_dot_mulVec {M : Matrix (Fin 7) (Fin 7) ℝ}
    (h : ∀ u v : Vec 7, u ⬝ᵥ (M *ᵥ v) = 0) : M = 0 := by
  ext i j
  have hv := h (Pi.single i 1) (Pi.single j 1)
  simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.single_apply, Finset.sum_ite_eq',
    mul_comm] using hv

lemma edgeBilinear_eq_dot (b : EdgeSpace 7) (z w : Vec 7) :
    edgeBilinear b z w = z ⬝ᵥ (edgeMatrix b *ᵥ w) := by
  rw [edgeBilinear_matrixForm]
  exact matrixForm_eq_dotProduct_mulVec (edgeMatrix b) z w

lemma compress_eq_zero_iff_projMat_eq_zero {X : Points 7} (hX : FullRank X)
    (b : EdgeSpace 7) :
    compress X b = 0 ↔ projMat b X = 0 := by
  constructor
  · intro hc
    have hzero : ∀ u v : Vec 7, u ⬝ᵥ (projMat b X *ᵥ v) = 0 := by
      intro u v
      let z : Vec 7 := projTilde X *ᵥ u
      let w : Vec 7 := projTilde X *ᵥ v
      have hz : vertexMap X z = 0 := by
        rw [vertexMap_eq_zero_iff_mulVec]
        change (pointMat X)ᵀ *ᵥ (projTilde X *ᵥ u) = 0
        rw [Matrix.mulVec_mulVec, transpose_pointMat_mul_projTilde, Matrix.zero_mulVec]
      have hw : vertexMap X w = 0 := by
        rw [vertexMap_eq_zero_iff_mulVec]
        change (pointMat X)ᵀ *ᵥ (projTilde X *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, transpose_pointMat_mul_projTilde, Matrix.zero_mulVec]
      have hczw : edgeBilinear b z w = 0 := by
        have hh := congrFun (congrFun hc ⟨z, hz⟩) ⟨w, hw⟩
        exact hh
      rw [edgeBilinear_eq_dot] at hczw
      have hP : (projTilde X)ᵀ = projTilde X := projTilde_transpose X
      have hsand := dotProduct_proj_sandwich (projTilde X) (edgeMat b) hP u v
      have hproj : projMat b X = projTilde X * edgeMat b * projTilde X := rfl
      rw [hproj, ← hsand]
      simpa [z, w, edgeMat] using hczw
    exact matrix_eq_zero_of_dot_mulVec hzero
  · intro hP
    funext z w
    have hz := projTilde_mulVec_eq_smul X z.property
    have hw := projTilde_mulVec_eq_smul X w.property
    have hd : (gram3 X).det ≠ 0 := det_gram3_ne_zero hX
    have hmid : (projTilde X *ᵥ z.val) ⬝ᵥ (edgeMat b *ᵥ (projTilde X *ᵥ w.val)) = 0 := by
      have hP' : projTilde X * edgeMat b * projTilde X = 0 := hP
      have h := dotProduct_proj_sandwich (projTilde X) (edgeMat b) (projTilde_transpose X)
        z.val w.val
      rw [hP'] at h
      simpa using h
    rw [hz, hw] at hmid
    rw [Matrix.mulVec_smul] at hmid
    have hmid2 : ((gram3 X).det * (gram3 X).det) * (z.val ⬝ᵥ (edgeMat b *ᵥ w.val)) = 0 := by
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm, mul_comm] using hmid
    change edgeBilinear b z.val w.val = 0
    rw [edgeBilinear_eq_dot]
    change z.val ⬝ᵥ (edgeMat b *ᵥ w.val) = 0
    have hsq : ((gram3 X).det * (gram3 X).det) ≠ 0 := mul_ne_zero hd hd
    exact (mul_eq_zero.mp hmid2).resolve_left hsq

end Sphere.Proofs.M858Work
