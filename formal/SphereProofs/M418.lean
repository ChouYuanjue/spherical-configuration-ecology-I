import SphereTasks.Part1B
import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

abbrev T4Idx := Fin 4 → Fin 3
abbrev T4Space := EuclideanSpace ℝ T4Idx

def split4 : T4Idx ≃ Fin 3 × (Fin 3 × (Fin 3 × Fin 3)) where
  toFun a := (a 0, a 1, a 2, a 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv a := by funext j; fin_cases j <;> rfl
  right_inv p := by rcases p with ⟨a,b,c,d⟩; rfl

lemma sum_fun4 (f : T4Idx → ℝ) :
    ∑ a, f a = ∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ a3 : Fin 3, f ![a0,a1,a2,a3] := by
  rw [Fintype.sum_equiv split4 (fun a => f a) (fun p => f (split4.symm p)) (by simp)]
  simp only [Fintype.sum_prod_type]
  simp [split4]

def vec4 (x : E) (a : T4Idx) : ℝ := ∏ j : Fin 4, x (a j)

def del (i j : Fin 3) : ℝ := if i = j then (1:ℝ) else 0

def Kf (B : Fin 3 → Fin 3 → ℝ) (a : T4Idx) : ℝ :=
  (1/6) * (
    B (a 0) (a 1) * del (a 2) (a 3) +
    B (a 0) (a 2) * del (a 1) (a 3) +
    B (a 0) (a 3) * del (a 1) (a 2) +
    del (a 0) (a 1) * B (a 2) (a 3) +
    del (a 0) (a 2) * B (a 1) (a 3) +
    del (a 0) (a 3) * B (a 1) (a 2))

def Kt (B : Fin 3 → Fin 3 → ℝ) : T4Space := WithLp.toLp 2 (Kf B)
def Jt : T4Space := Kt del

def Rf (A : Fin 3 → Fin 3 → ℝ) (a : T4Idx) : ℝ :=
  (1/3) * (A (a 0) (a 1) * A (a 2) (a 3) +
           A (a 0) (a 2) * A (a 1) (a 3) +
           A (a 0) (a 3) * A (a 1) (a 2))

def Rt (A : Fin 3 → Fin 3 → ℝ) : T4Space := WithLp.toLp 2 (Rf A)

def eval4 (Z : T4Space) (x : E) : ℝ :=
  ∑ a : T4Idx, vec4 x a * (Z a)

def matIp (B C : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, B i j * C i j
def matTr (B : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, B i i
def matMul (B C : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => ∑ k : Fin 3, B i k * C k j
def matSq (B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := matMul B B

lemma inner_T4 (Z W : T4Space) : ⟪Z, W⟫ = ∑ a : T4Idx, Z a * W a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial]
  ring

lemma eval4_K (B : Fin 3 → Fin 3 → ℝ) (x : E) :
    eval4 (Kt B) x = (∑ i : Fin 3, ∑ j : Fin 3, B i j * x i * x j) * (∑ i : Fin 3, (x i)^2) := by
  unfold eval4 Kt Kf
  rw [sum_fun4]
  simp only [Fin.sum_univ_three]
  simp [vec4, Fin.prod_univ_four, del]
  ring

lemma eval4_R (A : Fin 3 → Fin 3 → ℝ) (x : E) :
    eval4 (Rt A) x = (∑ i : Fin 3, ∑ j : Fin 3, A i j * x i * x j)^2 := by
  unfold eval4 Rt Rf
  rw [sum_fun4]
  simp only [Fin.sum_univ_three]
  simp [vec4, Fin.prod_univ_four, del]
  ring

lemma del_symm : ∀ i j : Fin 3, del i j = del j i := by
  intro i j; unfold del; by_cases h : i = j <;> simp [h, eq_comm]

lemma matIp_del_del : matIp del del = 3 := by
  unfold matIp del; simp only [Fin.sum_univ_three]; norm_num

lemma matTr_del : matTr del = 3 := by
  unfold matTr del; simp only [Fin.sum_univ_three]; norm_num

lemma inner_Kt (B C : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (hC : ∀ i j, C i j = C j i) :
    ⟪Kt B, Kt C⟫ = (7/6) * matIp B C + (1/6) * matTr B * matTr C := by
  rw [inner_T4]
  unfold Kt Kf matIp matTr
  rw [sum_fun4]
  simp only [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  simp [del]
  have hB10 : B 1 0 = B 0 1 := (hB 0 1).symm
  have hB20 : B 2 0 = B 0 2 := (hB 0 2).symm
  have hB21 : B 2 1 = B 1 2 := (hB 1 2).symm
  have hC10 : C 1 0 = C 0 1 := (hC 0 1).symm
  have hC20 : C 2 0 = C 0 2 := (hC 0 2).symm
  have hC21 : C 2 1 = C 1 2 := (hC 1 2).symm
  rw [hB10, hB20, hB21, hC10, hC20, hC21]
  ring

lemma inner_Rt_Kt (A B : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) :
    ⟪Rt A, Kt B⟫ = (1/3) * (matTr A * matIp A B + 2 * matIp (matSq A) B) := by
  rw [inner_T4]
  unfold Rt Rf Kt Kf matIp matTr matSq matMul
  rw [sum_fun4]
  simp only [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  simp [del]
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  have hB10 : B 1 0 = B 0 1 := (hB 0 1).symm
  have hB20 : B 2 0 = B 0 2 := (hB 0 2).symm
  have hB21 : B 2 1 = B 1 2 := (hB 1 2).symm
  rw [hA10, hA20, hA21, hB10, hB20, hB21]
  ring

lemma inner_Rt_Rt (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i) :
    ⟪Rt A, Rt A⟫ = (1/3) * (matIp A A)^2 + (2/3) * matTr (matSq (matSq A)) := by
  rw [inner_T4]
  unfold Rt Rf matIp matTr matSq matMul
  rw [sum_fun4]
  simp only [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  simp [del]
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  rw [hA10, hA20, hA21]
  ring

lemma matTr_matSq (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i) :
    matTr (matSq A) = matIp A A := by
  unfold matTr matSq matMul matIp
  simp only [Fin.sum_univ_three]
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  rw [hA10, hA20, hA21]

lemma matSq_symm (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i) :
    ∀ i j, matSq A i j = matSq A j i := by
  intro i j
  unfold matSq matMul
  apply Finset.sum_congr rfl
  intro k _
  rw [hA k j, hA i k]
  ring

lemma trace_four_traceless (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) :
    matTr (matSq (matSq A)) = (1/2) * (matIp A A)^2 := by
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [matTr, Fin.sum_univ_three] using htr
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  unfold matTr matSq matMul matIp
  simp only [Fin.sum_univ_three]
  rw [hA10, hA20, hA21]
  have hc : A 2 2 = -A 0 0 - A 1 1 := by linarith
  rw [hc]
  ring

-- ====== Point moments and T4 ======
def M2 (X : Points 8) : Fin 3 → Fin 3 → ℝ :=
  fun a b => ∑ i : Fin 8, X i a * X i b

def Smat (X : Points 8) : Fin 3 → Fin 3 → ℝ :=
  fun a b => M2 X a b - (8/3) * del a b

def T4 (X : Points 8) : T4Space :=
  WithLp.toLp 2 (fun a : T4Idx => ∑ i : Fin 8, vec4 (X i) a)

lemma unit_norm_sq (x : E) : ∑ i : Fin 3, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma sum_unit_norm_sq (X : Points 8) (hU : UnitPoints X) :
    ∑ i : Fin 8, ‖X i‖^2 = 8 := by
  have h : ∀ i : Fin 8, ‖X i‖^2 = (1:ℝ) := by
    intro i; rw [hU i]; norm_num
  simp [h]

lemma M2_symm (X : Points 8) : ∀ a b, M2 X a b = M2 X b a := by
  intro a b
  unfold M2
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma M2_trace (X : Points 8) (hU : UnitPoints X) : matTr (M2 X) = 8 := by
  unfold matTr M2
  rw [Finset.sum_comm]
  calc ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a
      = ∑ i : Fin 8, ∑ a : Fin 3, (X i a)^2 := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ i : Fin 8, ‖X i‖^2 := by
        apply Finset.sum_congr rfl; intro i _; rw [unit_norm_sq]
    _ = 8 := sum_unit_norm_sq X hU

lemma Smat_symm (X : Points 8) : ∀ a b, Smat X a b = Smat X b a := by
  intro a b
  unfold Smat
  rw [M2_symm X a b, del_symm a b]

lemma Smat_trace (X : Points 8) (hU : UnitPoints X) : matTr (Smat X) = 0 := by
  unfold matTr Smat
  have h : ∑ i : Fin 3, (M2 X i i - (8/3) * del i i) =
      (∑ i : Fin 3, M2 X i i) - (8/3) * (∑ i : Fin 3, del i i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [h]
  have hm : (∑ i : Fin 3, M2 X i i) = 8 := M2_trace X hU
  have hd : (∑ i : Fin 3, del i i) = 3 := by
    unfold del; simp only [Fin.sum_univ_three]; norm_num
  rw [hm, hd]; norm_num

lemma frameError_eq_matIp_S (X : Points 8) :
    frameError X = matIp (Smat X) (Smat X) := by
  unfold frameError matIp Smat M2
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold del
  by_cases h : a = b <;> simp [h] <;> ring

lemma tensorSq_eq_norm_T4 (X : Points 8) :
    tensorSq X 4 = ‖T4 X‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold tensorSq T4 vec4
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma inner_T4_eval (X : Points 8) (Z : T4Space) :
    ⟪T4 X, Z⟫ = ∑ i : Fin 8, eval4 Z (X i) := by
  rw [inner_T4]
  unfold T4 eval4
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

lemma eval4_Jt (x : E) : eval4 Jt x = ‖x‖^4 := by
  change eval4 (Kt del) x = ‖x‖^4
  rw [eval4_K]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, del i j * x i * x j = ∑ i : Fin 3, (x i)^2 := by
    unfold del
    simp only [Fin.sum_univ_three]
    norm_num
    ring
  rw [hsum, unit_norm_sq]
  ring

lemma inner_T4_J (X : Points 8) (hU : UnitPoints X) :
    ⟪T4 X, Jt⟫ = 8 := by
  rw [inner_T4_eval]
  have h : ∀ i : Fin 8, eval4 Jt (X i) = (1:ℝ) := by
    intro i; rw [eval4_Jt, hU i]; norm_num
  simp [h]

lemma inner_T4_Kt (X : Points 8) (hU : UnitPoints X) (B : Fin 3 → Fin 3 → ℝ) :
    ⟪T4 X, Kt B⟫ = matIp (M2 X) B := by
  rw [inner_T4_eval]
  have hev : ∀ i : Fin 8, eval4 (Kt B) (X i) =
      ∑ a : Fin 3, ∑ b : Fin 3, B a b * X i a * X i b := by
    intro i
    rw [eval4_K]
    have hsq : (∑ c : Fin 3, (X i c)^2) = 1 := by
      rw [unit_norm_sq, hU i]; norm_num
    rw [hsq, mul_one]
  simp_rw [hev]
  unfold matIp M2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma inner_qact (A : Fin 3 → Fin 3 → ℝ) (x : E) :
    ⟪x, qact A x⟫ = ∑ i : Fin 3, ∑ j : Fin 3, A i j * x i * x j := by
  unfold qact
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma inner_T4_Rt (X : Points 8) (A : Fin 3 → Fin 3 → ℝ) :
    ⟪T4 X, Rt A⟫ = quadEnergy X A := by
  rw [inner_T4_eval]
  unfold quadEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [eval4_R, inner_qact]


lemma norm_sq_add_orth (x y : T4Space) (h : ⟪x,y⟫ = 0) :
    ‖x + y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real, h]; ring

lemma norm_sq_add3_orth (a b : ℝ) (A B C : T4Space)
    (hAB : ⟪A,B⟫ = 0) (hAC : ⟪A,C⟫ = 0) (hBC : ⟪B,C⟫ = 0) :
    ‖A + a • B + b • C‖^2 = ‖A‖^2 + a^2*‖B‖^2 + b^2*‖C‖^2 := by
  have hA : ⟪A, a • B + b • C⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hAB, hAC]; ring
  have hBC' : ⟪a • B, b • C⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hBC]; ring
  have h1 : ‖A + (a • B + b • C)‖^2 = ‖A‖^2 + ‖a • B + b • C‖^2 := norm_sq_add_orth A _ hA
  have h2 : ‖a • B + b • C‖^2 = ‖a • B‖^2 + ‖b • C‖^2 := norm_sq_add_orth _ _ hBC'
  have h3 : ‖a • B‖^2 = a^2 * ‖B‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h4 : ‖b • C‖^2 = b^2 * ‖C‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [add_assoc, h1, h2, h3, h4]; ring

lemma norm_sq_lincomb (a b : ℝ) (R J K : T4Space) :
    ‖R - a • J - b • K‖^2 =
      ‖R‖^2 - 2*a*⟪R,J⟫ - 2*b*⟪R,K⟫ + a^2*‖J‖^2 + 2*a*b*⟪J,K⟫ + b^2*‖K‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [real_inner_comm J R, real_inner_comm K R, real_inner_comm J K]
  ring
-- ====== Pairings and decomposition ======
lemma matIp_comm (B C : Fin 3 → Fin 3 → ℝ) : matIp B C = matIp C B := by
  unfold matIp
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma matIp_del (B : Fin 3 → Fin 3 → ℝ) : matIp del B = matTr B := by
  unfold matIp matTr del
  simp only [Fin.sum_univ_three]
  norm_num

lemma inner_Jt_Jt : ⟪Jt, Jt⟫ = 5 := by
  change ⟪Kt del, Kt del⟫ = 5
  rw [inner_Kt del del del_symm del_symm, matIp_del_del, matTr_del]
  norm_num

lemma inner_Jt_Kt_of_traceless (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (htr : matTr B = 0) :
    ⟪Jt, Kt B⟫ = 0 := by
  change ⟪Kt del, Kt B⟫ = 0
  rw [inner_Kt del B del_symm hB, matIp_del, htr]
  ring

lemma inner_Kt_self_of_traceless (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (htr : matTr B = 0) :
    ⟪Kt B, Kt B⟫ = (7/6) * matIp B B := by
  rw [inner_Kt B B hB hB, htr]
  ring

lemma inner_Kt_J_of_traceless (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (htr : matTr B = 0) :
    ⟪Kt B, Jt⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_Jt_Kt_of_traceless B hB htr

lemma inner_Jt_Kt_S (X : Points 8) (hU : UnitPoints X) :
    ⟪Jt, Kt (Smat X)⟫ = 0 :=
  inner_Jt_Kt_of_traceless (Smat X) (Smat_symm X) (Smat_trace X hU)

lemma inner_Kt_S_J (X : Points 8) (hU : UnitPoints X) :
    ⟪Kt (Smat X), Jt⟫ = 0 :=
  inner_Kt_J_of_traceless (Smat X) (Smat_symm X) (Smat_trace X hU)

lemma matIp_M2_S (X : Points 8) (hU : UnitPoints X) :
    matIp (M2 X) (Smat X) = matIp (Smat X) (Smat X) := by
  have hM : M2 X = fun a b => Smat X a b + (8/3) * del a b := by
    funext a b; unfold Smat; ring
  rw [hM]
  have hsplit : matIp (fun a b => Smat X a b + (8/3) * del a b) (Smat X) =
      matIp (Smat X) (Smat X) + (8/3) * matIp del (Smat X) := by
    unfold matIp
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hsplit, matIp_del, Smat_trace X hU]
  ring

lemma inner_T4_Kt_S (X : Points 8) (hU : UnitPoints X) :
    ⟪T4 X, Kt (Smat X)⟫ = frameError X := by
  rw [inner_T4_Kt X hU, matIp_M2_S X hU, frameError_eq_matIp_S X]

lemma inner_T4_Kt_J (X : Points 8) (hU : UnitPoints X) :
    ⟪T4 X, Jt⟫ = 8 := inner_T4_J X hU

def M0 (X : Points 8) : T4Space :=
  T4 X - (8/5 : ℝ) • Jt - (6/7 : ℝ) • Kt (Smat X)

lemma inner_M0_J (X : Points 8) (hU : UnitPoints X) :
    ⟪M0 X, Jt⟫ = 0 := by
  unfold M0
  simp only [inner_sub_left, real_inner_smul_left]
  rw [inner_T4_J X hU, inner_Jt_Jt, inner_Kt_S_J X hU]
  norm_num

lemma inner_M0_KS (X : Points 8) (hU : UnitPoints X) :
    ⟪M0 X, Kt (Smat X)⟫ = 0 := by
  unfold M0
  simp only [inner_sub_left, real_inner_smul_left]
  rw [inner_T4_Kt_S X hU, inner_Jt_Kt_S X hU,
      inner_Kt_self_of_traceless (Smat X) (Smat_symm X) (Smat_trace X hU),
      frameError_eq_matIp_S X]
  ring

lemma norm_sq_T4_decomp (X : Points 8) (hU : UnitPoints X) :
    ‖T4 X‖^2 = 64/5 + (6/7) * frameError X + ‖M0 X‖^2 := by
  have hT : T4 X = M0 X + (8/5 : ℝ) • Jt + (6/7 : ℝ) • Kt (Smat X) := by
    unfold M0; abel
  have hJ : ⟪M0 X, Jt⟫ = 0 := inner_M0_J X hU
  have hK : ⟪M0 X, Kt (Smat X)⟫ = 0 := inner_M0_KS X hU
  have hJK : ⟪Jt, Kt (Smat X)⟫ = 0 :=
    inner_Jt_Kt_of_traceless (Smat X) (Smat_symm X) (Smat_trace X hU)
  have hnorm := norm_sq_add3_orth (8/5) (6/7) (M0 X) Jt (Kt (Smat X)) hJ hK hJK
  rw [hT, hnorm]
  rw [← real_inner_self_eq_norm_sq Jt,
      ← real_inner_self_eq_norm_sq (Kt (Smat X)),
      inner_Jt_Jt,
      inner_Kt_self_of_traceless (Smat X) (Smat_symm X) (Smat_trace X hU),
      frameError_eq_matIp_S X]
  ring

lemma moment_four_decomp (hM121 : M121) (X : Points 8) (hU : UnitPoints X) :
    moment X 4 = 12/5 + 3 * frameError X / 7 + ‖M0 X‖^2 / 2 := by
  have h121 := hM121 8 4 X hU
  have hsq := tensorSq_eq_norm_T4 X
  have hdec := norm_sq_T4_decomp X hU
  rw [hsq] at h121
  norm_num at h121
  rw [hdec] at h121
  linarith

lemma first_ineq (hM121 : M121) (X : Points 8) (hU : UnitPoints X) :
    12/5 + 3 * frameError X / 7 ≤ moment X 4 := by
  rw [moment_four_decomp hM121 X hU]
  have hnn : 0 ≤ ‖M0 X‖^2 / 2 := by positivity
  linarith

-- ====== Matrix linearity and Umat ======
lemma matIp_add_left (B C D : Fin 3 → Fin 3 → ℝ) :
    matIp (fun i j => B i j + C i j) D = matIp B D + matIp C D := by
  unfold matIp
  simp only [add_mul, Finset.sum_add_distrib]

lemma matIp_smul_left (r : ℝ) (B D : Fin 3 → Fin 3 → ℝ) :
    matIp (fun i j => r * B i j) D = r * matIp B D := by
  unfold matIp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma matIp_sub_left (B C D : Fin 3 → Fin 3 → ℝ) :
    matIp (fun i j => B i j - C i j) D = matIp B D - matIp C D := by
  unfold matIp
  simp only [sub_mul, Finset.sum_sub_distrib]

lemma matIp_add_right (B C D : Fin 3 → Fin 3 → ℝ) :
    matIp D (fun i j => B i j + C i j) = matIp D B + matIp D C := by
  rw [matIp_comm, matIp_add_left, matIp_comm D B, matIp_comm D C]

lemma matIp_smul_right (r : ℝ) (B D : Fin 3 → Fin 3 → ℝ) :
    matIp D (fun i j => r * B i j) = r * matIp D B := by
  rw [matIp_comm, matIp_smul_left, matIp_comm D B]

lemma matIp_sub_right (B C D : Fin 3 → Fin 3 → ℝ) :
    matIp D (fun i j => B i j - C i j) = matIp D B - matIp D C := by
  rw [matIp_comm, matIp_sub_left, matIp_comm B D, matIp_comm C D]

def Umat (A : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => matSq A i j - (1/3 : ℝ) * del i j

lemma Umat_symm (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i) :
    ∀ i j, Umat A i j = Umat A j i := by
  intro i j
  unfold Umat
  rw [matSq_symm A hA i j, del_symm i j]

lemma matTr_smul (r : ℝ) (B : Fin 3 → Fin 3 → ℝ) :
    matTr (fun i j => r * B i j) = r * matTr B := by
  unfold matTr
  rw [Finset.mul_sum]

lemma matTr_sub (B C : Fin 3 → Fin 3 → ℝ) :
    matTr (fun i j => B i j - C i j) = matTr B - matTr C := by
  unfold matTr
  rw [← Finset.sum_sub_distrib]

lemma Umat_trace (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i)
    (hn : matIp A A = 1) : matTr (Umat A) = 0 := by
  unfold Umat
  rw [matTr_sub, matTr_smul, matTr_del, matTr_matSq A hA, hn]
  norm_num

lemma matIp_A2_del (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i) :
    matIp (matSq A) del = matTr (matSq A) := by
  rw [matIp_comm]; exact matIp_del (matSq A)

lemma matIp_A2_A2 (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i) :
    matIp (matSq A) (matSq A) = matTr (matSq (matSq A)) := by
  rw [matIp_comm]
  exact (matTr_matSq (matSq A) (matSq_symm A hA)).symm

lemma trA4_eq_half (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    matTr (matSq (matSq A)) = 1/2 := by
  rw [trace_four_traceless A hA htr, hn]
  norm_num

lemma matIp_Umat_Umat (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) : matIp (Umat A) (Umat A) = 1/6 := by
  let c : ℝ := 1/3
  have hU : Umat A = fun i j => matSq A i j - c * del i j := rfl
  rw [hU]
  have h1 : matIp (fun i j => matSq A i j - c * del i j)
      (fun i j => matSq A i j - c * del i j) =
      matIp (matSq A) (matSq A) - c * matIp del (matSq A)
        - c * (matIp (matSq A) del - c * matIp del del) := by
    simp only [matIp_sub_left, matIp_smul_left, matIp_sub_right, matIp_smul_right]
  have hA2 : matIp (matSq A) (matSq A) = 1/2 := by
    rw [matIp_A2_A2 A hA, trA4_eq_half A hA htr hn]
  have hA2del : matIp (matSq A) del = 1 := by
    rw [matIp_A2_del A hA, matTr_matSq A hA, hn]
  have hdelA2 : matIp del (matSq A) = 1 := by
    rw [matIp_comm]; exact hA2del
  rw [h1, hA2, hA2del, hdelA2, matIp_del_del]
  norm_num [c]

lemma matIp_A2_Umat (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    matIp (matSq A) (Umat A) = 1/6 := by
  unfold Umat
  rw [matIp_sub_right, matIp_smul_right, matIp_A2_del A hA,
      matTr_matSq A hA, hn, matIp_A2_A2 A hA, trA4_eq_half A hA htr hn]
  norm_num

lemma sum_qact_norm_sq (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) :
    ∑ k : Fin 8, ‖qact A (X k)‖^2 = matIp (M2 X) (matSq A) := by
  have hterm : ∀ k : Fin 8, ‖qact A (X k)‖^2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by
    intro k
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl; intro i _
    change (∑ j : Fin 3, A i j * X k j)^2 =
      ∑ j : Fin 3, ∑ l : Fin 3, A i j * A i l * X k j * X k l
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    ring
  simp_rw [hterm]
  unfold matIp M2 matSq matMul
  calc ∑ k : Fin 8, ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l
      = ∑ i : Fin 3, ∑ k : Fin 8, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 8, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8, ∑ i : Fin 3,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, (∑ k : Fin 8, X k j * X k l) *
        (∑ i : Fin 3, A j i * A i l) := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [hA j i]
        ring

-- ====== frameContraction and Rt pairings ======
lemma matIp_S_A2 (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (Smat X) (matSq A) = matIp (M2 X) (matSq A) - 8/3 := by
  unfold Smat
  rw [matIp_sub_left, matIp_smul_left, matIp_comm del (matSq A), matIp_A2_del A hA,
      matTr_matSq A hA, hn]
  ring

lemma frameContraction_eq_matIp_S_A2 (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    frameContraction X A = matIp (Smat X) (matSq A) := by
  unfold frameContraction
  rw [sum_qact_norm_sq X A hA, matIp_S_A2 X A hA hn]

lemma matIp_S_Umat (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (Smat X) (Umat A) = frameContraction X A := by
  unfold Umat
  rw [matIp_sub_right, matIp_smul_right]
  have hSdel : matIp (Smat X) del = 0 := by
    rw [matIp_comm, matIp_del, Smat_trace X hU]
  rw [hSdel, frameContraction_eq_matIp_S_A2 X A hA hn]
  ring

lemma matIp_A2_S (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (matSq A) (Smat X) = frameContraction X A := by
  rw [matIp_comm, matIp_S_A2 X A hA hn, frameContraction_eq_matIp_S_A2 X A hA hn,
      matIp_S_A2 X A hA hn]

lemma inner_Rt_J (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Rt A, Jt⟫ = 2/3 := by
  have h := inner_Rt_Kt A del hA del_symm
  change ⟪Rt A, Kt del⟫ = 2/3
  rw [h]
  have hAdel : matIp A del = matTr A := by rw [matIp_comm, matIp_del]
  rw [hAdel, htr, matIp_A2_del A hA, matTr_matSq A hA, hn]
  norm_num

lemma inner_Rt_Umat (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Rt A, Kt (Umat A)⟫ = 1/9 := by
  rw [inner_Rt_Kt A (Umat A) hA (Umat_symm A hA), htr,
      matIp_A2_Umat A hA htr hn]
  norm_num

lemma inner_Rt_self (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Rt A, Rt A⟫ = 2/3 := by
  rw [inner_Rt_Rt A hA, hn, trA4_eq_half A hA htr hn]
  norm_num

lemma inner_Jt_Umat (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    ⟪Jt, Kt (Umat A)⟫ = 0 :=
  inner_Jt_Kt_of_traceless (Umat A) (Umat_symm A hA) (Umat_trace A hA hn)

lemma inner_Kt_Umat_self (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Kt (Umat A), Kt (Umat A)⟫ = 7/36 := by
  rw [inner_Kt_self_of_traceless (Umat A) (Umat_symm A hA) (Umat_trace A hA hn),
      matIp_Umat_Umat A hA htr hn]
  norm_num

def R0 (A : Fin 3 → Fin 3 → ℝ) : T4Space :=
  Rt A - (2/15 : ℝ) • Jt - (4/7 : ℝ) • Kt (Umat A)

lemma norm_sq_R0 (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ‖R0 A‖^2 = 18/35 := by
  unfold R0
  rw [norm_sq_lincomb (2/15) (4/7) (Rt A) Jt (Kt (Umat A)),
      ← real_inner_self_eq_norm_sq (Rt A),
      ← real_inner_self_eq_norm_sq Jt,
      ← real_inner_self_eq_norm_sq (Kt (Umat A)),
      inner_Rt_self A hA htr hn, inner_Rt_J A hA htr hn,
      inner_Rt_Umat A hA htr hn, inner_Jt_Jt,
      inner_Jt_Umat A hA hn, inner_Kt_Umat_self A hA htr hn]
  norm_num

-- ====== M0 with R ======
lemma inner_Jt_Rt (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Jt, Rt A⟫ = 2/3 := by
  rw [real_inner_comm]
  exact inner_Rt_J A hA htr hn

lemma inner_Rt_KS (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Rt A, Kt (Smat X)⟫ = (2/3) * frameContraction X A := by
  rw [inner_Rt_Kt A (Smat X) hA (Smat_symm X), htr,
      matIp_A2_S X A hA hn]
  ring

lemma inner_KS_Rt (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Kt (Smat X), Rt A⟫ = (2/3) * frameContraction X A := by
  rw [real_inner_comm]
  exact inner_Rt_KS X A hA htr hn

lemma matIp_M2_Umat (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    matIp (M2 X) (Umat A) = frameContraction X A := by
  have hM : M2 X = fun i j => Smat X i j + (8/3) * del i j := by
    funext a b; unfold Smat; ring
  rw [hM]
  have hlin : matIp (fun i j => Smat X i j + (8/3) * del i j) (Umat A) =
      matIp (Smat X) (Umat A) + (8/3) * matIp del (Umat A) := by
    rw [matIp_add_left, matIp_smul_left]
  rw [hlin, matIp_S_Umat X A hU hA hn, matIp_del, Umat_trace A hA hn]
  ring

lemma inner_T4_Umat (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪T4 X, Kt (Umat A)⟫ = frameContraction X A := by
  rw [inner_T4_Kt X hU (Umat A)]
  exact matIp_M2_Umat X A hU hA htr hn

lemma inner_KS_Umat (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪Kt (Smat X), Kt (Umat A)⟫ = (7/6) * frameContraction X A := by
  rw [inner_Kt (Smat X) (Umat A) (Smat_symm X) (Umat_symm A hA),
      matIp_S_Umat X A hU hA hn, Smat_trace X hU, Umat_trace A hA hn]
  ring

lemma inner_M0_Rt (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪M0 X, Rt A⟫ = quadEnergy X A - 16/15 - (4/7) * frameContraction X A := by
  unfold M0
  simp only [inner_sub_left, real_inner_smul_left]
  rw [inner_T4_Rt X A, inner_Jt_Rt A hA htr hn, inner_KS_Rt X A hA htr hn]
  ring

lemma inner_M0_Umat (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪M0 X, Kt (Umat A)⟫ = 0 := by
  unfold M0
  simp only [inner_sub_left, real_inner_smul_left]
  rw [inner_T4_Umat X A hU hA htr hn, inner_Jt_Umat A hA hn,
      inner_KS_Umat X A hU hA htr hn]
  ring

lemma inner_M0_R0 (X : Points 8) (A : Fin 3 → Fin 3 → ℝ)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    ⟪M0 X, R0 A⟫ = quadEnergy X A - 16/15 - (4/7) * frameContraction X A := by
  unfold R0
  simp only [inner_sub_right, real_inner_smul_right]
  rw [inner_M0_Rt X A hU hA htr hn, inner_M0_J X hU, inner_M0_Umat X A hU hA htr hn]
  ring

lemma second_ineq (hM121 : M121) (X : Points 8) (hX : Configuration X)
    (A : Fin 3 → Fin 3 → ℝ) (hAff : affineForm8 X A) :
    12/5 + 3 * frameError X / 7 +
      35/36 * (16/15 + (4/7) * frameContraction X A - quadEnergy X A)^2 ≤ moment X 4 := by
  have hU : UnitPoints X := hX.2
  have hsymA : ∀ i j, A i j = A j i := hAff.1.1
  have htrA : matTr A = 0 := hAff.1.2
  have hnA : matIp A A = 1 := by
    rw [← hAff.2.1]
    unfold matIp
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  let u : ℝ := 16/15 + (4/7) * frameContraction X A - quadEnergy X A
  have hM0R0 : ⟪M0 X, R0 A⟫ = -u := by
    rw [inner_M0_R0 X A hU hsymA htrA hnA]
    unfold u; ring
  have hR0 : ‖R0 A‖^2 = 18/35 := norm_sq_R0 A hsymA htrA hnA
  have hcau : |⟪M0 X, R0 A⟫| ≤ ‖M0 X‖ * ‖R0 A‖ := abs_real_inner_le_norm _ _
  have hsq1 : ⟪M0 X, R0 A⟫^2 ≤ (‖M0 X‖ * ‖R0 A‖)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcau 2
  have hsq2 : ⟪M0 X, R0 A⟫^2 ≤ ‖M0 X‖^2 * (18/35) := by
    rw [mul_pow, hR0] at hsq1
    exact hsq1
  have hu2 : u^2 = ⟪M0 X, R0 A⟫^2 := by
    rw [hM0R0]; ring
  have hbound : (35/36) * u^2 ≤ ‖M0 X‖^2 / 2 := by
    rw [hu2]
    nlinarith [hsq2]
  rw [moment_four_decomp hM121 X hU]
  change 12/5 + 3 * frameError X / 7 + (35/36) * u^2 ≤
    12/5 + 3 * frameError X / 7 + ‖M0 X‖^2 / 2
  linarith [hbound]

theorem verifiedM418 (hM121 : M121) : M418 := by
  intro X hX
  refine ⟨first_ineq hM121 X hX.2, fun A hA => second_ineq hM121 X hX A hA⟩

end
end Sphere.Proofs
