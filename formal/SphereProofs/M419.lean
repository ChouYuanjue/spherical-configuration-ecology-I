import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace M419Work

def del (i j : Fin 3) : ℝ := if i = j then (1 : ℝ) else 0

def matIp (B C : Form3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, B i j * C i j
def matTr (B : Form3) : ℝ := ∑ i : Fin 3, B i i
def matMul (B C : Form3) : Form3 := fun i j => ∑ k : Fin 3, B i k * C k j
def matSq (B : Form3) : Form3 := matMul B B
def M2 (X : Points 8) : Form3 := fun a b => ∑ i : Fin 8, X i a * X i b
def Smat (X : Points 8) : Form3 := fun a b => M2 X a b - (8/3 : ℝ) * del a b
def Umat (A : Form3) : Form3 := fun i j => matSq A i j - (1/3 : ℝ) * del i j

lemma del_symm : ∀ i j : Fin 3, del i j = del j i := by
  intro i j
  unfold del
  by_cases h : i = j <;> simp [h, eq_comm]

lemma matIp_comm (B C : Form3) : matIp B C = matIp C B := by
  unfold matIp
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma matIp_add_left (B C D : Form3) :
    matIp (fun i j => B i j + C i j) D = matIp B D + matIp C D := by
  unfold matIp
  simp only [add_mul, Finset.sum_add_distrib]

lemma matIp_smul_left (r : ℝ) (B D : Form3) :
    matIp (fun i j => r * B i j) D = r * matIp B D := by
  unfold matIp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma matIp_sub_left (B C D : Form3) :
    matIp (fun i j => B i j - C i j) D = matIp B D - matIp C D := by
  unfold matIp
  simp only [sub_mul, Finset.sum_sub_distrib]

lemma matIp_add_right (B C D : Form3) :
    matIp D (fun i j => B i j + C i j) = matIp D B + matIp D C := by
  rw [matIp_comm, matIp_add_left, matIp_comm D B, matIp_comm D C]

lemma matIp_smul_right (r : ℝ) (B D : Form3) :
    matIp D (fun i j => r * B i j) = r * matIp D B := by
  rw [matIp_comm, matIp_smul_left, matIp_comm B D]

lemma matIp_sub_right (B C D : Form3) :
    matIp D (fun i j => B i j - C i j) = matIp D B - matIp D C := by
  rw [matIp_comm, matIp_sub_left, matIp_comm B D, matIp_comm C D]

lemma matIp_del_del : matIp del del = 3 := by
  unfold matIp del
  simp only [Fin.sum_univ_three]
  norm_num

lemma matTr_del : matTr del = 3 := by
  unfold matTr del
  simp only [Fin.sum_univ_three]
  norm_num

lemma matIp_del (B : Form3) : matIp del B = matTr B := by
  unfold matIp matTr del
  simp only [Fin.sum_univ_three]
  norm_num

lemma matTr_smul (r : ℝ) (B : Form3) : matTr (fun i j => r * B i j) = r * matTr B := by
  unfold matTr
  rw [Finset.mul_sum]

lemma matTr_sub (B C : Form3) : matTr (fun i j => B i j - C i j) = matTr B - matTr C := by
  unfold matTr
  rw [← Finset.sum_sub_distrib]

lemma unit_norm_sq (x : E) : ∑ i : Fin 3, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma sum_unit_norm_sq (X : Points 8) (hU : UnitPoints X) :
    ∑ i : Fin 8, ‖X i‖^2 = 8 := by
  have h : ∀ i : Fin 8, ‖X i‖^2 = (1 : ℝ) := by
    intro i
    rw [hU i]
    norm_num
  simp [h]

lemma M2_trace (X : Points 8) (hU : UnitPoints X) : matTr (M2 X) = 8 := by
  unfold matTr M2
  rw [Finset.sum_comm]
  calc ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a
      = ∑ i : Fin 8, ∑ a : Fin 3, (X i a)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ i : Fin 8, ‖X i‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [unit_norm_sq]
    _ = 8 := sum_unit_norm_sq X hU

lemma Smat_trace (X : Points 8) (hU : UnitPoints X) : matTr (Smat X) = 0 := by
  unfold matTr Smat
  have h : ∑ i : Fin 3, (M2 X i i - (8/3) * del i i) =
      (∑ i : Fin 3, M2 X i i) - (8/3) * (∑ i : Fin 3, del i i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [h]
  have hm : (∑ i : Fin 3, M2 X i i) = 8 := M2_trace X hU
  have hd : (∑ i : Fin 3, del i i) = 3 := by
    unfold del
    simp only [Fin.sum_univ_three]
    norm_num
  rw [hm, hd]
  norm_num

lemma frameError_eq_matIp_S (X : Points 8) :
    frameError X = matIp (Smat X) (Smat X) := by
  unfold frameError matIp Smat M2
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold del
  by_cases h : a = b <;> simp [h] <;> ring

lemma matTr_matSq (A : Form3) (hA : ∀ i j, A i j = A j i) :
    matTr (matSq A) = matIp A A := by
  unfold matTr matSq matMul matIp
  simp only [Fin.sum_univ_three]
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  rw [hA10, hA20, hA21]

lemma matSq_symm (A : Form3) (hA : ∀ i j, A i j = A j i) :
    ∀ i j, matSq A i j = matSq A j i := by
  intro i j
  unfold matSq matMul
  apply Finset.sum_congr rfl
  intro k _
  rw [hA k j, hA i k]
  ring

lemma trace_four_traceless (A : Form3)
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

lemma Umat_trace (A : Form3) (hA : ∀ i j, A i j = A j i)
    (hn : matIp A A = 1) : matTr (Umat A) = 0 := by
  unfold Umat
  rw [matTr_sub, matTr_smul, matTr_del, matTr_matSq A hA, hn]
  norm_num

lemma matIp_A2_del (A : Form3) (_hA : ∀ i j, A i j = A j i) :
    matIp (matSq A) del = matTr (matSq A) := by
  rw [matIp_comm]
  exact matIp_del (matSq A)

lemma matIp_A2_A2 (A : Form3) (hA : ∀ i j, A i j = A j i) :
    matIp (matSq A) (matSq A) = matTr (matSq (matSq A)) := by
  rw [matIp_comm]
  exact (matTr_matSq (matSq A) (matSq_symm A hA)).symm

lemma trA4_eq_half (A : Form3) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    matTr (matSq (matSq A)) = 1/2 := by
  rw [trace_four_traceless A hA htr, hn]
  norm_num

lemma matIp_Umat_Umat (A : Form3) (hA : ∀ i j, A i j = A j i)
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
    rw [matIp_comm]
    exact hA2del
  rw [h1, hA2, hA2del, hdelA2, matIp_del_del]
  norm_num [c]

lemma sum_qact_norm_sq (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) :
    ∑ k : Fin 8, ‖qact A (X k)‖^2 = matIp (M2 X) (matSq A) := by
  have hterm : ∀ k : Fin 8, ‖qact A (X k)‖^2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by
    intro k
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j : Fin 3, A i j * X k j)^2 =
      ∑ j : Fin 3, ∑ l : Fin 3, A i j * A i l * X k j * X k l
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [hterm]
  unfold matIp M2 matSq matMul
  calc ∑ k : Fin 8, ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l
      = ∑ i : Fin 3, ∑ k : Fin 8, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 8, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8, ∑ i : Fin 3,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, (∑ k : Fin 8, X k j * X k l) *
        (∑ i : Fin 3, A j i * A i l) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hA j i]
        ring

lemma matIp_S_A2 (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (Smat X) (matSq A) = matIp (M2 X) (matSq A) - 8/3 := by
  unfold Smat
  rw [matIp_sub_left, matIp_smul_left, matIp_comm del (matSq A), matIp_A2_del A hA,
      matTr_matSq A hA, hn]
  ring

lemma frameContraction_eq_matIp_S_A2 (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    frameContraction X A = matIp (Smat X) (matSq A) := by
  unfold frameContraction
  rw [sum_qact_norm_sq X A hA, matIp_S_A2 X A hA hn]

lemma matIp_S_Umat (X : Points 8) (A : Form3)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (Smat X) (Umat A) = frameContraction X A := by
  unfold Umat
  rw [matIp_sub_right, matIp_smul_right]
  have hSdel : matIp (Smat X) del = 0 := by
    rw [matIp_comm, matIp_del, Smat_trace X hU]
  rw [hSdel, frameContraction_eq_matIp_S_A2 X A hA hn]
  ring

lemma frameContraction_lower_bound (X : Points 8) (hU : UnitPoints X) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    -(Real.sqrt (frameError X) / Real.sqrt 6) ≤ frameContraction X A := by
  have hprod : matIp (Smat X) (Umat A) =
      ∑ p : Fin 3 × Fin 3, Smat X p.1 p.2 * Umat A p.1 p.2 := by
    unfold matIp
    rw [Fintype.sum_prod_type]
  have hSp : (∑ p : Fin 3 × Fin 3, (Smat X p.1 p.2)^2) = frameError X := by
    rw [frameError_eq_matIp_S]
    unfold matIp
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hUp : (∑ p : Fin 3 × Fin 3, (Umat A p.1 p.2)^2) = 1/6 := by
    have h := matIp_Umat_Umat A hA htr hn
    unfold matIp at h
    rw [Fintype.sum_prod_type]
    simpa [sq] using h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p : Fin 3 × Fin 3 => Smat X p.1 p.2)
    (fun p : Fin 3 × Fin 3 => Umat A p.1 p.2)
  have hCeq := matIp_S_Umat X A hU hA hn
  have hCsum : frameContraction X A =
      ∑ p : Fin 3 × Fin 3, Smat X p.1 p.2 * Umat A p.1 p.2 := by
    rw [← hCeq, hprod]
  rw [hSp, hUp] at hcs
  have hC2 : (frameContraction X A)^2 ≤ frameError X * (1/6) := by
    rw [hCsum]
    exact hcs
  have hfE : 0 ≤ frameError X := by
    rw [frameError_eq_matIp_S]
    unfold matIp
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  let t : ℝ := Real.sqrt (frameError X) / Real.sqrt 6
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_sq : t^2 = frameError X / 6 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt hfE, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hC2t : (frameContraction X A)^2 ≤ t^2 := by
    rw [ht_sq]
    nlinarith [hC2]
  exact (abs_le_of_sq_le_sq' hC2t ht_nonneg).1

end M419Work

open M419Work

theorem verifiedM419 (hM417 : M417) (hM418 : M418) : M419 := by
  intro X hX hlam
  dsimp only
  intro hframeA
  have hU : UnitPoints X := hX.2
  obtain ⟨A, hAff, hquad⟩ := hM417 X hX hlam
  have hAsym : ∀ i j, A i j = A j i := hAff.1.1
  have htr : matTr A = 0 := hAff.1.2
  have hAnorm : matIp A A = 1 := by
    have h := hAff.2.1
    unfold matIp
    simpa [sq] using h
  have hcontr := frameContraction_lower_bound X hU A hAsym htr hAnorm
  let g : ℝ := Real.sqrt (frameError X)
  let a : ℝ := frameA g
  let lam : ℝ := lambdaLow X
  let z : ℝ := (mixedBound X)^2 / lam
  let B : ℝ := 16/15 + (4/7) * frameContraction X A - quadEnergy X A
  have hg_nonneg : 0 ≤ g := by
    dsimp [g]
    positivity
  have hg_sq : g^2 = frameError X := by
    dsimp [g]
    exact Real.sq_sqrt (by
      rw [frameError_eq_matIp_S]
      unfold matIp
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  have hB : a - z ≤ B := by
    have hcontr4 : (4/7) * (-(Real.sqrt (frameError X) / Real.sqrt 6)) ≤
        (4/7) * frameContraction X A :=
      mul_le_mul_of_nonneg_left hcontr (by norm_num)
    have hcoef : (4/7) * (-(Real.sqrt (frameError X) / Real.sqrt 6)) =
        -4 * Real.sqrt (frameError X) / (7 * Real.sqrt 6) := by ring
    have hCterm : -4 * Real.sqrt (frameError X) / (7 * Real.sqrt 6) ≤
        (4/7) * frameContraction X A := by
      rw [← hcoef]
      exact hcontr4
    have hsum : (16/15 + (-4 * Real.sqrt (frameError X) / (7 * Real.sqrt 6) -
        frameError X / 8 - mixedBound X ^ 2 / lambdaLow X)) ≤
        16/15 + (4/7) * frameContraction X A - quadEnergy X A := by
      linarith [hCterm, hquad]
    dsimp [B, a, z, lam, frameA]
    rw [hg_sq]
    dsimp [g]
    convert hsum using 1
    ring
  have h418 := (hM418 X hX).2 A hAff
  have hmom : 12/5 + 3 * frameError X / 7 + (35/36) * B^2 ≤ moment X 4 := by
    simpa [B] using h418
  have hdiff : frameW g - moment X 4 ≤ (35/36) * (a^2 - B^2) := by
    dsimp [a]
    rw [frameW, hg_sq]
    nlinarith [hmom]
  have htangent : a^2 - B^2 ≤ 2 * a * z := by
    have hsq : 0 ≤ (B - a)^2 := sq_nonneg _
    have ha_nonneg : 0 ≤ 2 * a := by
      dsimp [a]
      nlinarith [hframeA]
    have hmul : 2 * a * (a - z) ≤ 2 * a * B :=
      mul_le_mul_of_nonneg_left hB ha_nonneg
    nlinarith [hsq, hmul]
  have hstep : (35/36) * (a^2 - B^2) ≤ (35/36) * (2 * a * z) :=
    mul_le_mul_of_nonneg_left htangent (by norm_num)
  have hfinaleq : (35/36) * (2 * a * z) =
      35 * frameA g / (18 * lambdaLow X) * (mixedBound X)^2 := by
    dsimp [a, z, lam]
    field_simp [ne_of_gt hlam]
    ring
  calc
    frameW g - moment X 4 ≤ (35/36) * (a^2 - B^2) := hdiff
    _ ≤ (35/36) * (2 * a * z) := hstep
    _ = 35 * frameA g / (18 * lambdaLow X) * (mixedBound X)^2 := hfinaleq

end
end Sphere.Proofs
