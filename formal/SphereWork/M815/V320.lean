import SphereTasks.Part3

namespace Sphere.Work.M815.Proofs320
open Sphere.Tasks
open Sphere
open scoped RealInnerProductSpace BigOperators

namespace M320Aux
noncomputable section

private noncomputable def refA : ℝ := (1 + Real.sqrt 14) / 6
private noncomputable def refB : ℝ := (2 * refA - 1) / 4
private noncomputable def refM : ℝ := Real.sqrt (7 / 12)
private noncomputable def refR : ℝ := Real.sqrt (1 - refA ^ 2)
private noncomputable def refZ : ℝ := Real.sqrt (1 - refB ^ 2 - refM ^ 2)

private lemma sqrt14_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
private lemma sqrt14_nonneg : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
private lemma sqrt14_lt_four : Real.sqrt 14 < 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma sqrt14_gt_three : (3 : ℝ) < Real.sqrt 14 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt14_gt_three_half : (7 / 2 : ℝ) < Real.sqrt 14 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma refA_sq : refA ^ 2 = (15 + 2 * Real.sqrt 14) / 36 := by
  dsimp [refA]
  field_simp
  nlinarith [sqrt14_sq]

private lemma refB_eq : refB = (Real.sqrt 14 - 2) / 12 := by
  dsimp [refB, refA]
  field_simp
  ring

private lemma refB_sq : refB ^ 2 = (9 - 2 * Real.sqrt 14) / 72 := by
  rw [refB_eq]
  field_simp
  nlinarith [sqrt14_sq]

private lemma refA_sq_le_one : refA ^ 2 ≤ 1 := by
  rw [refA_sq]
  nlinarith [sqrt14_lt_four]

private lemma refR_sq : refR ^ 2 = 1 - refA ^ 2 := by
  dsimp [refR]
  exact Real.sq_sqrt (by linarith [refA_sq_le_one])

private lemma refR_sq' : refR ^ 2 = (21 - 2 * Real.sqrt 14) / 36 := by
  rw [refR_sq, refA_sq]; ring

private lemma refM_sq : refM ^ 2 = 7 / 12 := by
  dsimp [refM]
  exact Real.sq_sqrt (by norm_num)

private lemma refZ_arg_nonneg : 0 ≤ 1 - refB ^ 2 - refM ^ 2 := by
  rw [refB_sq, refM_sq]
  nlinarith [sqrt14_lt_four, sqrt14_nonneg]

private lemma refZ_sq : refZ ^ 2 = 1 - refB ^ 2 - refM ^ 2 := by
  dsimp [refZ]
  exact Real.sq_sqrt refZ_arg_nonneg

private lemma refZ_sq' : refZ ^ 2 = (21 + 2 * Real.sqrt 14) / 72 := by
  rw [refZ_sq, refB_sq, refM_sq]; ring

private lemma refR_nonneg : 0 ≤ refR := Real.sqrt_nonneg _
private lemma refZ_nonneg : 0 ≤ refZ := Real.sqrt_nonneg _
private lemma refM_nonneg : 0 ≤ refM := Real.sqrt_nonneg _
private lemma refM_pos : 0 < refM := Real.sqrt_pos.mpr (by norm_num)

private lemma refA_pos : 0 < refA := by
  dsimp [refA]; positivity
private lemma refB_pos : 0 < refB := by
  rw [refB_eq]; nlinarith [sqrt14_gt_three]
private lemma refB_lt_one : refB < 1 := by
  rw [refB_eq]; nlinarith [sqrt14_lt_four]

private lemma refR_pos : 0 < refR := by
  apply Real.sqrt_pos.mpr
  rw [show 1 - refA ^ 2 = (21 - 2 * Real.sqrt 14) / 36 by rw [refA_sq]; ring]
  nlinarith [sqrt14_lt_four]

private lemma refZ_pos : 0 < refZ := by
  apply Real.sqrt_pos.mpr
  rw [show 1 - refB ^ 2 - refM ^ 2 = (21 + 2 * Real.sqrt 14) / 72 by rw [refB_sq, refM_sq]; ring]
  nlinarith [sqrt14_nonneg]

private lemma refRZ : refR * refZ = Real.sqrt 770 / 72 := by
  have h770 : Real.sqrt 770 ^ 2 = 770 := Real.sq_sqrt (by norm_num)
  apply (sq_eq_sq₀ (mul_nonneg refR_nonneg refZ_nonneg) (by positivity)).mp
  rw [mul_pow, refR_sq', refZ_sq']
  field_simp
  nlinarith [h770, sqrt14_sq]

private lemma refAB : refA * refB = (12 - Real.sqrt 14) / 72 := by
  rw [refB_eq]
  dsimp [refA]
  field_simp
  nlinarith [sqrt14_sq]

private lemma refPt0 : reference7 0 = xyz 1 0 0 := by simp [Sphere.reference7]
private lemma refPt1 : reference7 1 = xyz (-refA) 0 refR := by
  simp [Sphere.reference7, refA, refR]
private lemma refPt2 : reference7 2 = xyz (-refA) 0 (-refR) := by
  simp [Sphere.reference7, refA, refR]
private lemma refPt3 : reference7 3 = xyz refB refM refZ := by
  simp [Sphere.reference7, refA, refB, refM, refZ]
private lemma refPt4 : reference7 4 = xyz refB refM (-refZ) := by
  simp [Sphere.reference7, refA, refB, refM, refZ]
private lemma refPt5 : reference7 5 = xyz refB (-refM) refZ := by
  simp [Sphere.reference7, refA, refB, refM, refZ]
private lemma refPt6 : reference7 6 = xyz refB (-refM) (-refZ) := by
  simp [Sphere.reference7, refA, refB, refM, refZ]

private lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

private lemma norm_xyz_of_sq (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖xyz x y z‖ = 1 := by
  have hsq : ‖xyz x y z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    nlinarith
  nlinarith [norm_nonneg (xyz x y z)]

private lemma ref_norm (i : Fin 7) : ‖reference7 i‖ = 1 := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [refPt0]; apply norm_xyz_of_sq; norm_num
  · rw [refPt1]; apply norm_xyz_of_sq; nlinarith [refR_sq]
  · rw [refPt2]; apply norm_xyz_of_sq; nlinarith [refR_sq]
  · rw [refPt3]; apply norm_xyz_of_sq; nlinarith [refZ_sq]
  · rw [refPt4]; apply norm_xyz_of_sq; nlinarith [refZ_sq]
  · rw [refPt5]; apply norm_xyz_of_sq; nlinarith [refZ_sq]
  · rw [refPt6]; apply norm_xyz_of_sq; nlinarith [refZ_sq]

private lemma xyz_coords {x y z u v w : ℝ} (h : xyz x y z = xyz u v w) :
    x = u ∧ y = v ∧ z = w := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [xyz] using congrArg (fun p : E => p 0) h
  · simpa [xyz] using congrArg (fun p : E => p 1) h
  · simpa [xyz] using congrArg (fun p : E => p 2) h

private lemma ref_injective : Function.Injective reference7 := by
  intro i j h
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6] at h
  all_goals try rfl
  all_goals
    exfalso
    obtain ⟨h0, h1, h2⟩ := xyz_coords h
    nlinarith [refA_pos, refB_pos, refB_lt_one, refM_pos, refR_pos, refZ_pos]

private lemma ref_config : Configuration reference7 :=
  ⟨ref_injective, ref_norm⟩

private lemma ref_centered : (∑ i : Fin 7, reference7 i) = 0 := by
  ext k
  rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [Finset.sum_apply, Fin.sum_univ_seven,
      refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6] <;>
    simp [xyz]
  all_goals (dsimp [refB]; ring)

private lemma ref_second (a b : Fin 3) :
    (∑ i : Fin 7, reference7 i a * reference7 i b) =
      if a = b then (7 : ℝ) / 3 else 0 := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_seven, refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6] <;>
    simp [xyz]
  all_goals try ring
  · rw [refA_sq, refB_sq]; ring
  · rw [refM_sq]; norm_num
  · rw [refR_sq', refZ_sq']; ring

private lemma ref_design2 : IsDesign2 reference7 :=
  ⟨ref_centered, ref_second⟩

private noncomputable def valA : ℝ := -(1 + Real.sqrt 14) / 6
private noncomputable def valB : ℝ := (Real.sqrt 14 - 2) / 12
private noncomputable def valC : ℝ := (2 * Real.sqrt 14 - 3) / 18
private noncomputable def valD : ℝ := (15 - 2 * Real.sqrt 14) / 36
private noncomputable def valE : ℝ := (Real.sqrt 14 - 12 - Real.sqrt 770) / 72
private noncomputable def valF : ℝ := (-27 - 2 * Real.sqrt 14) / 36
private noncomputable def valQ : ℝ := (Real.sqrt 14 + Real.sqrt 770 - 12) / 72

private lemma valA_eq : valA = -refA := by
  dsimp [valA, refA]; ring

private lemma valB_eq : valB = refB := by
  rw [refB_eq]; dsimp [valB]

private lemma valC_eq : valC = 2 * refA ^ 2 - 1 := by
  rw [valC, refA_sq]; ring

private lemma valD_eq : valD = 2 * (refB ^ 2 + refM ^ 2) - 1 := by
  rw [valD, refB_sq, refM_sq]; ring

private lemma valF_eq : valF = 2 * refB ^ 2 - 1 := by
  rw [valF, refB_sq]; ring

private lemma neg_refAB : -refA * refB = (Real.sqrt 14 - 12) / 72 := by
  rw [show -refA * refB = -(refA * refB) by ring, refAB]; ring

private lemma valQ_eq : valQ = -refA * refB + refR * refZ := by
  rw [valQ, neg_refAB, refRZ]; ring

private lemma valE_eq : valE = -refA * refB - refR * refZ := by
  rw [valE, neg_refAB, refRZ]; ring

private lemma inner_01 : ⟪reference7 0, reference7 1⟫ = valA := by
  rw [refPt0, refPt1, inner_xyz, valA_eq]; ring
private lemma inner_02 : ⟪reference7 0, reference7 2⟫ = valA := by
  rw [refPt0, refPt2, inner_xyz, valA_eq]; ring
private lemma inner_03 : ⟪reference7 0, reference7 3⟫ = valB := by
  rw [refPt0, refPt3, inner_xyz, valB_eq]; ring
private lemma inner_04 : ⟪reference7 0, reference7 4⟫ = valB := by
  rw [refPt0, refPt4, inner_xyz, valB_eq]; ring
private lemma inner_05 : ⟪reference7 0, reference7 5⟫ = valB := by
  rw [refPt0, refPt5, inner_xyz, valB_eq]; ring
private lemma inner_06 : ⟪reference7 0, reference7 6⟫ = valB := by
  rw [refPt0, refPt6, inner_xyz, valB_eq]; ring
private lemma inner_12 : ⟪reference7 1, reference7 2⟫ = valC := by
  rw [refPt1, refPt2, inner_xyz, valC_eq]; ring_nf; rw [refR_sq]; ring
private lemma inner_13 : ⟪reference7 1, reference7 3⟫ = valQ := by
  rw [refPt1, refPt3, inner_xyz, valQ_eq]; ring
private lemma inner_14 : ⟪reference7 1, reference7 4⟫ = valE := by
  rw [refPt1, refPt4, inner_xyz, valE_eq]; ring
private lemma inner_15 : ⟪reference7 1, reference7 5⟫ = valQ := by
  rw [refPt1, refPt5, inner_xyz, valQ_eq]; ring
private lemma inner_16 : ⟪reference7 1, reference7 6⟫ = valE := by
  rw [refPt1, refPt6, inner_xyz, valE_eq]; ring
private lemma inner_23 : ⟪reference7 2, reference7 3⟫ = valE := by
  rw [refPt2, refPt3, inner_xyz, valE_eq]; ring
private lemma inner_24 : ⟪reference7 2, reference7 4⟫ = valQ := by
  rw [refPt2, refPt4, inner_xyz, valQ_eq]; ring
private lemma inner_25 : ⟪reference7 2, reference7 5⟫ = valE := by
  rw [refPt2, refPt5, inner_xyz, valE_eq]; ring
private lemma inner_26 : ⟪reference7 2, reference7 6⟫ = valQ := by
  rw [refPt2, refPt6, inner_xyz, valQ_eq]; ring
private lemma inner_34 : ⟪reference7 3, reference7 4⟫ = valD := by
  rw [refPt3, refPt4, inner_xyz, valD_eq]; ring_nf; rw [refZ_sq]; ring
private lemma inner_35 : ⟪reference7 3, reference7 5⟫ = -(1 / 6) := by
  rw [refPt3, refPt5, inner_xyz]; ring_nf; rw [refZ_sq, refM_sq]; ring
private lemma inner_36 : ⟪reference7 3, reference7 6⟫ = valF := by
  rw [refPt3, refPt6, inner_xyz, valF_eq]; ring_nf; rw [refZ_sq]; ring
private lemma inner_45 : ⟪reference7 4, reference7 5⟫ = valF := by
  rw [refPt4, refPt5, inner_xyz, valF_eq]; ring_nf; rw [refZ_sq]; ring
private lemma inner_46 : ⟪reference7 4, reference7 6⟫ = -(1 / 6) := by
  rw [refPt4, refPt6, inner_xyz]; ring_nf; rw [refZ_sq, refM_sq]; ring
private lemma inner_56 : ⟪reference7 5, reference7 6⟫ = valD := by
  rw [refPt5, refPt6, inner_xyz, valD_eq]; ring_nf; rw [refZ_sq]; ring

private lemma sqrt770_sq : Real.sqrt 770 ^ 2 = 770 := Real.sq_sqrt (by norm_num)
private lemma sqrt770_nonneg : 0 ≤ Real.sqrt 770 := Real.sqrt_nonneg 770
private lemma sqrt770_pos : 0 < Real.sqrt 770 := Real.sqrt_pos.mpr (by norm_num)

private lemma lt_sqrt770_13sqrt14 : Real.sqrt 770 < 13 * Real.sqrt 14 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), sqrt770_sq]
  nlinarith [sqrt14_sq]

private lemma sqrt14_lt_sqrt770 : Real.sqrt 14 < Real.sqrt 770 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), sqrt14_sq, sqrt770_sq]
  norm_num

private lemma lt_sqrt770_7sqrt14 : 7 * Real.sqrt 14 < Real.sqrt 770 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), sqrt770_sq]
  nlinarith [sqrt14_sq]

private lemma valF_lt_valA : valF < valA := by
  dsimp [valF, valA]; nlinarith [sqrt14_lt_four]

private lemma valA_lt_valE : valA < valE := by
  dsimp [valA, valE]; nlinarith [lt_sqrt770_13sqrt14]

private lemma valE_lt_neg_sixth : valE < -(1 / 6) := by
  dsimp [valE]; nlinarith [sqrt14_lt_sqrt770]

private lemma neg_sixth_lt_valB : -(1 / 6) < valB := by
  dsimp [valB]; nlinarith [sqrt14_gt_three]

private lemma valB_lt_valD : valB < valD := by
  dsimp [valB, valD]; nlinarith [sqrt14_lt_four]

private lemma valD_lt_valC : valD < valC := by
  dsimp [valD, valC]; nlinarith [sqrt14_gt_three_half]

private lemma valC_lt_valQ : valC < valQ := by
  dsimp [valC, valQ]; nlinarith [lt_sqrt770_7sqrt14]

private lemma valF_lt_valQ : valF < valQ :=
  valF_lt_valA.trans (valA_lt_valE.trans (valE_lt_neg_sixth.trans
    (neg_sixth_lt_valB.trans (valB_lt_valD.trans (valD_lt_valC.trans valC_lt_valQ)))))

private lemma qRef_eq_valQ : qRef = valQ := by
  dsimp [qRef, dGram]
  exact inner_13

private lemma upper_cases (i j : Fin 7) (hij : i < j) :
    (i = 0 ∧ j = 1) ∨
    (i = 0 ∧ j = 2) ∨
    (i = 0 ∧ j = 3) ∨
    (i = 0 ∧ j = 4) ∨
    (i = 0 ∧ j = 5) ∨
    (i = 0 ∧ j = 6) ∨
    (i = 1 ∧ j = 2) ∨
    (i = 1 ∧ j = 3) ∨
    (i = 1 ∧ j = 4) ∨
    (i = 1 ∧ j = 5) ∨
    (i = 1 ∧ j = 6) ∨
    (i = 2 ∧ j = 3) ∨
    (i = 2 ∧ j = 4) ∨
    (i = 2 ∧ j = 5) ∨
    (i = 2 ∧ j = 6) ∨
    (i = 3 ∧ j = 4) ∨
    (i = 3 ∧ j = 5) ∨
    (i = 3 ∧ j = 6) ∨
    (i = 4 ∧ j = 5) ∨
    (i = 4 ∧ j = 6) ∨
    (i = 5 ∧ j = 6) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

@[simp] private lemma ne_valF_valA : (valF) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valF_valE : (valF) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valF_negSixth : (valF) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valF_valB : (valF) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valF_valD : (valF) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valF_valC : (valF) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valF_valQ : (valF) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_valF : (valA) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_valE : (valA) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_negSixth : (valA) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_valB : (valA) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_valD : (valA) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_valC : (valA) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valA_valQ : (valA) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_valF : (valE) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_valA : (valE) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_negSixth : (valE) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_valB : (valE) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_valD : (valE) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_valC : (valE) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valE_valQ : (valE) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valF : (-(1 / 6)) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valA : (-(1 / 6)) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valE : (-(1 / 6)) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valB : (-(1 / 6)) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valD : (-(1 / 6)) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valC : (-(1 / 6)) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_negSixth_valQ : (-(1 / 6)) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_valF : (valB) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_valA : (valB) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_valE : (valB) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_negSixth : (valB) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_valD : (valB) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_valC : (valB) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valB_valQ : (valB) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_valF : (valD) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_valA : (valD) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_valE : (valD) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_negSixth : (valD) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_valB : (valD) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_valC : (valD) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valD_valQ : (valD) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_valF : (valC) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_valA : (valC) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_valE : (valC) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_negSixth : (valC) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_valB : (valC) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_valD : (valC) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valC_valQ : (valC) ≠ (valQ) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_valF : (valQ) ≠ (valF) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_valA : (valQ) ≠ (valA) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_valE : (valQ) ≠ (valE) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_negSixth : (valQ) ≠ (-(1 / 6)) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_valB : (valQ) ≠ (valB) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_valD : (valQ) ≠ (valD) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]
@[simp] private lemma ne_valQ_valC : (valQ) ≠ (valC) := by
  intro h
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB, valB_lt_valD, valD_lt_valC, valC_lt_valQ]

@[simp] private lemma ne_neg_inv_six_valF : (-(6⁻¹ : ℝ)) ≠ (valF) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valF h
@[simp] private lemma ne_valF_neg_inv_six : (valF) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valF_negSixth h
@[simp] private lemma ne_neg_inv_six_valA : (-(6⁻¹ : ℝ)) ≠ (valA) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valA h
@[simp] private lemma ne_valA_neg_inv_six : (valA) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valA_negSixth h
@[simp] private lemma ne_neg_inv_six_valE : (-(6⁻¹ : ℝ)) ≠ (valE) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valE h
@[simp] private lemma ne_valE_neg_inv_six : (valE) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valE_negSixth h
@[simp] private lemma ne_neg_inv_six_valB : (-(6⁻¹ : ℝ)) ≠ (valB) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valB h
@[simp] private lemma ne_valB_neg_inv_six : (valB) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valB_negSixth h
@[simp] private lemma ne_neg_inv_six_valD : (-(6⁻¹ : ℝ)) ≠ (valD) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valD h
@[simp] private lemma ne_valD_neg_inv_six : (valD) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valD_negSixth h
@[simp] private lemma ne_neg_inv_six_valC : (-(6⁻¹ : ℝ)) ≠ (valC) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valC h
@[simp] private lemma ne_valC_neg_inv_six : (valC) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valC_negSixth h
@[simp] private lemma ne_neg_inv_six_valQ : (-(6⁻¹ : ℝ)) ≠ (valQ) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_negSixth_valQ h
@[simp] private lemma ne_valQ_neg_inv_six : (valQ) ≠ (-(6⁻¹ : ℝ)) := by
  intro h
  have h' : -(6⁻¹ : ℝ) = -(1 / 6) := by norm_num
  rw [h'] at h
  exact ne_valQ_negSixth h


private lemma rat_lower_sq :
    (((1968158202362319 : ℝ) / 62500000000000) ^ 2 - 756) ^ 2 <
      56 * ((1968158202362319 : ℝ) / 62500000000000) ^ 2 := by norm_num

private lemma rat_upper_sq :
    (((246019775295291 : ℝ) / 7812500000000) ^ 2 - 756) ^ 2 >
      56 * ((246019775295291 : ℝ) / 7812500000000) ^ 2 := by norm_num

private lemma qRef_bounds :
    0.270701822747182 < qRef ∧ qRef < 0.270701822747184 := by
  rw [qRef_eq_valQ]
  dsimp [valQ]
  constructor
  · let L : ℝ := 1968158202362319 / 62500000000000
    have hLpos : 0 < L := by norm_num [L]
    have hLdef : L = 12 + 72 * (0.270701822747182 : ℝ) := by norm_num [L]
    have hnum_pos : 0 < L ^ 2 - 756 := by norm_num [L]
    have hfrac_nonneg : 0 ≤ (L ^ 2 - 756) / (2 * L) := by positivity
    have hs_gt : (L ^ 2 - 756) / (2 * L) < Real.sqrt 14 := by
      rw [← sq_lt_sq₀ hfrac_nonneg sqrt14_nonneg, div_pow, sqrt14_sq]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * L) ^ 2)]
      have hrat : (L ^ 2 - 756) ^ 2 < 56 * L ^ 2 := by simpa [L] using rat_lower_sq
      nlinarith [hrat]
    have hmul : L ^ 2 - 756 < 2 * L * Real.sqrt 14 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hs_gt
      linarith
    have hw_sq : (L - Real.sqrt 14) ^ 2 < Real.sqrt 770 ^ 2 := by
      nlinarith [sqrt14_sq, sqrt770_sq, hmul]
    have hw_nonneg : 0 ≤ L - Real.sqrt 14 := by
      nlinarith [hLpos, sqrt14_lt_four]
    have hw_lt : L - Real.sqrt 14 < Real.sqrt 770 :=
      (sq_lt_sq₀ hw_nonneg sqrt770_nonneg).mp hw_sq
    have hL_lt : L < Real.sqrt 14 + Real.sqrt 770 := by linarith
    have htarget : (0.270701822747182 : ℝ) = (L - 12) / 72 := by norm_num [L]
    rw [htarget]
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 72)).mpr (by linarith)
  · let U : ℝ := 246019775295291 / 7812500000000
    have hUpos : 0 < U := by norm_num [U]
    have hUdef : U = 12 + 72 * (0.270701822747184 : ℝ) := by norm_num [U]
    have hnum_pos : 0 < U ^ 2 - 756 := by norm_num [U]
    have hfrac_nonneg : 0 ≤ (U ^ 2 - 756) / (2 * U) := by positivity
    have hs_lt : Real.sqrt 14 < (U ^ 2 - 756) / (2 * U) := by
      rw [← sq_lt_sq₀ sqrt14_nonneg hfrac_nonneg, div_pow, sqrt14_sq]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 * U) ^ 2)]
      have hrat : (U ^ 2 - 756) ^ 2 > 56 * U ^ 2 := by simpa [U] using rat_upper_sq
      nlinarith [hrat]
    have hmul : 2 * U * Real.sqrt 14 < U ^ 2 - 756 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * U)).mp hs_lt
      linarith
    have hw_sq : Real.sqrt 770 ^ 2 < (U - Real.sqrt 14) ^ 2 := by
      nlinarith [sqrt14_sq, sqrt770_sq, hmul]
    have hw_nonneg : 0 ≤ U - Real.sqrt 14 := by
      nlinarith [hUpos, sqrt14_lt_four]
    have hw_lt : Real.sqrt 770 < U - Real.sqrt 14 :=
      (sq_lt_sq₀ sqrt770_nonneg hw_nonneg).mp hw_sq
    have hU_lt : Real.sqrt 14 + Real.sqrt 770 < U := by linarith
    have htarget : (0.270701822747184 : ℝ) = (U - 12) / 72 := by norm_num [U]
    rw [htarget]
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 72)).mpr (by linarith)


private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private noncomputable def cycLM : E →ₗ[ℝ] E where
  toFun p := xyz (p 1) (p 2) (p 0)
  map_add' p q := by ext k; fin_cases k <;> simp [xyz]
  map_smul' r p := by ext k; fin_cases k <;> simp [xyz]

private lemma cycLM_norm (p : E) : ‖cycLM p‖ = ‖p‖ := by
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hsq : ‖cycLM p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hp]
    dsimp [cycLM]
    rw [inner_xyz, inner_xyz]
    ring
  nlinarith [norm_nonneg (cycLM p), norm_nonneg p]

private noncomputable def cycO : O :=
  (LinearIsometry.mk cycLM cycLM_norm).toLinearIsometryEquiv rfl

private lemma cycO_apply (p : E) : cycO p = xyz (p 1) (p 2) (p 0) := rfl

private noncomputable def Y : Points 7 := fun i => cycO (reference7 i)

private lemma Y0 : Y 0 = xyz 0 0 1 := by
  dsimp [Y]; rw [refPt0, cycO_apply]; simp [xyz]
private lemma Y1 : Y 1 = xyz 0 refR (-refA) := by
  dsimp [Y]; rw [refPt1, cycO_apply]; simp [xyz]
private lemma Y2 : Y 2 = xyz 0 (-refR) (-refA) := by
  dsimp [Y]; rw [refPt2, cycO_apply]; simp [xyz]
private lemma Y3 : Y 3 = xyz refM refZ refB := by
  dsimp [Y]; rw [refPt3, cycO_apply]; simp [xyz]
private lemma Y4 : Y 4 = xyz refM (-refZ) refB := by
  dsimp [Y]; rw [refPt4, cycO_apply]; simp [xyz]
private lemma Y5 : Y 5 = xyz (-refM) refZ refB := by
  dsimp [Y]; rw [refPt5, cycO_apply]; simp [xyz]
private lemma Y6 : Y 6 = xyz (-refM) (-refZ) refB := by
  dsimp [Y]; rw [refPt6, cycO_apply]; simp [xyz]

private lemma inner_Y (i j : Fin 7) : ⟪Y i, Y j⟫ = ⟪reference7 i, reference7 j⟫ := by
  dsimp [Y]
  exact cycO.inner_map_map _ _

private lemma Y_norm (i : Fin 7) : ‖Y i‖ = 1 := by
  dsimp [Y]
  rw [cycO.norm_map]
  exact ref_norm i

private lemma inner_Y_self (i : Fin 7) : ⟪Y i, Y i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, Y_norm i]
  norm_num

@[simp] private lemma inner_ref_self (i : Fin 7) : ⟪reference7 i, reference7 i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, ref_norm i]
  norm_num

private noncomputable def diagFun (e d : ℝ) : E → E :=
  fun p => xyz (e * p 0) (d * p 1) (p 2)

private noncomputable def diagLM (e d : ℝ) : E →ₗ[ℝ] E where
  toFun := diagFun e d
  map_add' p q := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

private lemma diagLM_norm (e d : ℝ) (he : Sign e) (hd : Sign d) (p : E) :
    ‖diagLM e d p‖ = ‖p‖ := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hsq : ‖diagLM e d p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hp]
    dsimp [diagLM, diagFun]
    rw [inner_xyz, inner_xyz]
    calc
      (e * p 0) * (e * p 0) + (d * p 1) * (d * p 1) + p 2 * p 2 =
          e ^ 2 * p 0 ^ 2 + d ^ 2 * p 1 ^ 2 + p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [he2, hd2]; ring
  nlinarith [norm_nonneg (diagLM e d p), norm_nonneg p]

private noncomputable def diagO (e d : ℝ) (he : Sign e) (hd : Sign d) : O :=
  (LinearIsometry.mk (diagLM e d) (diagLM_norm e d he hd)).toLinearIsometryEquiv rfl

private lemma diagO_coe (e d : ℝ) (he : Sign e) (hd : Sign d) :
    (diagO e d he hd : E → E) = diagFun e d := rfl


private def perm11 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
private def perm1m : Fin 7 → Fin 7 := ![0, 2, 1, 4, 3, 6, 5]
private def permm1 : Fin 7 → Fin 7 := ![0, 1, 2, 5, 6, 3, 4]
private def perm_mm : Fin 7 → Fin 7 := ![0, 2, 1, 6, 5, 4, 3]

private lemma diag_11_Y (i : Fin 7) :
    diagFun (1) (1) (Y i) = Y (perm11 i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, perm11, Y0, Y1, Y2, Y3, Y4, Y5, Y6, xyz]

private lemma diag_1m_Y (i : Fin 7) :
    diagFun (1) (-1) (Y i) = Y (perm1m i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, perm1m, Y0, Y1, Y2, Y3, Y4, Y5, Y6, xyz]

private lemma diag_m1_Y (i : Fin 7) :
    diagFun (-1) (1) (Y i) = Y (permm1 i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, permm1, Y0, Y1, Y2, Y3, Y4, Y5, Y6, xyz]

private lemma diag_mm_Y (i : Fin 7) :
    diagFun (-1) (-1) (Y i) = Y (perm_mm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [diagFun, perm_mm, Y0, Y1, Y2, Y3, Y4, Y5, Y6, xyz]

private lemma diag_preserves_Y (e d : ℝ) (he : Sign e) (hd : Sign d) :
    Preserves Y (diagFun e d) := by
  have hsub : diagFun e d '' Set.range Y ⊆ Set.range Y := by
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [diag_11_Y i]
      exact ⟨perm11 i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [diag_1m_Y i]
      exact ⟨perm1m i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [diag_m1_Y i]
      exact ⟨permm1 i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [diag_mm_Y i]
      exact ⟨perm_mm i, rfl⟩
  have hge : (Set.range Y).ncard ≤ (diagFun e d '' Set.range Y).ncard := by
    rw [← diagO_coe e d he hd]
    rw [Set.ncard_image_of_injective _ (diagO e d he hd).injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range Y)


private lemma sqrt770_lt_28 : Real.sqrt 770 < 28 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma valQ_lt_one : valQ < 1 := by
  dsimp [valQ]
  nlinarith [sqrt14_lt_four, sqrt770_lt_28]

@[simp] private lemma one_ne_valA : (1 : ℝ) ≠ valA := by
  dsimp [valA]; nlinarith [sqrt14_nonneg]
@[simp] private lemma valA_ne_one : valA ≠ 1 := one_ne_valA.symm
@[simp] private lemma one_ne_valB : (1 : ℝ) ≠ valB := by
  dsimp [valB]; nlinarith [sqrt14_lt_four]
@[simp] private lemma valB_ne_one : valB ≠ 1 := one_ne_valB.symm
@[simp] private lemma one_ne_valQ : (1 : ℝ) ≠ valQ := by
  intro h; exact (ne_of_lt valQ_lt_one) h.symm
@[simp] private lemma valQ_ne_one : valQ ≠ 1 := one_ne_valQ.symm

private lemma inner_10 : ⟪reference7 1, reference7 0⟫ = valA := by
  rw [real_inner_comm]; exact inner_01
private lemma inner_20 : ⟪reference7 2, reference7 0⟫ = valA := by
  rw [real_inner_comm]; exact inner_02
private lemma inner_30 : ⟪reference7 3, reference7 0⟫ = valB := by
  rw [real_inner_comm]; exact inner_03
private lemma inner_40 : ⟪reference7 4, reference7 0⟫ = valB := by
  rw [real_inner_comm]; exact inner_04
private lemma inner_50 : ⟪reference7 5, reference7 0⟫ = valB := by
  rw [real_inner_comm]; exact inner_05
private lemma inner_60 : ⟪reference7 6, reference7 0⟫ = valB := by
  rw [real_inner_comm]; exact inner_06
private lemma inner_31 : ⟪reference7 3, reference7 1⟫ = valQ := by
  rw [real_inner_comm]; exact inner_13
private lemma inner_32 : ⟪reference7 3, reference7 2⟫ = valE := by
  rw [real_inner_comm]; exact inner_23
private lemma inner_41 : ⟪reference7 4, reference7 1⟫ = valE := by
  rw [real_inner_comm]; exact inner_14
private lemma inner_42 : ⟪reference7 4, reference7 2⟫ = valQ := by
  rw [real_inner_comm]; exact inner_24
private lemma inner_51 : ⟪reference7 5, reference7 1⟫ = valQ := by
  rw [real_inner_comm]; exact inner_15
private lemma inner_52 : ⟪reference7 5, reference7 2⟫ = valE := by
  rw [real_inner_comm]; exact inner_25
private lemma inner_61 : ⟪reference7 6, reference7 1⟫ = valE := by
  rw [real_inner_comm]; exact inner_16
private lemma inner_62 : ⟪reference7 6, reference7 2⟫ = valQ := by
  rw [real_inner_comm]; exact inner_26


private lemma eq_diagFun_of_actions (U : O) (e d : ℝ) (he : Sign e) (hd : Sign d)
    (hU0 : U (Y 0) = Y 0)
    (hU1 : U (Y 1) = xyz 0 (d * refR) (-refA))
    (hU3 : U (Y 3) = xyz (e * refM) (d * refZ) refB) :
    (U : E → E) = diagFun e d := by
  have hUe3 : U (xyz 0 0 1) = xyz 0 0 1 := by
    rw [← Y0]; exact hU0
  have hR_e2 : Y 1 + refA • Y 0 = refR • xyz 0 1 0 := by
    rw [Y1, Y0]; ext k; fin_cases k <;> simp [xyz] <;> ring
  have hU_R_e2 : refR • U (xyz 0 1 0) = refR • xyz 0 d 0 := by
    calc
      refR • U (xyz 0 1 0) = U (refR • xyz 0 1 0) := by rw [map_smul]
      _ = U (Y 1 + refA • Y 0) := by rw [hR_e2]
      _ = U (Y 1) + refA • U (Y 0) := by rw [map_add, map_smul]
      _ = xyz 0 (d * refR) 0 := by
        rw [hU1, hU0, Y0]
        ext k; fin_cases k <;> simp [xyz] <;> ring
      _ = refR • xyz 0 d 0 := by
        ext k; fin_cases k <;> simp [xyz] <;> ring
  have hUe2 : U (xyz 0 1 0) = xyz 0 d 0 := by
    have hsub : refR • (U (xyz 0 1 0) - xyz 0 d 0) = 0 := by
      rw [smul_sub, hU_R_e2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left refR_pos.ne')
  have hM_e1 : Y 3 - refZ • xyz 0 1 0 - refB • xyz 0 0 1 =
      refM • xyz 1 0 0 := by
    rw [Y3]; ext k; fin_cases k <;> simp [xyz] <;> ring
  have hU_M_e1 : refM • U (xyz 1 0 0) = refM • xyz e 0 0 := by
    calc
      refM • U (xyz 1 0 0) = U (refM • xyz 1 0 0) := by rw [map_smul]
      _ = U (Y 3 - refZ • xyz 0 1 0 - refB • xyz 0 0 1) := by rw [hM_e1]
      _ = U (Y 3) - refZ • U (xyz 0 1 0) - refB • U (xyz 0 0 1) := by
        rw [map_sub, map_sub, map_smul, map_smul]
      _ = xyz (e * refM) 0 0 := by
        rw [hU3, hUe2, hUe3]
        ext k; fin_cases k <;> simp [xyz] <;> ring
      _ = refM • xyz e 0 0 := by
        ext k; fin_cases k <;> simp [xyz] <;> ring
  have hUe1 : U (xyz 1 0 0) = xyz e 0 0 := by
    have hsub : refM • (U (xyz 1 0 0) - xyz e 0 0) = 0 := by
      rw [smul_sub, hU_M_e1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left refM_pos.ne')
  funext p
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hdecomp : xyz (p 0) (p 1) (p 2) =
      p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [hp, hdecomp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hUe1, hUe2, hUe3]
  ext k
  fin_cases k <;> simp [diagFun, xyz] <;> ring

private lemma Y_neighbor_valQ (k : Fin 7) (hk : k ≠ 0) :
    ∃ l : Fin 7, l ≠ k ∧ ⟪Y k, Y l⟫ = valQ := by
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hk
  · exact ⟨3, by decide, by rw [inner_Y, inner_13]⟩
  · exact ⟨4, by decide, by rw [inner_Y, inner_24]⟩
  · exact ⟨1, by decide, by rw [inner_Y, inner_31]⟩
  · exact ⟨2, by decide, by rw [inner_Y, inner_42]⟩
  · exact ⟨1, by decide, by rw [inner_Y, inner_51]⟩
  · exact ⟨2, by decide, by rw [inner_Y, inner_62]⟩

private lemma Y0_inner_ne_valQ (j : Fin 7) (hj : j ≠ 0) :
    ⟪Y 0, Y j⟫ ≠ valQ := by
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_Y, inner_01, inner_02, inner_03, inner_04, inner_05, inner_06] at hj ⊢

private lemma mem_C2v_iff (g : E → E) :
    g ∈ C2v ↔ ∃ e d : ℝ, Sign e ∧ Sign d ∧ g = diagFun e d := by
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    rcases fin2_cases j with rfl | rfl
    · refine ⟨1, s, Or.inl rfl, hs, ?_⟩
      funext p
      ext k
      fin_cases k <;> simp [turn, diagFun, xyz]
    · refine ⟨-1, -s, Or.inr rfl, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> simp [Sign]
      · funext p
        ext k
        fin_cases k <;> simp [turn, diagFun, xyz, Real.cos_pi, Real.sin_pi]
  · rintro ⟨e, d, he, hd, rfl⟩
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl
    · refine ⟨0, 1, Or.inl rfl, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]
    · refine ⟨0, -1, Or.inr rfl, ?_⟩
      funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]
    · refine ⟨1, -1, Or.inr rfl, ?_⟩
      funext p; ext k; fin_cases k <;>
        simp [turn, diagFun, xyz, Real.cos_pi, Real.sin_pi]
    · refine ⟨1, 1, Or.inl rfl, ?_⟩
      funext p; ext k; fin_cases k <;>
        simp [turn, diagFun, xyz, Real.cos_pi, Real.sin_pi]

private lemma ref_maxLe : MaxLe reference7 valQ := by
  intro i j hij
  rcases upper_cases i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [inner_01, inner_02, inner_03, inner_04, inner_05, inner_06,
    inner_12, inner_13, inner_14, inner_15, inner_16,
    inner_23, inner_24, inner_25, inner_26,
    inner_34, inner_35, inner_36, inner_45, inner_46, inner_56] <;>
  linarith [valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB,
    valB_lt_valD, valD_lt_valC, valC_lt_valQ]

private lemma ref_maxEq : MaxEq reference7 qRef := by
  refine ⟨?_, ?_⟩
  · simpa [qRef_eq_valQ] using ref_maxLe
  · refine ⟨1, 3, by decide, ?_⟩
    exact qRef_eq_valQ.trans inner_13.symm

private lemma range_activeRef :
    Set.range activeRef = ({(1, 3), (1, 5), (2, 4), (2, 6)} : Set (Fin 7 × Fin 7)) := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [activeRef]
  · intro hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [activeRef]⟩
    · exact ⟨1, by simp [activeRef]⟩
    · exact ⟨2, by simp [activeRef]⟩
    · exact ⟨3, by simp [activeRef]⟩

private lemma ref_active_iff (i j : Fin 7) (hij : i < j) :
    dGram reference7 i j = qRef ↔ (i, j) ∈ Set.range activeRef := by
  rcases upper_cases i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp [dGram, inner_01, inner_02, inner_03, inner_04, inner_05, inner_06,
    inner_12, inner_13, inner_14, inner_15, inner_16,
    inner_23, inner_24, inner_25, inner_26,
    inner_34, inner_35, inner_36, inner_45, inner_46, inner_56,
    range_activeRef, qRef_eq_valQ, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma innerValues_ref_eq :
    InnerValues reference7 =
      ({valQ, valC, valD, valB, -(1 / 6), valE, valA, valF} : Set ℝ) := by
  ext t
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    rcases upper_cases i j hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [inner_01, inner_02, inner_03, inner_04, inner_05, inner_06,
      inner_12, inner_13, inner_14, inner_15, inner_16,
      inner_23, inner_24, inner_25, inner_26,
      inner_34, inner_35, inner_36, inner_45, inner_46, inner_56,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 3, by decide, inner_13.symm⟩
    · exact ⟨1, 2, by decide, inner_12.symm⟩
    · exact ⟨3, 4, by decide, inner_34.symm⟩
    · exact ⟨0, 3, by decide, inner_03.symm⟩
    · exact ⟨3, 5, by decide, inner_35.symm⟩
    · exact ⟨1, 4, by decide, inner_14.symm⟩
    · exact ⟨0, 1, by decide, inner_01.symm⟩
    · exact ⟨3, 6, by decide, inner_36.symm⟩

private lemma innerValues_ref_ncard : (InnerValues reference7).ncard = 8 := by
  rw [innerValues_ref_eq]
  rw [show ({valQ, valC, valD, valB, -(1 / 6), valE, valA, valF} : Set ℝ) =
      insert valQ (insert valC (insert valD (insert valB
        (insert (-(1 / 6)) (insert valE (insert valA {valF})))))) by rfl]
  repeat rw [Set.ncard_insert_of_notMem]
  all_goals simp [Set.ncard_singleton]




private lemma fullGroup_Y : FullGroup Y = C2v := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    rw [mem_C2v_iff]
    have hmem (i : Fin 7) : U (Y i) ∈ Set.range Y := by
      rw [← hpres]
      exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
    have hU0 : U (Y 0) = Y 0 := by
      obtain ⟨k, hk⟩ := hmem 0
      by_contra hfix
      have hk0 : k ≠ 0 := by
        intro h
        apply hfix
        rw [← hk, h]
      obtain ⟨l, hlk, hkl⟩ := Y_neighbor_valQ k hk0
      have hmeml : Y l ∈ U '' Set.range Y := by
        rw [hpres]
        exact ⟨l, rfl⟩
      obtain ⟨z, hzrange, hz⟩ := hmeml
      obtain ⟨j, rfl⟩ := hzrange
      have hinner : ⟪Y 0, Y j⟫ = valQ := by
        calc
          ⟪Y 0, Y j⟫ = ⟪U (Y 0), U (Y j)⟫ := (U.inner_map_map _ _).symm
          _ = ⟪Y k, Y l⟫ := by rw [← hk, hz]
          _ = valQ := hkl
      by_cases hj0 : j = 0
      · subst hj0
        rw [inner_Y_self] at hinner
        exact one_ne_valQ hinner
      · exact Y0_inner_ne_valQ j hj0 hinner
    obtain ⟨k1, hk1⟩ := hmem 1
    have hk1_cases : k1 = 1 ∨ k1 = 2 := by
      have hinner : ⟪Y k1, Y 0⟫ = valA := by
        calc
          ⟪Y k1, Y 0⟫ = ⟪U (Y 1), U (Y 0)⟫ := by rw [← hk1, hU0]
          _ = ⟪Y 1, Y 0⟫ := U.inner_map_map _ _
          _ = ⟪reference7 1, reference7 0⟫ := inner_Y 1 0
          _ = valA := inner_10
      rcases fin7_cases k1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [inner_Y, inner_Y_self, Y_norm, inner_01, inner_02, inner_03, inner_04,
          inner_05, inner_06, inner_10, inner_20, inner_30, inner_40, inner_50,
          inner_60] at hinner ⊢
    obtain ⟨k3, hk3⟩ := hmem 3
    have hk3_cases : k3 = 3 ∨ k3 = 4 ∨ k3 = 5 ∨ k3 = 6 := by
      have hinner : ⟪Y k3, Y 0⟫ = valB := by
        calc
          ⟪Y k3, Y 0⟫ = ⟪U (Y 3), U (Y 0)⟫ := by rw [← hk3, hU0]
          _ = ⟪Y 3, Y 0⟫ := U.inner_map_map _ _
          _ = ⟪reference7 3, reference7 0⟫ := inner_Y 3 0
          _ = valB := inner_30
      rcases fin7_cases k3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [inner_Y, inner_Y_self, Y_norm, inner_01, inner_02, inner_03, inner_04,
          inner_05, inner_06, inner_10, inner_20, inner_30, inner_40, inner_50,
          inner_60] at hinner ⊢
    have hk3_det : (k1 = 1 ∧ (k3 = 3 ∨ k3 = 5)) ∨
        (k1 = 2 ∧ (k3 = 4 ∨ k3 = 6)) := by
      have hinner : ⟪Y k3, Y k1⟫ = valQ := by
        calc
          ⟪Y k3, Y k1⟫ = ⟪U (Y 3), U (Y 1)⟫ := by rw [← hk3, ← hk1]
          _ = ⟪Y 3, Y 1⟫ := U.inner_map_map _ _
          _ = ⟪reference7 3, reference7 1⟫ := inner_Y 3 1
          _ = valQ := inner_31
      rcases hk1_cases with rfl | rfl <;>
        rcases hk3_cases with rfl | rfl | rfl | rfl <;>
        simp [inner_Y, inner_31, inner_32, inner_41, inner_42, inner_51,
          inner_52, inner_61, inner_62] at hinner ⊢
    rcases hk3_det with ⟨rfl, hk3or⟩ | ⟨rfl, hk3or⟩
    · rcases hk3or with rfl | rfl
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl,
          eq_diagFun_of_actions U 1 1 (Or.inl rfl) (Or.inl rfl) hU0
            (by simpa [Y1] using hk1.symm)
            (by simpa [Y3] using hk3.symm)⟩
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl,
          eq_diagFun_of_actions U (-1) 1 (Or.inr rfl) (Or.inl rfl) hU0
            (by simpa [Y1] using hk1.symm)
            (by simpa [Y5] using hk3.symm)⟩
    · rcases hk3or with rfl | rfl
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl,
          eq_diagFun_of_actions U 1 (-1) (Or.inl rfl) (Or.inr rfl) hU0
            (by simpa [Y2] using hk1.symm)
            (by simpa [Y4] using hk3.symm)⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl,
          eq_diagFun_of_actions U (-1) (-1) (Or.inr rfl) (Or.inr rfl) hU0
            (by simpa [Y2] using hk1.symm)
            (by simpa [Y6] using hk3.symm)⟩
  · intro hg
    rw [mem_C2v_iff] at hg
    rcases hg with ⟨e, d, he, hd, rfl⟩
    exact ⟨⟨diagO e d he hd, diagO_coe e d he hd⟩, diag_preserves_Y e d he hd⟩

private noncomputable def flipFun (s h : ℝ) : E → E :=
  fun p => xyz (p 0) (s * p 1) (h * p 2)

private noncomputable def flipLM (s h : ℝ) : E →ₗ[ℝ] E where
  toFun := flipFun s h
  map_add' p q := by ext k; fin_cases k <;> simp [flipFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [flipFun, xyz] <;> ring

private lemma flipLM_norm (s h : ℝ) (hs : Sign s) (hh : Sign h) (p : E) :
    ‖flipLM s h p‖ = ‖p‖ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hh2 : h ^ 2 = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hsq : ‖flipLM s h p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hp]
    dsimp [flipLM, flipFun]
    rw [inner_xyz, inner_xyz]
    calc
      p 0 * p 0 + (s * p 1) * (s * p 1) + (h * p 2) * (h * p 2) =
          p 0 ^ 2 + s ^ 2 * p 1 ^ 2 + h ^ 2 * p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [hs2, hh2]; ring
  nlinarith [norm_nonneg (flipLM s h p), norm_nonneg p]

private noncomputable def flipO (s h : ℝ) (hs : Sign s) (hh : Sign h) : O :=
  (LinearIsometry.mk (flipLM s h) (flipLM_norm s h hs hh)).toLinearIsometryEquiv rfl

private lemma flipO_coe (s h : ℝ) (hs : Sign s) (hh : Sign h) :
    (flipO s h hs hh : E → E) = flipFun s h := rfl

private lemma flip_11_X (i : Fin 7) :
    flipFun (1) (1) (reference7 i) = reference7 (perm11 i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [flipFun, perm11, refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6, xyz]

private lemma flip_1m_X (i : Fin 7) :
    flipFun (1) (-1) (reference7 i) = reference7 (perm1m i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [flipFun, perm1m, refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6, xyz]

private lemma flip_m1_X (i : Fin 7) :
    flipFun (-1) (1) (reference7 i) = reference7 (permm1 i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [flipFun, permm1, refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6, xyz]

private lemma flip_mm_X (i : Fin 7) :
    flipFun (-1) (-1) (reference7 i) = reference7 (perm_mm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [flipFun, perm_mm, refPt0, refPt1, refPt2, refPt3, refPt4, refPt5, refPt6, xyz]

private lemma flip_preserves_X (s h : ℝ) (hs : Sign s) (hh : Sign h) :
    Preserves reference7 (flipFun s h) := by
  have hsub : flipFun s h '' Set.range reference7 ⊆ Set.range reference7 := by
    rcases hs with rfl | rfl <;> rcases hh with rfl | rfl
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [flip_11_X i]
      exact ⟨perm11 i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [flip_1m_X i]
      exact ⟨perm1m i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [flip_m1_X i]
      exact ⟨permm1 i, rfl⟩
    · rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [flip_mm_X i]
      exact ⟨perm_mm i, rfl⟩
  have hge : (Set.range reference7).ncard ≤
      (flipFun s h '' Set.range reference7).ncard := by
    rw [← flipO_coe s h hs hh]
    rw [Set.ncard_image_of_injective _ (flipO s h hs hh).injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range reference7)

private lemma eq_flipFun_of_actions (U : O) (s h : ℝ) (hs : Sign s) (hh : Sign h)
    (hU0 : U (reference7 0) = reference7 0)
    (hU1 : U (reference7 1) = xyz (-refA) 0 (h * refR))
    (hU3 : U (reference7 3) = xyz refB (s * refM) (h * refZ)) :
    (U : E → E) = flipFun s h := by
  have hUe1 : U (xyz 1 0 0) = xyz 1 0 0 := by
    rw [← refPt0]; exact hU0
  have hR_e3 : reference7 1 + refA • reference7 0 = refR • xyz 0 0 1 := by
    rw [refPt1, refPt0]; ext k; fin_cases k <;> simp [xyz] <;> ring
  have hU_R_e3 : refR • U (xyz 0 0 1) = refR • xyz 0 0 h := by
    calc
      refR • U (xyz 0 0 1) = U (refR • xyz 0 0 1) := by rw [map_smul]
      _ = U (reference7 1 + refA • reference7 0) := by rw [hR_e3]
      _ = U (reference7 1) + refA • U (reference7 0) := by rw [map_add, map_smul]
      _ = xyz 0 0 (h * refR) := by
        rw [hU1, hU0, refPt0]
        ext k; fin_cases k <;> simp [xyz] <;> ring
      _ = refR • xyz 0 0 h := by
        ext k; fin_cases k <;> simp [xyz] <;> ring
  have hUe3 : U (xyz 0 0 1) = xyz 0 0 h := by
    have hsub : refR • (U (xyz 0 0 1) - xyz 0 0 h) = 0 := by
      rw [smul_sub, hU_R_e3, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left refR_pos.ne')
  have hM_e2 : reference7 3 - refB • xyz 1 0 0 - refZ • xyz 0 0 1 =
      refM • xyz 0 1 0 := by
    rw [refPt3]; ext k; fin_cases k <;> simp [xyz] <;> ring
  have hU_M_e2 : refM • U (xyz 0 1 0) = refM • xyz 0 s 0 := by
    calc
      refM • U (xyz 0 1 0) = U (refM • xyz 0 1 0) := by rw [map_smul]
      _ = U (reference7 3 - refB • xyz 1 0 0 - refZ • xyz 0 0 1) := by rw [hM_e2]
      _ = U (reference7 3) - refB • U (xyz 1 0 0) - refZ • U (xyz 0 0 1) := by
        rw [map_sub, map_sub, map_smul, map_smul]
      _ = xyz refB (s * refM) (h * refZ) - refB • xyz 1 0 0 - refZ • xyz 0 0 h := by
        rw [hU3, hUe1, hUe3]
      _ = xyz 0 (s * refM) 0 := by
        ext k; fin_cases k <;> simp [xyz] <;> ring
      _ = refM • xyz 0 s 0 := by
        ext k; fin_cases k <;> simp [xyz] <;> ring
  have hUe2 : U (xyz 0 1 0) = xyz 0 s 0 := by
    have hsub : refM • (U (xyz 0 1 0) - xyz 0 s 0) = 0 := by
      rw [smul_sub, hU_M_e2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left refM_pos.ne')
  funext p
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hdecomp : xyz (p 0) (p 1) (p 2) =
      p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [hp, hdecomp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hUe1, hUe2, hUe3]
  ext k
  fin_cases k <;> simp [flipFun, xyz] <;> ring

private lemma X_neighbor_valQ (k : Fin 7) (hk : k ≠ 0) :
    ∃ l : Fin 7, l ≠ k ∧ ⟪reference7 k, reference7 l⟫ = valQ := by
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hk
  · exact ⟨3, by decide, inner_13⟩
  · exact ⟨4, by decide, inner_24⟩
  · exact ⟨1, by decide, inner_31⟩
  · exact ⟨2, by decide, inner_42⟩
  · exact ⟨1, by decide, inner_51⟩
  · exact ⟨2, by decide, inner_62⟩

private lemma X0_inner_ne_valQ (j : Fin 7) (hj : j ≠ 0) :
    ⟪reference7 0, reference7 j⟫ ≠ valQ := by
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_01, inner_02, inner_03, inner_04, inner_05, inner_06] at hj ⊢

private lemma id_mem_fullGroup_ref : (id : E → E) ∈ FullGroup reference7 := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, ?_⟩, ?_⟩
  · rfl
  · simp [Preserves]

private lemma fullGroup_ref :
    FullGroup reference7 =
      ({g | ∃ s h : ℝ, Sign s ∧ Sign h ∧ g = flipFun s h} : Set (E → E)) := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    have hmem (i : Fin 7) : U (reference7 i) ∈ Set.range reference7 := by
      rw [← hpres]
      exact ⟨reference7 i, ⟨i, rfl⟩, rfl⟩
    have hU0 : U (reference7 0) = reference7 0 := by
      obtain ⟨k, hk⟩ := hmem 0
      by_contra hfix
      have hk0 : k ≠ 0 := by
        intro h
        apply hfix
        rw [← hk, h]
      obtain ⟨l, hlk, hkl⟩ := X_neighbor_valQ k hk0
      have hmeml : reference7 l ∈ U '' Set.range reference7 := by
        rw [hpres]
        exact ⟨l, rfl⟩
      obtain ⟨z, hzrange, hz⟩ := hmeml
      obtain ⟨j, rfl⟩ := hzrange
      have hinner : ⟪reference7 0, reference7 j⟫ = valQ := by
        calc
          ⟪reference7 0, reference7 j⟫ = ⟪U (reference7 0), U (reference7 j)⟫ :=
            (U.inner_map_map _ _).symm
          _ = ⟪reference7 k, reference7 l⟫ := by rw [← hk, hz]
          _ = valQ := hkl
      by_cases hj0 : j = 0
      · subst hj0
        rw [inner_ref_self] at hinner
        exact one_ne_valQ hinner
      · exact X0_inner_ne_valQ j hj0 hinner
    obtain ⟨k1, hk1⟩ := hmem 1
    have hk1_cases : k1 = 1 ∨ k1 = 2 := by
      have hinner : ⟪reference7 k1, reference7 0⟫ = valA := by
        calc
          ⟪reference7 k1, reference7 0⟫ = ⟪U (reference7 1), U (reference7 0)⟫ := by
            rw [← hk1, hU0]
          _ = ⟪reference7 1, reference7 0⟫ := U.inner_map_map _ _
          _ = valA := inner_10
      rcases fin7_cases k1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [inner_ref_self, ref_norm, inner_01, inner_02, inner_03, inner_04, inner_05,
          inner_06, inner_10, inner_20, inner_30, inner_40, inner_50, inner_60]
          at hinner ⊢
    obtain ⟨k3, hk3⟩ := hmem 3
    have hk3_cases : k3 = 3 ∨ k3 = 4 ∨ k3 = 5 ∨ k3 = 6 := by
      have hinner : ⟪reference7 k3, reference7 0⟫ = valB := by
        calc
          ⟪reference7 k3, reference7 0⟫ = ⟪U (reference7 3), U (reference7 0)⟫ := by
            rw [← hk3, hU0]
          _ = ⟪reference7 3, reference7 0⟫ := U.inner_map_map _ _
          _ = valB := inner_30
      rcases fin7_cases k3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [inner_ref_self, ref_norm, inner_01, inner_02, inner_03, inner_04, inner_05,
          inner_06, inner_10, inner_20, inner_30, inner_40, inner_50, inner_60]
          at hinner ⊢
    have hk3_det : (k1 = 1 ∧ (k3 = 3 ∨ k3 = 5)) ∨
        (k1 = 2 ∧ (k3 = 4 ∨ k3 = 6)) := by
      have hinner : ⟪reference7 k3, reference7 k1⟫ = valQ := by
        calc
          ⟪reference7 k3, reference7 k1⟫ = ⟪U (reference7 3), U (reference7 1)⟫ := by
            rw [← hk3, ← hk1]
          _ = ⟪reference7 3, reference7 1⟫ := U.inner_map_map _ _
          _ = valQ := inner_31
      rcases hk1_cases with rfl | rfl <;>
        rcases hk3_cases with rfl | rfl | rfl | rfl <;>
        simp [inner_31, inner_32, inner_41, inner_42, inner_51, inner_52,
          inner_61, inner_62] at hinner ⊢
    rcases hk3_det with ⟨rfl, hk3or⟩ | ⟨rfl, hk3or⟩
    · rcases hk3or with rfl | rfl
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl,
          eq_flipFun_of_actions U 1 1 (Or.inl rfl) (Or.inl rfl) hU0
            (by simpa [refPt1] using hk1.symm)
            (by simpa [refPt3] using hk3.symm)⟩
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl,
          eq_flipFun_of_actions U (-1) 1 (Or.inr rfl) (Or.inl rfl) hU0
            (by simpa [refPt1] using hk1.symm)
            (by simpa [refPt5] using hk3.symm)⟩
    · rcases hk3or with rfl | rfl
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl,
          eq_flipFun_of_actions U 1 (-1) (Or.inl rfl) (Or.inr rfl) hU0
            (by simpa [refPt2] using hk1.symm)
            (by simpa [refPt4] using hk3.symm)⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl,
          eq_flipFun_of_actions U (-1) (-1) (Or.inr rfl) (Or.inr rfl) hU0
            (by simpa [refPt2] using hk1.symm)
            (by simpa [refPt6] using hk3.symm)⟩
  · rintro ⟨s, h, hs, hh, rfl⟩
    exact ⟨⟨flipO s h hs hh, flipO_coe s h hs hh⟩, flip_preserves_X s h hs hh⟩

@[simp] private lemma ref_eq_iff (i j : Fin 7) : reference7 i = reference7 j ↔ i = j :=
  ref_injective.eq_iff

private lemma orbit_X0 : orbit (FullGroup reference7) (reference7 0) = {reference7 0} := by
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [fullGroup_ref] at hg
    rcases hg with ⟨s, h, hs, hh, rfl⟩
    have h0 : flipFun s h (reference7 0) = reference7 0 := by
      rw [refPt0]; ext k; fin_cases k <;> simp [flipFun, xyz]
    rw [h0]
    exact Set.mem_singleton _
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨id, id_mem_fullGroup_ref, rfl⟩

private lemma orbit_X1 :
    orbit (FullGroup reference7) (reference7 1) =
      ({reference7 1, reference7 2} : Set E) := by
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [fullGroup_ref] at hg
    rcases hg with ⟨s, h, hs, hh, rfl⟩
    rcases hh with rfl | rfl
    · left
      rw [refPt1]; ext k; fin_cases k <;> simp [flipFun, xyz]
    · right
      rw [refPt1, refPt2]; ext k; fin_cases k <;> simp [flipFun, xyz]
  · intro hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact ⟨id, id_mem_fullGroup_ref, rfl⟩
    · refine ⟨flipFun 1 (-1), ?_, ?_⟩
      · rw [fullGroup_ref]
        exact ⟨1, -1, Or.inl rfl, Or.inr rfl, rfl⟩
      · rw [refPt1, refPt2]
        ext k; fin_cases k <;> simp [flipFun, xyz]

private lemma orbit_X3 :
    orbit (FullGroup reference7) (reference7 3) =
      ({reference7 3, reference7 4, reference7 5, reference7 6} : Set E) := by
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [fullGroup_ref] at hg
    rcases hg with ⟨s, h, hs, hh, rfl⟩
    rcases hs with rfl | rfl <;> rcases hh with rfl | rfl
    · rw [flip_11_X 3]; simp [perm11]
    · rw [flip_1m_X 3]; simp [perm1m]
    · rw [flip_m1_X 3]; simp [permm1]
    · rw [flip_mm_X 3]; simp [perm_mm]
  · intro hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨id, id_mem_fullGroup_ref, rfl⟩
    · refine ⟨flipFun 1 (-1), ?_, ?_⟩
      · rw [fullGroup_ref]
        exact ⟨1, -1, Or.inl rfl, Or.inr rfl, rfl⟩
      · rw [show flipFun 1 (-1) (reference7 3) = reference7 4 by
            rw [flip_1m_X 3]; simp [perm1m]]
    · refine ⟨flipFun (-1) 1, ?_, ?_⟩
      · rw [fullGroup_ref]
        exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, rfl⟩
      · rw [show flipFun (-1) 1 (reference7 3) = reference7 5 by
            rw [flip_m1_X 3]; simp [permm1]]
    · refine ⟨flipFun (-1) (-1), ?_, ?_⟩
      · rw [fullGroup_ref]
        exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, rfl⟩
      · rw [show flipFun (-1) (-1) (reference7 3) = reference7 6 by
            rw [flip_mm_X 3]; simp [perm_mm]]

private lemma orbitSizes_ref : OrbitSizes reference7 (FullGroup reference7) [1, 2, 4] := by
  let p : Fin 3 → E := ![reference7 0, reference7 1, reference7 3]
  have horb (k : Fin 7) (i : Fin 3) :
      reference7 k ∈ orbit (FullGroup reference7) (p i) ↔
        (i = 0 ∧ k = 0) ∨ (i = 1 ∧ (k = 1 ∨ k = 2)) ∨
          (i = 2 ∧ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6)) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · dsimp [p]
      rw [orbit_X0]
      simp [ref_eq_iff]
    · dsimp [p]
      rw [orbit_X1]
      simp [ref_eq_iff]
    · dsimp [p]
      rw [orbit_X3]
      simp [ref_eq_iff]
  refine ⟨p, ?_, ?_⟩
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · refine ⟨⟨0, by simp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_X0, Set.ncard_singleton]
    · refine ⟨⟨1, by simp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_X1]
      have hset : ({reference7 1, reference7 2} : Set E) =
          ↑(({1, 2} : Finset (Fin 7)).image reference7) := by
        ext x; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ ref_injective]
      decide
    · refine ⟨⟨3, by simp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_X3]
      have hset : ({reference7 3, reference7 4, reference7 5, reference7 6} : Set E) =
          ↑(({3, 4, 5, 6} : Finset (Fin 7)).image reference7) := by
        ext x; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ ref_injective]
      decide
  · rintro x ⟨k, rfl⟩
    have huniq (i₀ : Fin 3)
        (h₀ : reference7 k ∈ orbit (FullGroup reference7) (p i₀))
        (hdec : ∀ j : Fin 3, ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 2)) ∨
          (j = 2 ∧ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6))) → j = i₀) :
        ∃! i : Fin 3, reference7 k ∈ orbit (FullGroup reference7) (p i) :=
      ⟨i₀, h₀, fun j hj => hdec j ((horb k j).mp hj)⟩
    rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact huniq 0 ((horb 0 0).mpr (by decide)) (by decide)
    · exact huniq 1 ((horb 1 1).mpr (by decide)) (by decide)
    · exact huniq 1 ((horb 2 1).mpr (by decide)) (by decide)
    · exact huniq 2 ((horb 3 2).mpr (by decide)) (by decide)
    · exact huniq 2 ((horb 4 2).mpr (by decide)) (by decide)
    · exact huniq 2 ((horb 5 2).mpr (by decide)) (by decide)
    · exact huniq 2 ((horb 6 2).mpr (by decide)) (by decide)

end
end M320Aux

theorem verifiedM320 : M320 := by
  refine ⟨M320Aux.ref_config, M320Aux.ref_design2, ?_, M320Aux.ref_maxEq,
    M320Aux.qRef_bounds.1, M320Aux.qRef_bounds.2, M320Aux.innerValues_ref_ncard, ?_⟩
  · refine ⟨⟨M320Aux.cycO, ?_⟩, M320Aux.orbitSizes_ref⟩
    change FullGroup M320Aux.Y = C2v
    exact M320Aux.fullGroup_Y
  · intro i j hij
    exact M320Aux.ref_active_iff i j hij

end Sphere.Work.M815.Proofs320
