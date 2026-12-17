import SphereTasks.Part1B
import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum3]
  simp [xyz]

private noncomputable def cubePts (c : ℝ) : Points 8 :=
  ![xyz c c c, xyz c (-c) (-c), xyz (-c) c (-c), xyz (-c) (-c) c,
    xyz (-c) c c, xyz c (-c) c, xyz c c (-c), xyz (-c) (-c) (-c)]

private lemma cube_unit {c : ℝ} (hc2 : c ^ 2 = 1 / 3) (i : Fin 8) : ‖cubePts c i‖ = 1 := by
  have hsq : ‖cubePts c i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
    fin_cases i <;> simp [cubePts, xyz] <;> nlinarith [hc2]
  nlinarith [norm_nonneg (cubePts c i)]

private lemma cube_injective {c : ℝ} (hc : 0 < c) : Function.Injective (cubePts c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [cubePts, xyz] at h
  all_goals first
    | rfl
    | (exfalso; nlinarith)


private lemma cube_centered {c : ℝ} : Centered (cubePts c) := by
  unfold Centered
  ext j
  fin_cases j <;> simp [cubePts, Fin.sum_univ_eight, xyz]

private lemma cube_zeroBlock {c : ℝ} : zeroBlock (cubePts c) := by
  refine ⟨{0, 1, 2, 3}, ?_, ?_⟩
  · rw [fourSubsets, Finset.mem_powersetCard]
    constructor
    · simp
    · decide
  · ext j
    fin_cases j <;> simp [cubePts, xyz]

private lemma cube_maxLe {c : ℝ} (hc2 : c ^ 2 = 1 / 3) : MaxLe (cubePts c) (1 / 3) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [cubePts, inner_xyz] <;> nlinarith [hc2])

private lemma cube_frame_sums {c : ℝ} (hc2 : c ^ 2 = 1 / 3) (a b : Fin 3) :
    (∑ i : Fin 8, cubePts c i a * cubePts c i b) = if a = b then (8 : ℝ) / 3 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [cubePts, Fin.sum_univ_eight, xyz] <;> nlinarith [hc2]

private lemma cube_frameError {c : ℝ} (hc2 : c ^ 2 = 1 / 3) : frameError (cubePts c) = 0 := by
  unfold frameError
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [cube_frame_sums hc2 a b]
  split_ifs <;> norm_num


private noncomputable def antiPts (r z : ℝ) : Points 8 :=
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz (4 * r / 5) (3 * r / 5) (-z), xyz (-3 * r / 5) (4 * r / 5) (-z),
    xyz (-4 * r / 5) (-3 * r / 5) (-z), xyz (3 * r / 5) (-4 * r / 5) (-z)]

private lemma anti_unit {r z : ℝ} (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3) (i : Fin 8) :
    ‖antiPts r z i‖ = 1 := by
  have hsq : ‖antiPts r z i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
    fin_cases i <;> simp [antiPts, xyz] <;> nlinarith [hr2, hz2]
  nlinarith [norm_nonneg (antiPts r z i)]

private lemma anti_injective {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    Function.Injective (antiPts r z) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [antiPts, xyz] at h
  all_goals first
    | rfl
    | (exfalso; nlinarith)

private lemma anti_centered {r z : ℝ} : Centered (antiPts r z) := by
  unfold Centered
  ext j
  fin_cases j <;> simp [antiPts, Fin.sum_univ_eight, xyz] <;> ring

private lemma anti_zeroBlock {r z : ℝ} : zeroBlock (antiPts r z) := by
  refine ⟨{0, 2, 4, 6}, ?_, ?_⟩
  · rw [fourSubsets, Finset.mem_powersetCard]
    constructor
    · simp
    · decide
  · ext j
    fin_cases j <;> simp [antiPts, xyz] <;> ring

private lemma anti_maxLe {r z : ℝ} (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3) :
    MaxLe (antiPts r z) (1 / 3) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [antiPts, inner_xyz] <;> nlinarith [hr2, hz2])

private lemma anti_frame_sums {r z : ℝ} (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3) (a b : Fin 3) :
    (∑ i : Fin 8, antiPts r z i a * antiPts r z i b) = if a = b then (8 : ℝ) / 3 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [antiPts, Fin.sum_univ_eight, xyz] <;>
    (try ring_nf) <;> nlinarith [hr2, hz2]

private lemma anti_frameError {r z : ℝ} (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3) :
    frameError (antiPts r z) = 0 := by
  unfold frameError
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [anti_frame_sums hr2 hz2 a b]
  split_ifs <;> norm_num


private lemma anti_no_antipode {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    ∀ i j : Fin 8, antiPts r z i ≠ - antiPts r z j := by
  intro i j h
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  have h2 := congrArg (fun v : E => v 2) h
  fin_cases i <;> fin_cases j <;> simp [antiPts, xyz] at h0 h1 h2 <;> linarith

private lemma cube_antipode {c : ℝ} : cubePts c 0 = - cubePts c 7 := by
  ext j
  fin_cases j <;> simp [cubePts, xyz]


private lemma shape_ne_of_antipode {X Y : Points 8}
    (hX : ∃ i j : Fin 8, X i = - X j) (hY : ∀ i j : Fin 8, Y i ≠ - Y j) :
    shape X ≠ shape Y := by
  intro h
  rw [shape_eq_iff] at h
  obtain ⟨Q, σ, hQ⟩ := h
  obtain ⟨i, j, hij⟩ := hX
  apply hY (σ i) (σ j)
  apply Q.injective
  calc Q (Y (σ i)) = X i := (hQ i).symm
    _ = - X j := hij
    _ = - Q (Y (σ j)) := by rw [hQ j]
    _ = Q (- Y (σ j)) := (Q.map_neg (Y (σ j))).symm

private lemma cube_blockDomain {c : ℝ} (hc : 0 < c) (hc2 : c ^ 2 = 1 / 3) :
    blockDomain (cubePts c) (1 / 3) :=
  ⟨⟨cube_injective hc, cube_unit hc2⟩, cube_centered, cube_maxLe hc2, cube_zeroBlock⟩

private lemma anti_blockDomain {r z : ℝ} (hr : 0 < r) (hz : 0 < z)
    (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3) :
    blockDomain (antiPts r z) (1 / 3) :=
  ⟨⟨anti_injective hr hz, anti_unit hr2 hz2⟩, anti_centered, anti_maxLe hr2 hz2, anti_zeroBlock⟩

private theorem m356_part2 :
    ∃ X Y, blockDomain X (1 / 3) ∧ blockDomain Y (1 / 3) ∧
      frameError X = 0 ∧ frameError Y = 0 ∧ shape X ≠ shape Y := by
  let c : ℝ := Real.sqrt (1 / 3)
  let r : ℝ := Real.sqrt (2 / 3)
  let z : ℝ := Real.sqrt (1 / 3)
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : c ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hz : 0 < z := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hz2 : z ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  refine ⟨cubePts c, antiPts r z, cube_blockDomain hc hc2,
    anti_blockDomain hr hz hr2 hz2, cube_frameError hc2, anti_frameError hr2 hz2, ?_⟩
  exact shape_ne_of_antipode ⟨0, 7, cube_antipode⟩ (anti_no_antipode hr hz)


private lemma sqMin_pos : 0 < sqMin := by
  unfold sqMin
  positivity

private lemma sqMin_le_jointQ : sqMin ≤ jointQ := by
  have h1 : sqMin ≤ (27 : ℝ) / 100 := by
    unfold sqMin
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * Real.sqrt 2)]
    have hsqrt : (73 : ℝ) / 54 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith [hsqrt]
  have h2 : (27 : ℝ) / 100 ≤ jointQ := by
    unfold jointQ
    have hsqrt : (408 : ℝ) / 100 ≤ Real.sqrt 17 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  linarith

private lemma jointQ_le_third : jointQ ≤ 1 / 3 := by
  unfold jointQ
  have h17 : Real.sqrt 17 < 13 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private theorem m356_part1 (hM350 : M350) (hM351 : M351) (hM352 : M352)
    (hM354 : M354) (hM355 : M355) :
    ∀ q, sqMin ≤ q → q < 1 / 3 →
      (∃ X, blockDomain X q ∧ frameError X / 2 = blockBound q) ∧
      ∀ X, blockDomain X q → blockBound q ≤ frameError X / 2 ∧
        (frameError X / 2 = blockBound q ↔
          (q ≤ jointQ ∧ AsD X q) ∨ (jointQ ≤ q ∧ AsZ X q)) := by
  have hboundDZ : boundD jointQ = boundZ jointQ := by
    obtain ⟨X, hAsD⟩ := (hM350 jointQ sqMin_le_jointQ le_rfl).1
    have hD := (hM350 jointQ sqMin_le_jointQ le_rfl).2 X hAsD
    have hAsZ : AsZ X jointQ := (hM351.2 X).1 hAsD
    have hZ := (hM351.1 jointQ le_rfl jointQ_le_third).2 X hAsZ
    exact hD.2.2.symm.trans hZ.2.2
  intro q hq1 hq2
  constructor
  · rcases le_or_gt q jointQ with hqj | hqj
    · obtain ⟨X, hX⟩ := (hM350 q hq1 hqj).1
      have hprops := (hM350 q hq1 hqj).2 X hX
      refine ⟨X, hprops.1, ?_⟩
      rw [hprops.2.2]
      unfold blockBound
      rw [if_pos hqj]
    · have hqj' : jointQ ≤ q := le_of_lt hqj
      obtain ⟨X, hX⟩ := (hM351.1 q hqj' (le_of_lt hq2)).1
      have hprops := (hM351.1 q hqj' (le_of_lt hq2)).2 X hX
      refine ⟨X, hprops.1, ?_⟩
      rw [hprops.2.2]
      unfold blockBound
      rw [if_neg (not_le.mpr hqj)]
  · intro X hX
    have hqpos : 0 < q := lt_of_lt_of_le sqMin_pos hq1
    obtain ⟨u, v, hAxes, hData, hRad⟩ := hM352 X q hX hqpos
    have hlower : blockBound q ≤ frameError X / 2 := by
      by_contra hlt
      have hlt' : frameError X / 2 < blockBound q := lt_of_not_ge hlt
      have hRad_le_bound : 8 * blockRadius u v ≤ blockBound q := le_trans hRad hlt'.le
      have hsat := hM354 u v q hq1 hq2 hData hRad_le_bound
      linarith [hsat.1]
    refine ⟨hlower, ?_⟩
    constructor
    · intro heq
      have hRad_le_bound : 8 * blockRadius u v ≤ blockBound q := le_trans hRad heq.le
      have hsat := hM354 u v q hq1 hq2 hData hRad_le_bound
      have hres := hM355 X q u v hX hq1 hq2 hAxes hData hsat.2 hsat.1 heq
      rcases le_total q jointQ with hle | hge
      · exact Or.inl ⟨hle, hres.1 hle⟩
      · exact Or.inr ⟨hge, hres.2 hge⟩
    · intro hdisj
      rcases hdisj with ⟨hqj, hAsD⟩ | ⟨hqj, hAsZ⟩
      · have hprops := (hM350 q hq1 hqj).2 X hAsD
        have heq := hprops.2.2
        unfold blockBound
        rw [if_pos hqj]
        exact heq
      · have hprops := (hM351.1 q hqj (le_of_lt hq2)).2 X hAsZ
        have heq := hprops.2.2
        by_cases hqeq : q = jointQ
        · subst hqeq
          unfold blockBound
          rw [if_pos le_rfl]
          exact heq.trans hboundDZ.symm
        · have hnotle : ¬ q ≤ jointQ := by
            intro hle
            exact hqeq (le_antisymm hle hqj)
          unfold blockBound
          rw [if_neg hnotle]
          exact heq


theorem verifiedM356 (hM350 : M350) (hM351 : M351) (hM352 : M352)
    (hM354 : M354) (hM355 : M355) (hM122 : M122) : M356 := by
  constructor
  · exact m356_part1 hM350 hM351 hM352 hM354 hM355
  · exact m356_part2

end Sphere.Proofs
