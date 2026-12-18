import SphereWork.M574.Subseq
import SphereWork.M574.EdgeBounds

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge

/-- Lower bound for the parity remainder from the edge deficit bound. -/
lemma parityR_ge_neg_offset (X : Points 8) (hunit : UnitPoints X)
    {r q : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r)
    (hmax : MaxLe X q) (a : Fin 3) :
    -(parityOffsetSq X / 4) ≤ parityR q X a := by
  have hσ : ∀ i : Fin 3, -(parityOffsetSq X / 4) ≤ q - parityT0 X i := by
    intro i
    have h := deficit_lower_bound_edgeVal X hunit hr hr' hdist hmax i
    simpa [edgeVal_eq_parityT0] using h
  have hrel := sigma_eq_remainder q X
  rcases hrel with ⟨h0, h1, h2⟩
  fin_cases a
  · have := hσ 1; have := hσ 2
    change -(parityOffsetSq X / 4) ≤ parityR q X 0
    linarith
  · have := hσ 0; have := hσ 2
    change -(parityOffsetSq X / 4) ≤ parityR q X 1
    linarith
  · have := hσ 0; have := hσ 1
    change -(parityOffsetSq X / 4) ≤ parityR q X 2
    linarith

/-- Nonnegativity and triangle inequalities for the remainder limit `R`. -/
lemma R_nonneg_tri_of_seq
    (Y : ℕ → Points 8) (ε : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hunit : ∀ n, UnitPoints (Y n))
    (hnear : ∀ n, dist (Y n) cubeRep < 1 / 10)
    (hmax : ∀ n, MaxLe (Y n) (1 / 3 - ε n))
    (hdistP : ∀ n, dist (Y n) (parityProjection (Y n)) ≤ C * ε n)
    (R : Fin 3 → ℝ)
    (hR : ∀ a : Fin 3, Tendsto
      (fun n => parityR (1 / 3 - ε n) (Y n) a / ε n) atTop (𝓝 (R a))) :
    (∀ a : Fin 3, 0 ≤ R a) ∧
      (R 0 ≤ R 1 + R 2 ∧ R 1 ≤ R 0 + R 2 ∧ R 2 ≤ R 0 + R 1) := by
  have hlow : ∀ (a : Fin 3) (n : ℕ),
      -(C ^ 2 * 2 * ε n) ≤ parityR (1 / 3 - ε n) (Y n) a / ε n := by
    intro a n
    have hεn := hε0 n
    have hS : parityOffsetSq (Y n) ≤ 8 * (C * ε n) ^ 2 := by
      calc parityOffsetSq (Y n)
          ≤ 8 * (dist (Y n) (parityProjection (Y n))) ^ 2 := parityOffsetSq_le_dist (Y n)
        _ ≤ 8 * (C * ε n) ^ 2 := by gcongr; exact hdistP n
    have hdef := parityR_ge_neg_offset (Y n) (hunit n)
      (r := 1 / 10) (q := 1 / 3 - ε n) (by norm_num) (by norm_num) (hnear n) (hmax n) a
    have hS4 : parityOffsetSq (Y n) / 4 ≤ 2 * C ^ 2 * ε n ^ 2 := by
      have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
      nlinarith [hS, hεn, sq_nonneg (C * ε n), sq_nonneg (ε n)]
    have hdiv : -(parityOffsetSq (Y n) / 4) / ε n ≥ -(C ^ 2 * 2 * ε n) := by
      have hinv : 0 ≤ (ε n)⁻¹ := inv_nonneg.mpr hεn.le
      have h1 : -(parityOffsetSq (Y n) / 4) * (ε n)⁻¹ ≥
          -(2 * C ^ 2 * ε n ^ 2) * (ε n)⁻¹ := by
        have := mul_le_mul_of_nonneg_right (show -(parityOffsetSq (Y n) / 4) ≥
          -(2 * C ^ 2 * ε n ^ 2) by linarith) hinv
        simpa [neg_mul] using this
      have heq : -(2 * C ^ 2 * ε n ^ 2) * (ε n)⁻¹ = -(C ^ 2 * 2 * ε n) := by
        field_simp [hεn.ne']
      calc -(C ^ 2 * 2 * ε n) = -(2 * C ^ 2 * ε n ^ 2) * (ε n)⁻¹ := heq.symm
        _ ≤ -(parityOffsetSq (Y n) / 4) * (ε n)⁻¹ := h1
        _ = -(parityOffsetSq (Y n) / 4) / ε n := by ring
    have h2 := div_le_div_of_nonneg_right hdef hεn.le
    have h2' : -(parityOffsetSq (Y n) / 4) / ε n ≤
        parityR (1 / 3 - ε n) (Y n) a / ε n := by
      simpa [neg_div] using h2
    linarith
  have hlimlow : Tendsto (fun n => -(C ^ 2 * 2 * ε n)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -(C ^ 2 * 2))).mul hε
    simpa using h
  have hRnonneg : ∀ a : Fin 3, 0 ≤ R a := by
    intro a
    have hle : ∀ᶠ n in atTop, -(C ^ 2 * 2 * ε n) ≤
        parityR (1 / 3 - ε n) (Y n) a / ε n := Eventually.of_forall (fun n => hlow a n)
    exact le_of_tendsto_of_tendsto hlimlow (hR a) hle
  -- sigma inequalities
  have hσlow : ∀ (a : Fin 3) (n : ℕ),
      -(C ^ 2 * 2 * ε n) ≤ ((1 / 3 - ε n) - parityT0 (Y n) a) / ε n := by
    intro a n
    have hεn := hε0 n
    have hS : parityOffsetSq (Y n) ≤ 8 * (C * ε n) ^ 2 := by
      calc parityOffsetSq (Y n)
          ≤ 8 * (dist (Y n) (parityProjection (Y n))) ^ 2 := parityOffsetSq_le_dist (Y n)
        _ ≤ 8 * (C * ε n) ^ 2 := by gcongr; exact hdistP n
    have hdef := deficit_lower_bound_edgeVal (Y n) (hunit n)
      (r := 1 / 10) (q := 1 / 3 - ε n) (by norm_num) (by norm_num) (hnear n) (hmax n) a
    have hdef' : -(parityOffsetSq (Y n) / 4) ≤ (1 / 3 - ε n) - parityT0 (Y n) a := by
      simpa [edgeVal_eq_parityT0] using hdef
    have hS4 : parityOffsetSq (Y n) / 4 ≤ 2 * C ^ 2 * ε n ^ 2 := by
      have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
      nlinarith [hS, hεn, sq_nonneg (C * ε n), sq_nonneg (ε n)]
    have hdiv : -(C ^ 2 * 2 * ε n) ≤
        (1 / 3 - ε n - parityT0 (Y n) a) / ε n := by
      have h := div_le_div_of_nonneg_right (show -(parityOffsetSq (Y n) / 4) ≤
        (1 / 3 - ε n) - parityT0 (Y n) a by simpa using hdef') hεn.le
      have h1 : -(C ^ 2 * 2 * ε n) ≤ -(parityOffsetSq (Y n) / 4) / ε n := by
        have hinv : 0 ≤ (ε n)⁻¹ := inv_nonneg.mpr hεn.le
        have hmul := mul_le_mul_of_nonneg_right (show -(2 * C ^ 2 * ε n ^ 2) ≤
          -(parityOffsetSq (Y n) / 4) by linarith) hinv
        have heq : -(2 * C ^ 2 * ε n ^ 2) * (ε n)⁻¹ = -(C ^ 2 * 2 * ε n) := by
          field_simp [hεn.ne']
        calc -(C ^ 2 * 2 * ε n) = -(2 * C ^ 2 * ε n ^ 2) * (ε n)⁻¹ := heq.symm
          _ ≤ -(parityOffsetSq (Y n) / 4) * (ε n)⁻¹ := hmul
          _ = -(parityOffsetSq (Y n) / 4) / ε n := by ring
      have h2 : -(parityOffsetSq (Y n) / 4) / ε n ≤
          ((1 / 3 - ε n) - parityT0 (Y n) a) / ε n := by
        simpa [neg_div] using h
      linarith
    simpa using hdiv
  have hσlim : ∀ a : Fin 3, Tendsto
      (fun n => ((1 / 3 - ε n) - parityT0 (Y n) a) / ε n) atTop
      (𝓝 ((R 0 + R 1 + R 2) - 2 * R a)) := by
    intro a
    fin_cases a
    · change Tendsto (fun n => ((1 / 3 - ε n) - parityT0 (Y n) 0) / ε n) atTop
        (𝓝 ((R 0 + R 1 + R 2) - 2 * R 0))
      have hEq : (fun n => ((1 / 3 - ε n) - parityT0 (Y n) 0) / ε n) =
          fun n => parityR (1 / 3 - ε n) (Y n) 1 / ε n +
            parityR (1 / 3 - ε n) (Y n) 2 / ε n -
            parityR (1 / 3 - ε n) (Y n) 0 / ε n := by
        funext n
        have h := (sigma_eq_remainder (1 / 3 - ε n) (Y n)).1
        rw [h]
        field_simp [(hε0 n).ne']
      rw [hEq]
      have h := ((hR 1).add (hR 2)).sub (hR 0)
      convert h using 2
      ring
    · change Tendsto (fun n => ((1 / 3 - ε n) - parityT0 (Y n) 1) / ε n) atTop
        (𝓝 ((R 0 + R 1 + R 2) - 2 * R 1))
      have hEq : (fun n => ((1 / 3 - ε n) - parityT0 (Y n) 1) / ε n) =
          fun n => parityR (1 / 3 - ε n) (Y n) 0 / ε n +
            parityR (1 / 3 - ε n) (Y n) 2 / ε n -
            parityR (1 / 3 - ε n) (Y n) 1 / ε n := by
        funext n
        have h := (sigma_eq_remainder (1 / 3 - ε n) (Y n)).2.1
        rw [h]
        field_simp [(hε0 n).ne']
      rw [hEq]
      have h := ((hR 0).add (hR 2)).sub (hR 1)
      convert h using 2
      ring
    · change Tendsto (fun n => ((1 / 3 - ε n) - parityT0 (Y n) 2) / ε n) atTop
        (𝓝 ((R 0 + R 1 + R 2) - 2 * R 2))
      have hEq : (fun n => ((1 / 3 - ε n) - parityT0 (Y n) 2) / ε n) =
          fun n => parityR (1 / 3 - ε n) (Y n) 0 / ε n +
            parityR (1 / 3 - ε n) (Y n) 1 / ε n -
            parityR (1 / 3 - ε n) (Y n) 2 / ε n := by
        funext n
        have h := (sigma_eq_remainder (1 / 3 - ε n) (Y n)).2.2
        rw [h]
        field_simp [(hε0 n).ne']
      rw [hEq]
      have h := ((hR 0).add (hR 1)).sub (hR 2)
      convert h using 2
      ring
  have hσge : ∀ a : Fin 3, 0 ≤ (R 0 + R 1 + R 2) - 2 * R a := by
    intro a
    have hle : ∀ᶠ n in atTop, -(C ^ 2 * 2 * ε n) ≤
        ((1 / 3 - ε n) - parityT0 (Y n) a) / ε n :=
      Eventually.of_forall (fun n => hσlow a n)
    exact le_of_tendsto_of_tendsto hlimlow (hσlim a) hle
  refine ⟨hRnonneg, ?_⟩
  constructor
  · have := hσge 0; linarith
  constructor
  · have := hσge 1; linarith
  · have := hσge 2; linarith

end Sphere.Work.M574
