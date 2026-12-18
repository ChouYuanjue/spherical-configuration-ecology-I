import SphereWork.M522.Witness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# M522：九条接触等式

由 M521，编码处 `firstVar = -(a · 北极和 + b · 跨层和)`，`a, b > 0`。取
`ε_N = a(1-m²)k/(2bl + a(1-m²))` 与 `ε_C = b/(a+b)`，两个见证场在编码处的一阶变分为负。
由连续性，在编码附近：除见证边外的十一条接触行为负、一阶变分为负，非接触内积小于 `codeM`。
若约束极小者的北极边 `(0,1)` 或跨层边 `(1,2)` 未取到上界，一阶必要条件给出矛盾。
用编码的转动与反射重新标号，九条接触边都取到上界。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M522
open Sphere Sphere.Tasks

/-! ## 单原子势 -/

theorem hasDerivAt_softExp {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s * t)) t := by
  have h1 : HasDerivAt (fun x => Real.exp (s * x)) (Real.exp (s * t) * s) t := by
    have h0 : HasDerivAt (fun x => s * x) s t := by simpa using (hasDerivAt_id' t).const_mul s
    exact h0.exp
  have h2 := (h1.sub_const 1).div_const s
  have e : Real.exp (s * t) * s / s = Real.exp (s * t) := by field_simp
  rw [e] at h2
  exact h2

theorem deriv_softExp {s : ℝ} (hs : s ≠ 0) : deriv (softExp s) = fun t => Real.exp (s * t) :=
  funext fun t => (hasDerivAt_softExp hs t).deriv

theorem firstVar_softExp {s : ℝ} (hs : s ≠ 0) (X v : Points 7) :
    firstVar (softExp s) X v = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      Real.exp (s * ⟪X i, X j⟫) * edgeD X v i j := by
  simp only [firstVar, deriv_softExp hs]

theorem contAt_sum7 {ι : Type*} {s : Finset ι} {F : ι → Points 7 → ℝ} {x : Points 7}
    (h : ∀ i ∈ s, ContinuousAt (F i) x) : ContinuousAt (fun X => ∑ i ∈ s, F i X) x :=
  tendsto_finsetSum s h

theorem cont_firstVar {s : ℝ} (hs : s ≠ 0) {W : Points 7 → Points 7}
    (hW : ∀ i j, Continuous (fun X => edgeD X (W X) i j)) :
    Continuous (fun X => firstVar (softExp s) X (W X)) := by
  simp only [firstVar_softExp hs]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h := hW i j
  have hc : Continuous (fun X : Points 7 => ⟪X i, X j⟫) := by fun_prop
  exact (Real.continuous_exp.comp (continuous_const.mul hc)).mul h

/-! ## 编码处的一阶变分 -/

section force
variable {s a b : ℝ} (hforce : ∀ v, Tangent optSeven v → sevenForce s v a b = 0)
include hforce

theorem firstVar_O (v : Points 7) (hv : Tangent optSeven v) :
    firstVar (softExp s) optSeven v = -(a * northSum optSeven v + b * crossSum optSeven v) := by
  have h := hforce v hv
  unfold sevenForce at h
  unfold northSum crossSum
  linarith

/-- 北极见证的参数。 -/
def epsN (a b : ℝ) : ℝ := a * (1 - codeM ^ 2) * kN / (2 * b * lN + a * (1 - codeM ^ 2))

/-- 跨层见证的参数。 -/
def epsC (a b : ℝ) : ℝ := b / (a + b)

omit hforce in
theorem epsN_facts (ha : 0 < a) (hb : 0 < b) :
    0 < epsN a b ∧ epsN a b < kN ∧ 2 * b * epsN a b * lN < a * (1 - codeM ^ 2) * kN := by
  obtain ⟨m1, m2, b1, b2, -⟩ := num_facts
  have hk : 0 < kN := by unfold kN; positivity
  have hl : 0 < lN := by unfold lN; positivity
  have h1m : 0 < 1 - codeM ^ 2 := by nlinarith
  have hA : 0 < a * (1 - codeM ^ 2) := mul_pos ha h1m
  have hD : 0 < 2 * b * lN + a * (1 - codeM ^ 2) := by positivity
  refine ⟨by unfold epsN; positivity, ?_, ?_⟩
  · unfold epsN
    rw [div_lt_iff₀ hD]
    nlinarith [mul_pos (mul_pos hb hl) hk]
  · unfold epsN
    rw [show 2 * b * (a * (1 - codeM ^ 2) * kN / (2 * b * lN + a * (1 - codeM ^ 2))) * lN =
      (2 * b * lN) * (a * (1 - codeM ^ 2) * kN) / (2 * b * lN + a * (1 - codeM ^ 2)) by
        field_simp, div_lt_iff₀ hD]
    nlinarith [mul_pos hA (mul_pos hA hk)]

omit hforce in
theorem epsC_facts (ha : 0 < a) (hb : 0 < b) : 0 < epsC a b ∧ epsC a b ≤ 1 ∧
    a * epsC a b < b := by
  unfold epsC
  have hD : 0 < a + b := by linarith
  refine ⟨by positivity, (div_le_one hD).mpr (by linarith), ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hD]
  nlinarith [mul_pos ha hb]

theorem firstVar_wN_O (ha : 0 < a) (hb : 0 < b) :
    firstVar (softExp s) optSeven (wN (epsN a b) optSeven) < 0 := by
  obtain ⟨e0, e1, e2⟩ := epsN_facts ha hb
  obtain ⟨-, -, hn, hc⟩ := wN_O e0 e1
  rw [firstVar_O hforce _ (wN_tangent _ optSeven_norm), hn, hc]
  obtain ⟨m1, m2, -, -, -⟩ := num_facts
  have h1m : 0 < 1 - codeM ^ 2 := by nlinarith
  nlinarith [mul_pos (mul_pos ha h1m) e0]

theorem firstVar_wC_O (ha : 0 < a) (hb : 0 < b) :
    firstVar (softExp s) optSeven (wC (epsC a b) optSeven) < 0 := by
  obtain ⟨e0, e1, e2⟩ := epsC_facts ha hb
  obtain ⟨-, -, hn, hc⟩ := wC_O e0 e1
  rw [firstVar_O hforce _ (wC_tangent _ optSeven_norm), hn]
  obtain ⟨m1, m2, b1, b2, -⟩ := num_facts
  have hq : bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2 < 1 := by nlinarith
  have hq0 : 0 < bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2 := by nlinarith
  nlinarith [mul_pos ha e0, mul_pos (mul_pos ha e0) hq0, mul_pos hb (by linarith : (0 : ℝ) < 8)]

end force

/-! ## 编码附近 -/

theorem noncontact_O (i j : Fin 7) (hij : i < j) (hC : ¬ isC i j) :
    ⟪optSeven i, optSeven j⟫ < codeM := by
  obtain ⟨m1, m2, b1, b2, -⟩ := num_facts
  rw [gram_O]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact absurd (by decide) hC
    | (simp [gtab, typ, val, uq, gq]; nlinarith)

theorem near_noncontact : ∀ᶠ X in 𝓝 optSeven, ∀ i j : Fin 7, i < j → ¬ isC i j →
    ⟪X i, X j⟫ < codeM := by
  rw [Filter.eventually_all]; intro i
  rw [Filter.eventually_all]; intro j
  by_cases h : i < j ∧ ¬ isC i j
  · have hc : Continuous (fun X : Points 7 => ⟪X i, X j⟫) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (noncontact_O i j h.1 h.2)] with X hX _ _
    exact hX
  · exact Filter.Eventually.of_forall fun X h1 h2 => absurd ⟨h1, h2⟩ h

/-- 一个见证场的符号在附近保持。 -/
theorem near_witness {s : ℝ} (hs : s ≠ 0) {W : Points 7 → Points 7} {e0 e1 : Fin 7}
    (hW : ∀ i j, Continuous (fun X => edgeD X (W X) i j))
    (hneg : ∀ i j, i < j → isC i j → (i, j) ≠ (e0, e1) → edgeD optSeven (W optSeven) i j < 0)
    (hF : firstVar (softExp s) optSeven (W optSeven) < 0) :
    ∀ᶠ X in 𝓝 optSeven, (∀ i j, i < j → isC i j → (i, j) ≠ (e0, e1) →
      edgeD X (W X) i j < 0) ∧ firstVar (softExp s) X (W X) < 0 := by
  have h1 : ∀ᶠ X in 𝓝 optSeven, ∀ i j, i < j → isC i j → (i, j) ≠ (e0, e1) →
      edgeD X (W X) i j < 0 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases h : i < j ∧ isC i j ∧ (i, j) ≠ (e0, e1)
    · filter_upwards [(hW i j).continuousAt.eventually_lt continuousAt_const
        (hneg i j h.1 h.2.1 h.2.2)] with X hX _ _ _
      exact hX
    · exact Filter.Eventually.of_forall fun X h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have h2 := (cont_firstVar hs hW).continuousAt.eventually_lt continuousAt_const hF
  filter_upwards [h1, h2] with X a b
  exact ⟨a, b⟩

/-- 见证边未取到上界时与一阶条件矛盾。 -/
theorem witness_eq {s M : ℝ} (hs : 0 < s) {X : Points 7} {W : Points 7 → Points 7}
    {e0 e1 : Fin 7} (he : e0 < e1) (hM : codeM ≤ M) (hM1 : M < 1)
    (hcap : capMin (softExp s) M X) (hWt : Tangent X (W X))
    (hnc : ∀ i j : Fin 7, i < j → ¬ isC i j → ⟪X i, X j⟫ < codeM)
    (hneg : ∀ i j, i < j → isC i j → (i, j) ≠ (e0, e1) → edgeD X (W X) i j < 0)
    (hF : firstVar (softExp s) X (W X) < 0) : ⟪X e0, X e1⟫ = M := by
  by_contra hne
  have hlt : ⟪X e0, X e1⟫ < M := lt_of_le_of_ne (hcap.2.1 e0 e1 he) hne
  have hdiff : ∀ t, t < 1 → DifferentiableAt ℝ (softExp s) t := fun t _ =>
    (hasDerivAt_softExp hs.ne' t).differentiableAt
  have hfo := first_order hcap hM1 hdiff (W X) hWt (by
    intro i j hij heq
    by_cases hC : isC i j
    · by_cases hij' : (i, j) = (e0, e1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij'
        exact absurd heq hlt.ne
      · exact hneg i j hij hC hij'
    · exact absurd heq (ne_of_lt ((hnc i j hij hC).trans_le hM)))
  linarith

section main
variable {s : ℝ} (hs : 0 < s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hforce : ∀ v, Tangent optSeven v → sevenForce s v a b = 0)
include hs ha hb hforce

/-- 编码附近的约束极小者：北极边 `(0,1)` 与跨层边 `(1,2)` 取到上界。 -/
theorem base_eq : ∀ᶠ X in 𝓝 optSeven, ∀ M : ℝ, codeM ≤ M → M < 1 →
    capMin (softExp s) M X → ⟪X 0, X 1⟫ = M ∧ ⟪X 1, X 2⟫ = M := by
  obtain ⟨eN0, eN1, -⟩ := epsN_facts ha hb
  obtain ⟨eC0, eC1, -⟩ := epsC_facts ha hb
  have hN := near_witness hs.ne' (cont_edgeD_wN (epsN a b)) (wN_O eN0 eN1).2.1
    (firstVar_wN_O hforce ha hb)
  have hC := near_witness hs.ne' (cont_edgeD_wC (epsC a b)) (wC_O eC0 eC1).2.1
    (firstVar_wC_O hforce ha hb)
  filter_upwards [hN, hC, near_noncontact] with X h1 h2 h3 M hM hM1 hcap
  exact ⟨witness_eq hs (by decide) hM hM1 hcap (wN_tangent _ hcap.1.2) h3 h1.1 h1.2,
    witness_eq hs (by decide) hM hM1 hcap (wC_tangent _ hcap.1.2) h3 h2.1 h2.2⟩

/-- 编码附近的约束极小者九条接触边都取到上界。 -/
theorem all_eq : ∃ r > 0, ∀ X : Points 7, dist X optSeven < r → ∀ M : ℝ, codeM ≤ M → M < 1 →
    capMin (softExp s) M X →
      ⟪X 0, X 1⟫ = M ∧ ⟪X 0, X 3⟫ = M ∧ ⟪X 0, X 5⟫ = M ∧
      ⟪X 1, X 2⟫ = M ∧ ⟪X 2, X 3⟫ = M ∧ ⟪X 3, X 4⟫ = M ∧
      ⟪X 4, X 5⟫ = M ∧ ⟪X 5, X 6⟫ = M ∧ ⟪X 1, X 6⟫ = M := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (base_eq hs ha hb hforce)
  refine ⟨r, hr, fun X hX M hM hM1 hcap => ?_⟩
  set Qr := turnO (2 * Real.pi / 3) 1 sign_one
  set Qf := turnO 0 (-1) sign_neg_one
  have dr : ∀ Y : Points 7, dist (rel Qr rotP Y) optSeven = dist Y optSeven :=
    rel_dist rotP_bij rotO_O
  have df : ∀ Y : Points 7, dist (rel Qf refP Y) optSeven = dist Y optSeven :=
    rel_dist refP_bij refO_O
  have cr : ∀ Y : Points 7, capMin (softExp s) M Y → capMin (softExp s) M (rel Qr rotP Y) :=
    fun Y hY => rel_capMin rotP_bij hY
  have cf : ∀ Y : Points 7, capMin (softExp s) M Y → capMin (softExp s) M (rel Qf refP Y) :=
    fun Y hY => rel_capMin refP_bij hY
  -- 六个重新标号
  set X1 := rel Qr rotP X
  set X2 := rel Qr rotP X1
  set X3 := rel Qf refP X
  set X4 := rel Qr rotP X3
  set X5 := rel Qr rotP X4
  have e0 := hball (y := X) hX M hM hM1 hcap
  have e1 := hball (y := X1) (by rw [dr]; exact hX) M hM hM1 (cr X hcap)
  have e2 := hball (y := X2) (by rw [dr, dr]; exact hX) M hM hM1 (cr _ (cr X hcap))
  have e3 := hball (y := X3) (by rw [df]; exact hX) M hM hM1 (cf X hcap)
  have e4 := hball (y := X4) (by rw [dr, df]; exact hX) M hM hM1 (cr _ (cf X hcap))
  have e5 := hball (y := X5) (by rw [dr, dr, df]; exact hX) M hM hM1
    (cr _ (cr _ (cf X hcap)))
  simp only [X1, X2, X3, X4, X5, rel_inner] at e1 e2 e3 e4 e5
  simp only [rotP, refP, Matrix.cons_val] at e1 e2 e3 e4 e5
  refine ⟨e0.1, e1.1, e2.1, e0.2, ?_, e1.2, ?_, e2.2, e3.2⟩
  · rw [real_inner_comm]; exact e5.2
  · rw [real_inner_comm]; exact e4.2

end main

end Sphere.Work.M522
