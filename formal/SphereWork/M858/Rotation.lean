import SphereWork.M858.Geom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Axis rotations in three-space and analyticity facts for M858. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-- The cross product with a fixed vector `w`, written explicitly in
coordinates. -/
def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

lemma skew_spin (w x y : E) : ⟪spin w x, y⟫ + ⟪x, spin w y⟫ = 0 := by
  simp [spin, xyz, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

lemma spin_apply_coords (w x : E) :
    spin w x = xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0) := rfl

@[simp] lemma spin_self (w : E) : spin w w = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin, xyz] <;> ring

lemma spin_skew_apply (w x y : E) : ⟪spin w x, y⟫ = -⟪x, spin w y⟫ := by
  have h := skew_spin w x y
  linarith

lemma spin_dot_spin (u x y : E) :
    ⟪spin u x, spin u y⟫ = ⟪u,u⟫ * ⟪x,y⟫ - ⟪u,x⟫ * ⟪u,y⟫ := by
  rw [Cap.coord_inner (spin u x) (spin u y), Cap.coord_inner u u,
    Cap.coord_inner x y, Cap.coord_inner u x, Cap.coord_inner u y]
  simp [spin_apply_coords, xyz]
  ring

lemma inner_spin_self_left (u x : E) : ⟪u, spin u x⟫ = 0 := by
  rw [Cap.coord_inner u (spin u x)]
  simp [spin_apply_coords, xyz]
  ring

lemma spin_inner_self_right (u x : E) : ⟪spin u x, u⟫ = 0 := by
  rw [real_inner_comm, inner_spin_self_left]

/-- The rank-one map `x ↦ ⟪u,x⟫ • u`. -/
def projU (u : E) : E →ₗ[ℝ] E where
  toFun x := ⟪u, x⟫ • u
  map_add' x y := by simp [inner_add_right, add_smul]
  map_smul' c x := by simp [real_inner_smul_right, mul_smul]

@[simp] lemma projU_apply (u x : E) : projU u x = ⟪u, x⟫ • u := rfl

/-- Rodrigues rotation around axis `u` by angle `θ`. -/
def rotAxis (u : E) (θ : ℝ) : E →ₗ[ℝ] E :=
  (Real.cos θ) • LinearMap.id + (Real.sin θ) • spin u + (1 - Real.cos θ) • projU u

@[simp] lemma rotAxis_apply (u : E) (θ : ℝ) (x : E) :
    rotAxis u θ x =
      Real.cos θ • x + Real.sin θ • spin u x + ((1 - Real.cos θ) * ⟪u, x⟫) • u := by
  simp only [rotAxis, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, projU_apply]
  rw [smul_smul]

@[simp] lemma rotAxis_zero (u : E) : rotAxis u 0 = LinearMap.id := by
  ext x
  simp [rotAxis_apply]

lemma rotAxis_fixes (u : E) (hu : ‖u‖ = 1) (θ : ℝ) : rotAxis u θ u = u := by
  rw [rotAxis_apply]
  simp only [spin_self, smul_zero, add_zero]
  have h : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [h]
  module

/-- Rotation by a unit axis preserves inner products. -/
lemma rotAxis_inner (u : E) (hu : ‖u‖ = 1) (θ : ℝ) (x y : E) :
    ⟪rotAxis u θ x, rotAxis u θ y⟫ = ⟪x, y⟫ := by
  have hd : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [rotAxis_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [spin_dot_spin, spin_skew_apply u x y]
  simp only [spin_inner_self_right, inner_spin_self_left]
  rw [real_inner_comm y u, real_inner_comm x u, hd]
  ring_nf
  linear_combination (⟪x, y⟫ - ⟪x, u⟫ * ⟪y, u⟫) * hcs


lemma spin_add_first (u v x : E) : spin (u + v) x = spin u x + spin v x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin, xyz] <;> ring

lemma spin_smul_first (c : ℝ) (u x : E) : spin (c • u) x = c • spin u x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin, xyz] <;> ring

lemma spin_spin_apply (a b : E) :
    spin (spin a b) a = ⟪a,a⟫ • b - ⟪a,b⟫ • a := by
  rw [Cap.coord_inner a a, Cap.coord_inner a b]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin, xyz] <;> ring

lemma spin_eq_zero_iff_parallel {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    spin a b = 0 → b = a ∨ b = -a := by
  intro h0
  have hsq : ⟪spin a b, spin a b⟫ = 0 := by rw [h0]; simp
  rw [spin_dot_spin, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb] at hsq
  norm_num at hsq
  have hc2 : ⟪a, b⟫ ^ 2 = 1 := by linarith
  have hc : ⟪a, b⟫ = 1 ∨ ⟪a, b⟫ = -1 := by
    have h := sq_eq_one_iff.mp hc2
    exact h
  rcases hc with hc | hc
  · left
    have hnorm : ‖b - a‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, ha, hb]
      nlinarith [real_inner_comm b a, hc]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (b - a)]))
  · right
    have hnorm : ‖b + a‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, ha, hb]
      nlinarith [real_inner_comm b a, hc]
    have : b + a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b + a)])
    exact eq_neg_of_add_eq_zero_left this

lemma exists_cos_sin_eq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg c, sq_nonneg s]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc.1 hc.2, ?_⟩
    have hsin := Real.sin_arccos c
    -- sin(arccos c) = sqrt (1-c^2) = s
    have hsq : Real.sqrt (1 - c ^ 2) = s := by
      have : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [this, Real.sqrt_sq hs]
    rw [hsin, hsq]
  · push_neg at hs
    refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc.1 hc.2], ?_⟩
    have hsin := Real.sin_arccos c
    have hsq : Real.sqrt (1 - c ^ 2) = -s := by
      have : 1 - c ^ 2 = (-s) ^ 2 := by ring_nf; linarith
      rw [this, Real.sqrt_sq (by linarith)]
    rw [Real.sin_neg, hsin, hsq]
    ring

lemma norm_xyz_of_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : ‖xyz a b c‖ = 1 := by
  have hsq : ‖xyz a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Cap.coord_inner]
    simp [xyz]
    ring
  have hn := norm_nonneg (xyz a b c)
  have hsq1 : ‖xyz a b c‖ ^ 2 = 1 := by rw [hsq, h]
  nlinarith

lemma exists_unit_perp (a : E) : ∃ u : E, ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 := by
  by_cases h : a 0 * a 0 + a 1 * a 1 = 0
  · have ha01 : a 0 = 0 ∧ a 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    refine ⟨xyz 1 0 0, ?_, ?_⟩
    · exact norm_xyz_of_sq (a := 1) (b := 0) (c := 0) (by norm_num)
    · rw [Cap.coord_inner]
      simp [xyz, ha01.1, ha01.2]
  · have hpos : 0 < a 0 * a 0 + a 1 * a 1 := by
      apply lt_of_le_of_ne _ (Ne.symm h)
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    let v : E := xyz (a 1) (-(a 0)) 0
    have hv_ne : v ≠ 0 := by
      intro hv
      have h0 := congrArg (fun z : E => z 0) hv
      have h1 := congrArg (fun z : E => z 1) hv
      simp [v, xyz] at h0 h1
      nlinarith
    have hv_inner : ⟪v, a⟫ = 0 := by
      rw [Cap.coord_inner]
      simp [v, xyz]
      ring
    let u : E := ‖v‖⁻¹ • v
    refine ⟨u, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    · simp [u, real_inner_smul_left, hv_inner]

/-- Any two unit vectors are related by an axis rotation. -/
lemma exists_rotAxis_eq (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ (u : E) (θ : ℝ), ‖u‖ = 1 ∧ rotAxis u θ a = b := by
  by_cases hba : b = a
  · refine ⟨xyz 0 0 1, 0, ?_, ?_⟩
    · exact norm_xyz_of_sq (a := 0) (b := 0) (c := 1) (by norm_num)
    · rw [hba, rotAxis_zero]; rfl
  · by_cases hneg : b = -a
    · obtain ⟨u, hu, hua⟩ := exists_unit_perp a
      refine ⟨u, Real.pi, hu, ?_⟩
      rw [rotAxis_apply]
      have hua' : ⟪u, a⟫ = 0 := hua
      simp only [hua', mul_zero, zero_smul, add_zero, Real.cos_pi, Real.sin_pi]
      rw [hneg]
      simp
    · -- non-collinear case
      have hc_abs : |⟪a, b⟫| < 1 := by
        have hle := abs_real_inner_le_norm a b
        rw [ha, hb, one_mul] at hle
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hsq : ⟪spin a b, spin a b⟫ = 0 := by
          rw [spin_dot_spin, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb]
          norm_num
          nlinarith [sq_abs ⟪a, b⟫]
        have hspin0 : spin a b = 0 := by
          have : ‖spin a b‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq]; exact hsq
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (spin a b)])
        rcases spin_eq_zero_iff_parallel ha hb hspin0 with h | h
        · exact hba h
        · exact hneg h
      have hcs : ⟪a, b⟫ ^ 2 + ‖spin a b‖ ^ 2 = 1 := by
        have hsq : ‖spin a b‖ ^ 2 = ⟪spin a b, spin a b⟫ := (real_inner_self_eq_norm_sq (spin a b)).symm
        rw [hsq, spin_dot_spin, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb]
        ring
      have hs_pos : 0 < ‖spin a b‖ := by
        by_contra hle
        push_neg at hle
        have h0 : ‖spin a b‖ = 0 := le_antisymm hle (norm_nonneg _)
        have hspin0 : spin a b = 0 := norm_eq_zero.mp h0
        rcases spin_eq_zero_iff_parallel ha hb hspin0 with h | h
        · exact hba h
        · exact hneg h
      have hunit : ‖‖spin a b‖⁻¹ • spin a b‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (spin a b))), inv_mul_cancel₀ hs_pos.ne']
      obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq (c := ⟪a, b⟫) (s := ‖spin a b‖) hcs
      let u : E := ‖spin a b‖⁻¹ • spin a b
      refine ⟨u, θ, hunit, ?_⟩
      have hua : ⟪u, a⟫ = 0 := by
        simp [u, real_inner_smul_left, spin_inner_self_right]
      have hspin_u_a : spin u a = ‖spin a b‖⁻¹ • (b - ⟪a, b⟫ • a) := by
        calc
          spin u a = ‖spin a b‖⁻¹ • spin (spin a b) a := by
            simp [u, spin_smul_first]
          _ = ‖spin a b‖⁻¹ • (⟪a, a⟫ • b - ⟪a, b⟫ • a) := by rw [spin_spin_apply]
          _ = ‖spin a b‖⁻¹ • (b - ⟪a, b⟫ • a) := by
            rw [real_inner_self_eq_norm_sq, ha]; norm_num
      rw [rotAxis_apply]
      simp only [hua, mul_zero, zero_smul, add_zero]
      rw [hcos, hsin, hspin_u_a, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      abel

/-- A skew linear map taking a unit vector `u` to any tangent vector `w`. -/
lemma exists_skew_apply {u w : E} (hu : ‖u‖ = 1) (hw : ⟪u, w⟫ = 0) :
    ∃ S : E →ₗ[ℝ] E, (∀ x y, ⟪S x, y⟫ + ⟪x, S y⟫ = 0) ∧ S u = w := by
  refine ⟨spin (spin u w), ?_, ?_⟩
  · intro x y
    have h1 := skew_spin (spin u w) x y
    -- iterating skew_spin for spin is already the defining identity
    exact h1
  · calc
      spin (spin u w) u = ⟪u, u⟫ • w - ⟪u, w⟫ • u := spin_spin_apply u w
      _ = w := by
        rw [real_inner_self_eq_norm_sq, hu, hw]
        simp

lemma analyticAt_rotAxis_coord (u x : E) (i : Fin 3) (θ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (rotAxis u t x) i) θ := by
  have hcos : AnalyticAt ℝ Real.cos θ := Real.analyticAt_cos
  have hsin : AnalyticAt ℝ Real.sin θ := Real.analyticAt_sin
  have hfun : (fun t : ℝ => (rotAxis u t x) i) =
      fun t => Real.cos t * x i + Real.sin t * (spin u x) i +
        (1 - Real.cos t) * ⟪u, x⟫ * u i := by
    funext t
    rw [rotAxis_apply]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xyz]
  rw [hfun]
  exact (((hcos.mul analyticAt_const).add (hsin.mul analyticAt_const)).add
    (((analyticAt_const.sub hcos).mul analyticAt_const).mul analyticAt_const))

end Sphere.Proofs.M858Work
