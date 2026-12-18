import SphereTasks.Part3
import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Projective

noncomputable section
open Filter Set
open Classical
open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M566Work

abbrev P7 := Points 7
abbrev I7 := Fin 7

/-- The eight distinct inner products of `reference7`, as explicit numbers. -/
def valA : ℝ := -(1 + Real.sqrt 14) / 6
def valB : ℝ := (Real.sqrt 14 - 2) / 12
def valC : ℝ := (2 * Real.sqrt 14 - 3) / 18
def valD : ℝ := (15 - 2 * Real.sqrt 14) / 36
def valE : ℝ := (Real.sqrt 14 - 12 - Real.sqrt 770) / 72
def valF : ℝ := (-27 - 2 * Real.sqrt 14) / 36
def valQ : ℝ := (Real.sqrt 14 + Real.sqrt 770 - 12) / 72

lemma sqrt14_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
lemma sqrt14_nonneg : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
lemma sqrt14_lt_four : Real.sqrt 14 < 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt14_gt_three : (3 : ℝ) < Real.sqrt 14 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt14_gt_three_half : (7 / 2 : ℝ) < Real.sqrt 14 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt770_sq : Real.sqrt 770 ^ 2 = 770 := Real.sq_sqrt (by norm_num)
lemma sqrt770_nonneg : 0 ≤ Real.sqrt 770 := Real.sqrt_nonneg 770
lemma sqrt770_pos : 0 < Real.sqrt 770 := Real.sqrt_pos.mpr (by norm_num)
lemma lt_sqrt770_13sqrt14 : Real.sqrt 770 < 13 * Real.sqrt 14 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), sqrt770_sq]
  nlinarith [sqrt14_sq]
lemma sqrt14_lt_sqrt770 : Real.sqrt 14 < Real.sqrt 770 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), sqrt14_sq, sqrt770_sq]
  norm_num
lemma lt_sqrt770_7sqrt14 : 7 * Real.sqrt 14 < Real.sqrt 770 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), sqrt770_sq]
  nlinarith [sqrt14_sq]

lemma valF_lt_valA : valF < valA := by
  dsimp [valF, valA]; nlinarith [sqrt14_lt_four]
lemma valA_lt_valE : valA < valE := by
  dsimp [valA, valE]; nlinarith [lt_sqrt770_13sqrt14]
lemma valE_lt_neg_sixth : valE < -(1 / 6) := by
  dsimp [valE]; nlinarith [sqrt14_lt_sqrt770]
lemma neg_sixth_lt_valB : -(1 / 6) < valB := by
  dsimp [valB]; nlinarith [sqrt14_gt_three]
lemma valB_lt_valD : valB < valD := by
  dsimp [valB, valD]; nlinarith [sqrt14_lt_four]
lemma valD_lt_valC : valD < valC := by
  dsimp [valD, valC]; nlinarith [sqrt14_gt_three_half]
lemma valC_lt_valQ : valC < valQ := by
  dsimp [valC, valQ]; nlinarith [lt_sqrt770_7sqrt14]

lemma val_chain :
    valF < valA ∧ valA < valE ∧ valE < -(1/6) ∧ -(1/6) < valB ∧
    valB < valD ∧ valD < valC ∧ valC < valQ :=
  ⟨valF_lt_valA, valA_lt_valE, valE_lt_neg_sixth, neg_sixth_lt_valB,
    valB_lt_valD, valD_lt_valC, valC_lt_valQ⟩

/-- The constants defining `reference7`. -/
def A : ℝ := (1 + Real.sqrt 14) / 6
def B : ℝ := (2*A - 1) / 4
def M : ℝ := Real.sqrt (7/12)
def R : ℝ := Real.sqrt (1 - A^2)
def Z : ℝ := Real.sqrt (1 - B^2 - M^2)

lemma A_eq_refA : A = (1 + Real.sqrt 14) / 6 := rfl
lemma A_sq : A ^ 2 = (15 + 2 * Real.sqrt 14) / 36 := by
  dsimp [A]; field_simp; nlinarith [sqrt14_sq]
lemma B_eq : B = (Real.sqrt 14 - 2) / 12 := by
  dsimp [B, A]; field_simp; ring
lemma B_sq : B ^ 2 = (9 - 2 * Real.sqrt 14) / 72 := by
  rw [B_eq]; field_simp; nlinarith [sqrt14_sq]
lemma A_sq_le_one : A ^ 2 ≤ 1 := by rw [A_sq]; nlinarith [sqrt14_lt_four]
lemma R_sq : R ^ 2 = 1 - A ^ 2 := by dsimp [R]; exact Real.sq_sqrt (by linarith [A_sq_le_one])
lemma R_sq' : R ^ 2 = (21 - 2 * Real.sqrt 14) / 36 := by rw [R_sq, A_sq]; ring
lemma M_sq : M ^ 2 = 7 / 12 := by dsimp [M]; exact Real.sq_sqrt (by norm_num)
lemma Z_arg_nonneg : 0 ≤ 1 - B ^ 2 - M ^ 2 := by
  rw [B_sq, M_sq]; nlinarith [sqrt14_lt_four, sqrt14_nonneg]
lemma Z_sq : Z ^ 2 = 1 - B ^ 2 - M ^ 2 := by dsimp [Z]; exact Real.sq_sqrt Z_arg_nonneg
lemma Z_sq' : Z ^ 2 = (21 + 2 * Real.sqrt 14) / 72 := by rw [Z_sq, B_sq, M_sq]; ring
lemma R_nonneg : 0 ≤ R := Real.sqrt_nonneg _
lemma Z_nonneg : 0 ≤ Z := Real.sqrt_nonneg _
lemma M_nonneg : 0 ≤ M := Real.sqrt_nonneg _
lemma M_pos : 0 < M := Real.sqrt_pos.mpr (by norm_num)
lemma A_pos : 0 < A := by dsimp [A]; positivity
lemma B_pos : 0 < B := by rw [B_eq]; nlinarith [sqrt14_gt_three]
lemma B_lt_one : B < 1 := by rw [B_eq]; nlinarith [sqrt14_lt_four]
lemma R_pos : 0 < R := by
  apply Real.sqrt_pos.mpr
  rw [show 1 - A ^ 2 = (21 - 2 * Real.sqrt 14) / 36 by rw [A_sq]; ring]
  nlinarith [sqrt14_lt_four]
lemma Z_pos : 0 < Z := by
  apply Real.sqrt_pos.mpr
  rw [show 1 - B ^ 2 - M ^ 2 = (21 + 2 * Real.sqrt 14) / 72 by rw [B_sq, M_sq]; ring]
  nlinarith [sqrt14_nonneg]
lemma RZ : R * Z = Real.sqrt 770 / 72 := by
  have h770 : Real.sqrt 770 ^ 2 = 770 := Real.sq_sqrt (by norm_num)
  apply (sq_eq_sq₀ (mul_nonneg R_nonneg Z_nonneg) (by positivity)).mp
  rw [mul_pow, R_sq', Z_sq']; field_simp; nlinarith [h770, sqrt14_sq]
lemma AB : A * B = (12 - Real.sqrt 14) / 72 := by
  rw [B_eq]; dsimp [A]; field_simp; nlinarith [sqrt14_sq]

lemma valA_eq : valA = -A := by dsimp [valA, A]; ring
lemma valB_eq : valB = B := by rw [B_eq]; dsimp [valB]
lemma valC_eq : valC = 2 * A ^ 2 - 1 := by rw [valC, A_sq]; ring
lemma valD_eq : valD = 2 * (B ^ 2 + M ^ 2) - 1 := by rw [valD, B_sq, M_sq]; ring
lemma valF_eq : valF = 2 * B ^ 2 - 1 := by rw [valF, B_sq]; ring
lemma neg_AB : -A * B = (Real.sqrt 14 - 12) / 72 := by
  rw [show -A * B = -(A * B) by ring, AB]; ring
lemma valQ_eq : valQ = -A * B + R * Z := by rw [valQ, neg_AB, RZ]; ring
lemma valE_eq : valE = -A * B - R * Z := by rw [valE, neg_AB, RZ]; ring

lemma refPt0 : reference7 0 = xyz 1 0 0 := by simp [Sphere.reference7]
lemma refPt1 : reference7 1 = xyz (-A) 0 R := by
  simp [Sphere.reference7, A, R]
lemma refPt2 : reference7 2 = xyz (-A) 0 (-R) := by
  simp [Sphere.reference7, A, R]
lemma refPt3 : reference7 3 = xyz B M Z := by
  simp [Sphere.reference7, A, B, M, Z]
lemma refPt4 : reference7 4 = xyz B M (-Z) := by
  simp [Sphere.reference7, A, B, M, Z]
lemma refPt5 : reference7 5 = xyz B (-M) Z := by
  simp [Sphere.reference7, A, B, M, Z]
lemma refPt6 : reference7 6 = xyz B (-M) (-Z) := by
  simp [Sphere.reference7, A, B, M, Z]

lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

lemma inner_01 : ⟪reference7 0, reference7 1⟫ = valA := by
  rw [refPt0, refPt1, inner_xyz, valA_eq]; ring
lemma inner_02 : ⟪reference7 0, reference7 2⟫ = valA := by
  rw [refPt0, refPt2, inner_xyz, valA_eq]; ring
lemma inner_03 : ⟪reference7 0, reference7 3⟫ = valB := by
  rw [refPt0, refPt3, inner_xyz, valB_eq]; ring
lemma inner_04 : ⟪reference7 0, reference7 4⟫ = valB := by
  rw [refPt0, refPt4, inner_xyz, valB_eq]; ring
lemma inner_05 : ⟪reference7 0, reference7 5⟫ = valB := by
  rw [refPt0, refPt5, inner_xyz, valB_eq]; ring
lemma inner_06 : ⟪reference7 0, reference7 6⟫ = valB := by
  rw [refPt0, refPt6, inner_xyz, valB_eq]; ring
lemma inner_12 : ⟪reference7 1, reference7 2⟫ = valC := by
  rw [refPt1, refPt2, inner_xyz, valC_eq]; ring_nf; rw [R_sq]; ring
lemma inner_13 : ⟪reference7 1, reference7 3⟫ = valQ := by
  rw [refPt1, refPt3, inner_xyz, valQ_eq]; ring
lemma inner_14 : ⟪reference7 1, reference7 4⟫ = valE := by
  rw [refPt1, refPt4, inner_xyz, valE_eq]; ring
lemma inner_15 : ⟪reference7 1, reference7 5⟫ = valQ := by
  rw [refPt1, refPt5, inner_xyz, valQ_eq]; ring
lemma inner_16 : ⟪reference7 1, reference7 6⟫ = valE := by
  rw [refPt1, refPt6, inner_xyz, valE_eq]; ring
lemma inner_23 : ⟪reference7 2, reference7 3⟫ = valE := by
  rw [refPt2, refPt3, inner_xyz, valE_eq]; ring
lemma inner_24 : ⟪reference7 2, reference7 4⟫ = valQ := by
  rw [refPt2, refPt4, inner_xyz, valQ_eq]; ring
lemma inner_25 : ⟪reference7 2, reference7 5⟫ = valE := by
  rw [refPt2, refPt5, inner_xyz, valE_eq]; ring
lemma inner_26 : ⟪reference7 2, reference7 6⟫ = valQ := by
  rw [refPt2, refPt6, inner_xyz, valQ_eq]; ring
lemma inner_34 : ⟪reference7 3, reference7 4⟫ = valD := by
  rw [refPt3, refPt4, inner_xyz, valD_eq]; ring_nf; rw [Z_sq]; ring
lemma inner_35 : ⟪reference7 3, reference7 5⟫ = -(1 / 6) := by
  rw [refPt3, refPt5, inner_xyz]; ring_nf; rw [Z_sq, M_sq]; ring
lemma inner_36 : ⟪reference7 3, reference7 6⟫ = valF := by
  rw [refPt3, refPt6, inner_xyz, valF_eq]; ring_nf; rw [Z_sq]; ring
lemma inner_45 : ⟪reference7 4, reference7 5⟫ = valF := by
  rw [refPt4, refPt5, inner_xyz, valF_eq]; ring_nf; rw [Z_sq]; ring
lemma inner_46 : ⟪reference7 4, reference7 6⟫ = -(1 / 6) := by
  rw [refPt4, refPt6, inner_xyz]; ring_nf; rw [Z_sq, M_sq]; ring
lemma inner_56 : ⟪reference7 5, reference7 6⟫ = valD := by
  rw [refPt5, refPt6, inner_xyz, valD_eq]; ring_nf; rw [Z_sq]; ring

lemma qRef_eq_valQ : qRef = valQ := by
  dsimp [qRef, dGram]
  exact inner_13

/-- The eight inner-product groups of `reference7` (all 21 pairs). -/
def gA (X v : P7) : ℝ := edgeD X v 0 1 + edgeD X v 0 2
def gB (X v : P7) : ℝ := edgeD X v 0 3 + edgeD X v 0 4 + edgeD X v 0 5 + edgeD X v 0 6
def gC (X v : P7) : ℝ := edgeD X v 1 2
def gQ (X v : P7) : ℝ :=
  edgeD X v 1 3 + edgeD X v 1 5 + edgeD X v 2 4 + edgeD X v 2 6
def gE (X v : P7) : ℝ :=
  edgeD X v 1 4 + edgeD X v 1 6 + edgeD X v 2 3 + edgeD X v 2 5
def gD (X v : P7) : ℝ := edgeD X v 3 4 + edgeD X v 5 6
def gS (X v : P7) : ℝ := edgeD X v 3 5 + edgeD X v 4 6
def gF (X v : P7) : ℝ := edgeD X v 3 6 + edgeD X v 4 5

lemma ite_add_zero_eq (P : Prop) [Decidable P] (a b : ℝ) :
    (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) := by
  by_cases h : P <;> simp [h]

/-- `groupedD` splits into the eight inner-product groups. -/
lemma groupedD_eq_gsums (v : P7) (t : ℝ) :
    groupedD reference7 v t =
      (if valA = t then gA reference7 v else 0) +
      (if valB = t then gB reference7 v else 0) +
      (if valC = t then gC reference7 v else 0) +
      (if valQ = t then gQ reference7 v else 0) +
      (if valE = t then gE reference7 v else 0) +
      (if valD = t then gD reference7 v else 0) +
      (if (-(1/6) : ℝ) = t then gS reference7 v else 0) +
      (if valF = t then gF reference7 v else 0) := by
  unfold groupedD gA gB gC gQ gE gD gS gF
  simp only [Fin.sum_univ_seven, Finset.sum_filter, Finset.mem_univ, true_and]
  rw [inner_01, inner_02, inner_03, inner_04, inner_05, inner_06, inner_12,
    inner_13, inner_14, inner_15, inner_16, inner_23, inner_24, inner_25, inner_26,
    inner_34, inner_35, inner_36, inner_45, inner_46, inner_56]
  norm_num
  simp only [ite_add_zero_eq]
  ring

/-- Explicit design-velocity modes at `reference7` (from the proof of M322). -/
def base (a b m r z : ℝ) : P7 :=
  ![xyz 1 0 0, xyz (-a) 0 r, xyz (-a) 0 (-r),
    xyz b m z, xyz b m (-z), xyz b (-m) z, xyz b (-m) (-z)]

lemma reference_eq_base : reference7 = base A B M R Z := rfl

def speed (x y u p q t d f g h : ℝ) : P7 :=
  ![0, xyz x y u, xyz (-x) y u,
    xyz (p+q+t) (-y/2+d+f) (-u/2+g+h),
    xyz (p-q-t) (-y/2-d-f) (-u/2+g-h),
    xyz (-p+q-t) (-y/2+d-f) (-u/2-g-h),
    xyz (-p-q+t) (-y/2-d+f) (-u/2-g+h)]

def mode (a b m r z l j k : ℝ) : P7 :=
  speed (2*z*r*m*j) (2*m*z*l) (2*z*a*m*j)
    ((a+b)*z*l) ((a*(a+b)-r^2)*m*j) ((m^2-z^2)*k)
    (-b*m*k) ((z^2*a-b*(a*(a+b)-r^2))*j) (b*z*k) ((m^2-b*(a+b))*l)

def gain1 (a b m r z : ℝ) : ℝ := (2*m^2-a*(a+b))*z + r*(m^2-b*(a+b))
def gain2 (a b m r z : ℝ) : ℝ :=
  m*(a*(2*z^2-a*(a+b)+r^2) - (a-2*b)*(r*z))
def gain3 (a b m r z : ℝ) : ℝ := b*(r*z) - a*(m^2-z^2)
def signs (l j k : ℝ) : Fin 4 → ℝ := ![l+j+k, -l+j-k, l-j-k, -l-j+k]

lemma gains : 0 < R ∧ 0 < gain1 A B M R Z ∧ 0 < gain2 A B M R Z ∧ gain3 A B M R Z < 0 := by
  have ha : 0.79 < A ∧ A < 0.8 := by
    unfold A
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
    constructor <;> nlinarith [Real.sqrt_nonneg (14:ℝ)]
  have hb : 0.14 < B ∧ B < 0.15 := by unfold B; constructor <;> linarith
  have hm : M^2 = 7/12 := M_sq
  have hm' : 0 < M := M_pos
  have hr : R^2 = 1-A^2 := R_sq
  have hz : Z^2 = 1-B^2-M^2 := Z_sq
  have hr' : 0 < R := R_pos
  have hz' : 0 < Z := Z_pos
  have hab : A*(A+B) < 0.76 := by nlinarith [ha.1,ha.2,hb.2]
  have hzz : 0.39 < Z^2 ∧ Z^2 < 0.4 := by constructor <;> nlinarith [hb.1,hb.2]
  have hrr : 0.36 < R^2 ∧ R^2 < 0.4 := by constructor <;> nlinarith [ha.1,ha.2]
  have hrz : R*Z < 0.4 := by nlinarith [sq_nonneg (R-Z)]
  have hprod : 0 < R*Z := mul_pos hr' hz'
  unfold gain1 gain2 gain3
  refine ⟨hr',?_,mul_pos hm' ?_,?_⟩
  · exact add_pos (mul_pos (by linarith) hz')
      (mul_pos hr' (by nlinarith [ha.2,hb.1,hb.2]))
  · have h1 : 0.38 < 2*Z^2-A*(A+B)+R^2 := by linarith
    have h2 := mul_lt_mul_of_pos_right (show A-2*B < 0.52 by linarith) hprod
    nlinarith [ha.1,hrr.1,hzz.1]
  · have h1 : 0.18 < M^2-Z^2 := by linarith
    nlinarith [hb.2,ha.1]

section ModeVars
variable (a b m r z l j k : ℝ)

lemma speed_centered (x y u p q t d f g h : ℝ) : Centered (speed x y u p q t d f g h) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [speed, xyz, Fin.sum_univ_succ] <;> ring

lemma mode_tangent : Tangent (base a b m r z) (mode a b m r z l j k) := by
  intro i
  fin_cases i <;> simp [base, mode, speed, xyz, PiLp.inner_apply, Fin.sum_univ_succ] <;> ring

lemma mode_moment : dSecond (base a b m r z) (mode a b m r z l j k) = 0 := by
  funext i u
  fin_cases i <;> fin_cases u <;>
    simp [dSecond, base, mode, speed, xyz, Fin.sum_univ_succ] <;> ring

lemma mode_edge :
    (fun i => edgeD (base a b m r z) (mode a b m r z l j k) (activeRef i).1 (activeRef i).2) =
      signs (gain1 a b m r z * l) (gain2 a b m r z * j) (gain3 a b m r z * k) := by
  funext i
  fin_cases i <;> simp [edgeD, activeRef, base, mode, speed, xyz, PiLp.inner_apply,
    Fin.sum_univ_succ, signs, gain1, gain2, gain3] <;> ring

lemma mode_centered : Centered (mode a b m r z l j k) := by
  unfold mode
  exact speed_centered _ _ _ _ _ _ _ _ _ _

lemma mode_designVelocity : designVelocity (mode A B M R Z l j k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reference_eq_base]; exact mode_tangent A B M R Z l j k
  · exact mode_centered A B M R Z l j k
  · rw [reference_eq_base]; exact mode_moment A B M R Z l j k

/-- Every one of the four active-edge derivative variations: the explicit
basis modes have zero group sums on all eight inner-product groups. -/
lemma mode_group_sums (a b m r z l j k : ℝ) :
    gA (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gB (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gC (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gQ (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gE (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gD (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gS (base a b m r z) (mode a b m r z l j k) = 0 ∧
    gF (base a b m r z) (mode a b m r z l j k) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gA, gB, gC, gQ, gE, gD, gS, gF, edgeD, base, mode, speed, xyz,
      PiLp.inner_apply, Fin.sum_univ_succ] <;> ring

lemma mode_activeVariation (l j k : ℝ) :
    activeVariation (mode A B M R Z l j k) =
      signs (gain1 A B M R Z * l) (gain2 A B M R Z * j) (gain3 A B M R Z * k) := by
  unfold activeVariation
  rw [reference_eq_base]
  exact mode_edge A B M R Z l j k

lemma edgeD_add (X : P7) (v w : P7) (i j : Fin 7) :
    edgeD X (v + w) i j = edgeD X v i j + edgeD X w i j := by
  unfold edgeD
  change ⟪v i + w i, X j⟫ + ⟪X i, v j + w j⟫ = _
  rw [inner_add_left, inner_add_right]
  ring

lemma edgeD_smul (X : P7) (c : ℝ) (v : P7) (i j : Fin 7) :
    edgeD X (c • v) i j = c * edgeD X v i j := by
  unfold edgeD
  change ⟪c • v i, X j⟫ + ⟪X i, c • v j⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

lemma designVelocity_add {v w : P7} (hv : designVelocity v) (hw : designVelocity w) :
    designVelocity (v + w) := by
  rcases hv with ⟨hvt, hvc, hvs⟩
  rcases hw with ⟨hwt, hwc, hws⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change ⟪reference7 i, v i + w i⟫ = 0
    rw [inner_add_right, hvt i, hwt i, add_zero]
  · unfold Centered at hvc hwc ⊢
    change ∑ i : Fin 7, (v i + w i) = 0
    rw [Finset.sum_add_distrib, hvc, hwc, add_zero]
  · unfold dSecond at hvs hws ⊢
    funext a b
    have h1 := congrFun (congrFun hvs a) b
    have h2 := congrFun (congrFun hws a) b
    simp only [dSecond, Pi.zero_apply] at h1 h2 ⊢
    calc
      ∑ i : Fin 7, (reference7 i a * (v i + w i) b + (v i + w i) a * reference7 i b)
          = ∑ i : Fin 7, ((reference7 i a * v i b + v i a * reference7 i b) +
              (reference7 i a * w i b + w i a * reference7 i b)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [PiLp.add_apply]
                ring
      _ = 0 := by rw [Finset.sum_add_distrib, h1, h2, add_zero]

lemma designVelocity_smul (c : ℝ) {v : P7} (hv : designVelocity v) :
    designVelocity (c • v) := by
  rcases hv with ⟨hvt, hvc, hvs⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change ⟪reference7 i, c • v i⟫ = 0
    rw [real_inner_smul_right, hvt i, mul_zero]
  · unfold Centered at hvc ⊢
    change ∑ i : Fin 7, c • v i = 0
    rw [← Finset.smul_sum, hvc, smul_zero]
  · unfold dSecond at hvs ⊢
    funext a b
    have h1 := congrFun (congrFun hvs a) b
    simp only [dSecond, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    calc
      ∑ i : Fin 7, (reference7 i a * (c * v i b) + (c * v i a) * reference7 i b)
          = c * ∑ i : Fin 7, (reference7 i a * v i b + v i a * reference7 i b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = 0 := by rw [h1, mul_zero]

lemma designVelocity_sub {v w : P7} (hv : designVelocity v) (hw : designVelocity w) :
    designVelocity (v - w) := by
  have := designVelocity_add hv (designVelocity_smul (-1) hw)
  simpa [sub_eq_add_neg] using this

lemma activeVariation_add (v w : P7) :
    activeVariation (v + w) = activeVariation v + activeVariation w := by
  funext i
  simp only [activeVariation, Pi.add_apply]
  rw [edgeD_add]

lemma activeVariation_smul (c : ℝ) (v : P7) :
    activeVariation (c • v) = c • activeVariation v := by
  funext i
  simp only [activeVariation, Pi.smul_apply, smul_eq_mul]
  rw [edgeD_smul]

lemma groupedD_add (v w : P7) (t : ℝ) :
    groupedD reference7 (v + w) t = groupedD reference7 v t + groupedD reference7 w t := by
  unfold groupedD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [edgeD_add]

lemma groupedD_smul (c : ℝ) (v : P7) (t : ℝ) :
    groupedD reference7 (c • v) t = c * groupedD reference7 v t := by
  unfold groupedD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [edgeD_smul]

lemma groupedD_mode_zero (l j k : ℝ) (t : ℝ) :
    groupedD reference7 (mode A B M R Z l j k) t = 0 := by
  rw [groupedD_eq_gsums]
  have hg : gA reference7 (mode A B M R Z l j k) = 0 ∧
      gB reference7 (mode A B M R Z l j k) = 0 ∧
      gC reference7 (mode A B M R Z l j k) = 0 ∧
      gQ reference7 (mode A B M R Z l j k) = 0 ∧
      gE reference7 (mode A B M R Z l j k) = 0 ∧
      gD reference7 (mode A B M R Z l j k) = 0 ∧
      gS reference7 (mode A B M R Z l j k) = 0 ∧
      gF reference7 (mode A B M R Z l j k) = 0 := by
    rw [reference_eq_base]
    exact mode_group_sums A B M R Z l j k
  simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
    hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2]

lemma edgeD_rotational_zero {w : P7} (h : Rotational reference7 w) (i j : Fin 7) :
    edgeD reference7 w i j = 0 := by
  obtain ⟨Aop, hskew, hw⟩ := h
  unfold edgeD
  rw [hw i, hw j]
  exact hskew (reference7 i) (reference7 j)

lemma groupedD_rotational_zero {w : P7} (h : Rotational reference7 w) (t : ℝ) :
    groupedD reference7 w t = 0 := by
  rw [groupedD_eq_gsums]
  simp [gA, gB, gC, gQ, gE, gD, gS, gF, edgeD_rotational_zero h]

/-- Stationarity at `reference7` for every grouped potential: `groupedD` vanishes
on every design velocity. -/
lemma groupedD_designVelocity_zero (hM322 : M322) {v : P7} (hv : designVelocity v) (t : ℝ) :
    groupedD reference7 v t = 0 := by
  set z : Fin 4 → ℝ := activeVariation v with hzdef
  have hsum : ∑ i, z i = 0 := (hM322.1 v hv).1
  have hsum' : z 0 + z 1 + z 2 + z 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have hg1 : gain1 A B M R Z ≠ 0 := (gains.2.1).ne'
  have hg2 : gain2 A B M R Z ≠ 0 := (gains.2.2.1).ne'
  have hg3 : gain3 A B M R Z ≠ 0 := (gains.2.2.2).ne
  let c1 : ℝ := ((z 0 + z 2) / 2) / gain1 A B M R Z
  let c2 : ℝ := ((z 0 + z 1) / 2) / gain2 A B M R Z
  let c3 : ℝ := ((z 0 + z 3) / 2) / gain3 A B M R Z
  let m1 : P7 := mode A B M R Z 1 0 0
  let m2 : P7 := mode A B M R Z 0 1 0
  let m3 : P7 := mode A B M R Z 0 0 1
  let u : P7 := c1 • m1 + c2 • m2 + c3 • m3
  have hm1 : designVelocity m1 := mode_designVelocity 1 0 0
  have hm2 : designVelocity m2 := mode_designVelocity 0 1 0
  have hm3 : designVelocity m3 := mode_designVelocity 0 0 1
  have hu : designVelocity u := by
    refine designVelocity_add (designVelocity_add ?_ ?_) ?_
    · exact designVelocity_smul c1 hm1
    · exact designVelocity_smul c2 hm2
    · exact designVelocity_smul c3 hm3
  have hc1 : c1 * gain1 A B M R Z = (z 0 + z 2) / 2 := by
    dsimp [c1]; exact div_mul_cancel₀ _ hg1
  have hc2 : c2 * gain2 A B M R Z = (z 0 + z 1) / 2 := by
    dsimp [c2]; exact div_mul_cancel₀ _ hg2
  have hc3 : c3 * gain3 A B M R Z = (z 0 + z 3) / 2 := by
    dsimp [c3]; exact div_mul_cancel₀ _ hg3
  have hzu : activeVariation u = z := by
    funext i
    simp only [u, m1, m2, m3, activeVariation_add, activeVariation_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [mode_activeVariation 1 0 0, mode_activeVariation 0 1 0, mode_activeVariation 0 0 1]
    fin_cases i <;> simp [signs] <;> ring_nf
    all_goals
      rw [hc1, hc2, hc3]
      linarith [hsum']
  have hwv : designVelocity (v - u) := designVelocity_sub hv hu
  have hwzero : activeVariation (v - u) = 0 := by
    have hsub : activeVariation (v - u) = activeVariation v - activeVariation u := by
      have := activeVariation_add v (-u)
      have hneg : activeVariation (-u) = - activeVariation u := by
        simpa using activeVariation_smul (-1) u
      simpa [sub_eq_add_neg] using this.trans (by rw [hneg])
    rw [hsub, hzu, sub_self]
  have hrot : Rotational reference7 (v - u) := (hM322.1 (v - u) hwv).2 (fun k => congrFun hwzero k)
  have hgm1 : groupedD reference7 m1 t = 0 := groupedD_mode_zero 1 0 0 t
  have hgm2 : groupedD reference7 m2 t = 0 := groupedD_mode_zero 0 1 0 t
  have hgm3 : groupedD reference7 m3 t = 0 := groupedD_mode_zero 0 0 1 t
  have hgu : groupedD reference7 u t = 0 := by
    simp only [u, groupedD_add, groupedD_smul, hgm1, hgm2, hgm3, mul_zero, add_zero]
  have hgw : groupedD reference7 (v - u) t = 0 := groupedD_rotational_zero hrot t
  have hsplit : groupedD reference7 v t =
      groupedD reference7 (u + (v - u)) t := by
    congr 1; abel
  rw [hsplit, groupedD_add, hgu, hgw, add_zero]

end ModeVars

/-- The derivative of `dSecond` in the velocity variable. -/
lemma dSecond_add (X : P7) (v w : P7) (a b : Fin 3) :
    dSecond X (v + w) a b = dSecond X v a b + dSecond X w a b := by
  unfold dSecond
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change X i a * (v i + w i) b + (v i + w i) a * X i b =
    (X i a * v i b + v i a * X i b) + (X i a * w i b + w i a * X i b)
  simp only [PiLp.add_apply]
  ring

lemma dSecond_smul (X : P7) (c : ℝ) (v : P7) (a b : Fin 3) :
    dSecond X (c • v) a b = c * dSecond X v a b := by
  unfold dSecond
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change X i a * (c • v i) b + (c • v i) a * X i b =
    c * (X i a * v i b + v i a * X i b)
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- The linear constraint map whose kernel is the space of design velocities. -/
def Jmap : P7 →ₗ[ℝ] ((Fin 7 → ℝ) × E × (Fin 3 → Fin 3 → ℝ)) where
  toFun v := (fun i => ⟪reference7 i, v i⟫, ∑ i, v i, dSecond reference7 v)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      change ⟪reference7 i, v i + w i⟫ = ⟪reference7 i, v i⟫ + ⟪reference7 i, w i⟫
      rw [inner_add_right]
    · simp [Finset.sum_add_distrib]
    · funext a b
      change dSecond reference7 (v + w) a b =
        dSecond reference7 v a b + dSecond reference7 w a b
      rw [dSecond_add]
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      change ⟪reference7 i, c • v i⟫ = c * ⟪reference7 i, v i⟫
      rw [real_inner_smul_right]
    · simp [Finset.smul_sum]
    · funext a b
      change dSecond reference7 (c • v) a b = c * dSecond reference7 v a b
      rw [dSecond_smul]

lemma Jmap_eq_zero_iff (v : P7) : Jmap v = 0 ↔ designVelocity v := by
  constructor
  · intro h
    have h1 : (fun i => ⟪reference7 i, v i⟫) = 0 := congrArg Prod.fst h
    have h2 : (∑ i, v i) = 0 := congrArg (fun x => x.2.1) h
    have h3 : dSecond reference7 v = 0 := congrArg (fun x => x.2.2) h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have := congrFun h1 i
      simpa using this
    · simpa [Centered] using h2
    · simpa using h3
  · rintro ⟨ht, hc, hs⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      change ⟪reference7 i, v i⟫ = 0
      exact ht i
    · change (∑ i, v i) = 0
      exact hc
    · change dSecond reference7 v = 0
      exact hs

/-- A linear map on a finite-dimensional space is bounded. -/
lemma exists_bound_linearMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖f v‖ ≤ C * ‖v‖ := by
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  let F : V →L[ℝ] W := ⟨f, hf⟩
  exact ⟨‖F‖, norm_nonneg _, fun v => F.le_opNorm v⟩

lemma edgeD_sub (X : P7) (v w : P7) (i j : Fin 7) :
    edgeD X (v - w) i j = edgeD X v i j - edgeD X w i j := by
  have h := edgeD_add X v (-w) i j
  have hneg : edgeD X (-w) i j = - edgeD X w i j := by
    have := edgeD_smul X (-1) w i j
    simpa using this
  simpa [sub_eq_add_neg, hneg] using h

/-- The edge-difference functional as a linear map in the velocity. -/
def edgeDLin (i j : Fin 7) : P7 →ₗ[ℝ] ℝ where
  toFun v := edgeD reference7 v i j
  map_add' v w := edgeD_add reference7 v w i j
  map_smul' c v := edgeD_smul reference7 c v i j

/-- Uniform factor bound for weight functions with bounded coefficients. -/
lemma uniform_weight_factor_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Fin 7 × Fin 7 → ℝ) (W : ℝ), 0 ≤ W →
      (∀ p, |c p| ≤ W) →
      (∀ w : P7, Jmap w = 0 → ∑ p : Fin 7 × Fin 7, c p * edgeD reference7 w p.1 p.2 = 0) →
      ∀ v : P7,
        |∑ p : Fin 7 × Fin 7, c p * edgeD reference7 v p.1 p.2| ≤ C * W * ‖Jmap v‖ := by
  obtain ⟨T, hT⟩ := Jmap.rangeRestrict.exists_rightInverse_of_surjective
    Jmap.range_rangeRestrict
  obtain ⟨CT, hCT0, hCT⟩ := exists_bound_linearMap T
  have hedge : ∀ p : Fin 7 × Fin 7, ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ v : P7, |edgeD reference7 v p.1 p.2| ≤ Cp * ‖v‖ := by
    intro p
    obtain ⟨Cp, hCp0, hCp⟩ := exists_bound_linearMap (edgeDLin p.1 p.2)
    refine ⟨Cp, hCp0, fun v => ?_⟩
    simpa [edgeDLin] using hCp v
  choose Cp hCp0 hCp using hedge
  let Ce : ℝ := ∑ p : Fin 7 × Fin 7, Cp p
  have hCe0 : 0 ≤ Ce := Finset.sum_nonneg fun p _ => hCp0 p
  refine ⟨Ce * CT, mul_nonneg hCe0 hCT0, fun c W hW hc hL v => ?_⟩
  let y : Jmap.range := ⟨Jmap v, ⟨v, rfl⟩⟩
  have h1 : Jmap.rangeRestrict (T y) = y := by
    have hh := congrArg (fun f : Jmap.range →ₗ[ℝ] Jmap.range => f y) hT
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hh
  have hTy : Jmap (T y) = Jmap v := by
    have := congrArg Subtype.val h1
    simpa [y] using this
  have hvsub : v - T y ∈ LinearMap.ker Jmap := by
    rw [LinearMap.mem_ker, map_sub, hTy, sub_self]
  have hLsub := hL _ hvsub
  have hLv : ∑ p : Fin 7 × Fin 7, c p * edgeD reference7 v p.1 p.2 =
      ∑ p : Fin 7 × Fin 7, c p * edgeD reference7 (T y) p.1 p.2 := by
    have hsplit : ∑ p : Fin 7 × Fin 7, c p * edgeD reference7 (v - T y) p.1 p.2 =
        ∑ p : Fin 7 × Fin 7, c p * edgeD reference7 v p.1 p.2 -
          ∑ p : Fin 7 × Fin 7, c p * edgeD reference7 (T y) p.1 p.2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [edgeD_sub]
      ring
    linarith
  rw [hLv]
  have hbound : |∑ p : Fin 7 × Fin 7, c p * edgeD reference7 (T y) p.1 p.2|
      ≤ Ce * W * ‖T y‖ := by
    calc
      |∑ p : Fin 7 × Fin 7, c p * edgeD reference7 (T y) p.1 p.2|
          ≤ ∑ p : Fin 7 × Fin 7, |c p * edgeD reference7 (T y) p.1 p.2| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : Fin 7 × Fin 7, |c p| * |edgeD reference7 (T y) p.1 p.2| := by
            refine Finset.sum_congr rfl fun p _ => abs_mul _ _
      _ ≤ ∑ p : Fin 7 × Fin 7, W * (Cp p * ‖T y‖) := by
            refine Finset.sum_le_sum fun p _ => ?_
            exact mul_le_mul (hc p) (hCp p (T y)) (abs_nonneg _) hW
      _ = Ce * W * ‖T y‖ := by
            dsimp [Ce]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
  refine hbound.trans ?_
  have hTy' : ‖T y‖ ≤ CT * ‖Jmap v‖ := by
    have h := hCT y
    simpa [y] using h
  have hnonneg : 0 ≤ Ce * W := mul_nonneg hCe0 hW
  calc Ce * W * ‖T y‖ ≤ Ce * W * (CT * ‖Jmap v‖) := by gcongr
    _ = Ce * CT * W * ‖Jmap v‖ := by ring

/-- The 21 unordered pairs of seven points. -/
def pairs7 : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2)

lemma mem_pairs7 {p : Fin 7 × Fin 7} : p ∈ pairs7 ↔ p.1 < p.2 := by
  simp [pairs7]

lemma sum_pairs7_eq_double (f : Fin 7 → Fin 7 → ℝ) :
    ∑ p ∈ pairs7, f p.1 p.2 =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f i j := by
  simp only [pairs7, Finset.sum_filter, Fintype.sum_prod_type]

lemma activeRef_injective : Function.Injective activeRef := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [activeRef] at h ⊢

lemma activeRef_lt (k : Fin 4) : (activeRef k).1 < (activeRef k).2 := by
  fin_cases k <;> decide

def isActive (i j : Fin 7) : Prop := (i, j) ∈ Set.range activeRef

lemma isActive_iff_exists (i j : Fin 7) :
    isActive i j ↔ ∃ k : Fin 4, activeRef k = (i, j) := Iff.rfl

lemma activeRef_mem_pairs (k : Fin 4) : activeRef k ∈ pairs7 := by
  rw [mem_pairs7]; exact activeRef_lt k

/-- Active pairs are precisely the pairs with inner product `qRef`. -/
lemma active_iff_dGram_eq (hM320 : M320) {i j : Fin 7} (hij : i < j) :
    dGram reference7 i j = qRef ↔ isActive i j := by
  have h := hM320.2.2.2.2.2.2.2 i j hij
  simpa [dGram, isActive] using h

/-- On a design velocity, any weight depending only on the inner product gives
zero weighted edge derivative. -/
lemma weighted_innerValue_zero (hM322 : M322) {w : P7} (hw : designVelocity w)
    (φ : ℝ → ℝ) :
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      φ (dGram reference7 i j) * edgeD reference7 w i j = 0 := by
  have hgrp : ∀ t : ℝ, groupedD reference7 w t = 0 :=
    fun t => groupedD_designVelocity_zero hM322 hw t
  rw [← sum_pairs7_eq_double]
  let g : Fin 7 × Fin 7 → ℝ := fun p => dGram reference7 p.1 p.2
  rw [← Finset.sum_fiberwise_of_maps_to (s := pairs7) (t := pairs7.image g)
    (g := g) (fun i hi => Finset.mem_image_of_mem g hi)
    (fun p => φ (dGram reference7 p.1 p.2) * edgeD reference7 w p.1 p.2)]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hsplit : ∑ p ∈ pairs7.filter (fun p => g p = t),
      φ (dGram reference7 p.1 p.2) * edgeD reference7 w p.1 p.2 =
      φ t * ∑ p ∈ pairs7.filter (fun p => g p = t), edgeD reference7 w p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpt : g p = t := (Finset.mem_filter.mp hp).2
    change dGram reference7 p.1 p.2 = t at hpt
    rw [hpt]
  rw [hsplit]
  have hgd : ∑ p ∈ pairs7.filter (fun p => g p = t), edgeD reference7 w p.1 p.2 =
      groupedD reference7 w t := by
    have hfilter : ∑ p ∈ pairs7.filter (fun p => g p = t), edgeD reference7 w p.1 p.2 =
        ∑ p ∈ pairs7, if g p = t then edgeD reference7 w p.1 p.2 else 0 := by
      rw [Finset.sum_filter]
    have hR : groupedD reference7 w t =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          (if dGram reference7 i j = t then edgeD reference7 w i j else 0) := by
      unfold groupedD
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : ⟪reference7 i, reference7 j⟫ = t <;>
        simp [dGram, h1, h2]
    rw [hfilter, hR,
      ← sum_pairs7_eq_double (fun i j =>
        if dGram reference7 i j = t then edgeD reference7 w i j else 0)]
  rw [hgd, hgrp t, mul_zero]

/-- The uniform strict gap between active and inactive inner products of
`reference7`. -/
lemma inactive_gap (hM320 : M320) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin 7, i < j → ¬ isActive i j →
      dGram reference7 i j ≤ qRef - δ := by
  let S : Finset (Fin 7 × Fin 7) :=
    pairs7.filter (fun p => ¬ isActive p.1 p.2)
  have hmem01 : (0, 1) ∈ S := by
    rw [Finset.mem_filter, mem_pairs7]
    refine ⟨by decide, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k <;> simp [activeRef] at hk
  have hne : S.Nonempty := ⟨(0, 1), hmem01⟩
  let gap : Fin 7 × Fin 7 → ℝ := fun p => qRef - dGram reference7 p.1 p.2
  obtain ⟨p0, hp0S, hmin⟩ := Finset.exists_min_image S gap hne
  have hmaxle : MaxLe reference7 qRef := hM320.2.2.2.1.1
  have hpos : 0 < gap p0 := by
    have hp := (Finset.mem_filter.mp hp0S).1
    have hir := mem_pairs7.mp hp
    have hna := (Finset.mem_filter.mp hp0S).2
    have hne' : dGram reference7 p0.1 p0.2 ≠ qRef := by
      intro h
      exact hna ((active_iff_dGram_eq hM320 hir).mp h)
    have hlt : dGram reference7 p0.1 p0.2 < qRef :=
      lt_of_le_of_ne (hmaxle p0.1 p0.2 hir) hne'
    dsimp [gap]; linarith
  refine ⟨gap p0, hpos, fun i j hij hna => ?_⟩
  have hijS : (i, j) ∈ S := by
    rw [Finset.mem_filter, mem_pairs7]
    exact ⟨hij, hna⟩
  have := hmin (i, j) hijS
  dsimp [gap] at this
  linarith

/-- The active-edge weight function. -/
def cActive (p : Fin 7 × Fin 7) : ℝ :=
  if isActive p.1 p.2 then 1 else 0

lemma abs_cActive_le_one (p : Fin 7 × Fin 7) : |cActive p| ≤ 1 := by
  unfold cActive
  split_ifs <;> norm_num

lemma weighted_cActive (v : P7) :
    ∑ p : Fin 7 × Fin 7, cActive p * edgeD reference7 v p.1 p.2 =
      ∑ k : Fin 4, activeVariation v k := by
  unfold cActive
  let S : Finset (Fin 7 × Fin 7) := Finset.univ.image activeRef
  have hS : S = Finset.univ.image activeRef := rfl
  have hcond : ∀ p : Fin 7 × Fin 7, isActive p.1 p.2 ↔ p ∈ S := by
    intro p
    simp [S, isActive, Prod.ext_iff, eq_comm]
  have h1 : ∑ p : Fin 7 × Fin 7, (if isActive p.1 p.2 then (1 : ℝ) else 0) *
        edgeD reference7 v p.1 p.2 =
      ∑ p ∈ S, edgeD reference7 v p.1 p.2 := by
    have hstep : ∑ p : Fin 7 × Fin 7, (if isActive p.1 p.2 then (1 : ℝ) else 0) *
        edgeD reference7 v p.1 p.2 =
        ∑ p : Fin 7 × Fin 7, if p ∈ S then edgeD reference7 v p.1 p.2 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : isActive p.1 p.2
      · have hpS : p ∈ S := (hcond p).mp h
        simp [h, hpS]
      · have hpS : p ∉ S := fun hh => h ((hcond p).mpr hh)
        simp [h, hpS]
    rw [hstep]
    rw [← Finset.sum_filter]
    simp
  rw [h1]
  rw [Finset.sum_image]
  · rfl
  · intro a _ b _ h
    exact activeRef_injective h

lemma weighted_cActive_zero (hM322 : M322) {w : P7} (hw : designVelocity w) :
    ∀ w' : P7, Jmap w' = 0 →
      ∑ p : Fin 7 × Fin 7, cActive p * edgeD reference7 w' p.1 p.2 = 0 := by
  intro w' hw'
  have hwv : designVelocity w' := (Jmap_eq_zero_iff w').mp hw'
  rw [weighted_cActive]
  exact (hM322.1 w' hwv).1

/-- The partition of the energy exponential sum into active and inactive pairs. -/
def Esum (H : ℝ) (X : P7) : ℝ :=
  ∑ p ∈ pairs7, Real.exp (H * (dGram X p.1 p.2 - qRef))

lemma energy_designForce_eq (H : ℝ) (X : P7) :
    Energy (dot (designForce H)) X = Esum H X / H := by
  unfold Energy dot designForce cappedPot Esum
  rw [← sum_pairs7_eq_double]
  simp only [zero_add, one_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dGram]
  ring

/-- M325 facts used below. -/
lemma reference_unit (hM320 : M320) : UnitPoints reference7 := hM320.1.2

lemma reference_design2 (hM320 : M320) : IsDesign2 reference7 := hM320.2.1

lemma reference_maxLe (hM320 : M320) : MaxLe reference7 qRef :=
  hM320.2.2.2.1.1

lemma reference_design7 (hM325 : M325) : design7 reference7 := hM325.1

lemma maxDot_ge_qRef (hM325 : M325) {X : P7} (hx : design7 X) :
    qRef ≤ maxDot X := (hM325.2.2.1 X hx).1

lemma maxDot_eq_qRef_iff (hM325 : M325) {X : P7} (hx : design7 X) :
    maxDot X = qRef ↔ shape X = shape reference7 := (hM325.2.2.1 X hx).2

lemma linear_bound_data (hM325 : M325) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ X : P7, design7 X →
      dist (shape X) (shape reference7) < r →
        qRef + c * dist (shape X) (shape reference7) ≤ maxDot X :=
  hM325.2.2.2

lemma inner_finite7 (X : P7) : (InnerValues X).Finite := by
  refine (Set.finite_range fun a : Fin 7 × Fin 7 => ⟪X a.1, X a.2⟫).subset ?_
  rintro x ⟨i, j, _, rfl⟩
  exact ⟨(i, j), rfl⟩

lemma maxDot_bounds {X : P7} {q : ℝ} (h : MaxEq X q) :
    (∀ i j : Fin 7, i < j → ⟪X i, X j⟫ ≤ q) ∧ maxDot X = q := by
  refine ⟨h.1, ?_⟩
  refine le_antisymm (csSup_le ⟨q, h.2⟩ ?_) (le_csSup (inner_finite7 X).bddAbove h.2)
  rintro t ⟨i, j, hij, rfl⟩
  exact h.1 i j hij

lemma max_shape {X Y : P7} (h : shape X = shape Y) : maxDot X = maxDot Y := by
  have hsub : ∀ {A B : P7}, shape A = shape B → InnerValues A ⊆ InnerValues B := by
    intro A B hAB
    obtain ⟨Q, σ, hq⟩ := (shape_eq_iff _ _).mp hAB
    rintro t ⟨i, j, hij, rfl⟩
    rw [hq, hq, Q.inner_map_map]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hgt
    · exact ⟨_, _, hlt, rfl⟩
    · exact ⟨_, _, hgt, real_inner_comm _ _⟩
  exact congrArg sSup (Set.Subset.antisymm (hsub h) (hsub h.symm))

lemma design_form7 (X : P7)
    (hd : ∀ a b : Fin 3, (∑ i : Fin 7, X i a * X i b) =
      if a = b then (7 : ℝ)/3 else 0)
    (u v : E) :
    ∑ i : Fin 7, ⟪X i, u⟫ * ⟪X i, v⟫ = (7 : ℝ)/3 * ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have ht (b : Fin 3) :
      ∑ i : Fin 7, X i a * u a * (X i b * v b) =
        (if a = b then (7 : ℝ)/3 else 0) * (u a * v b) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [ht, ite_mul]

lemma isotropic7 {Q : O} {σ : Equiv.Perm (Fin 7)} {X : P7} (hx : design7 X) :
    design7 (fun i => Q (X (σ i))) := by
  refine ⟨fun i => (Q.norm_map _).trans (hx.1 (σ i)), ?_, ?_⟩
  · change ∑ i : Fin 7, Q (X (σ i)) = 0
    rw [← map_sum, Equiv.sum_comp, hx.2.1, map_zero]
  intro a b
  let e := EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3)
  let f (i : Fin 7) := ⟪X i, Q.symm (e a 1)⟫ * ⟪X i, Q.symm (e b 1)⟫
  have he (i : Fin 7) (j : Fin 3) : ⟪X i, Q.symm (e j 1)⟫ = Q (X i) j := by
    rw [← Q.inner_map_map, Q.apply_symm_apply]
    simp [e, EuclideanSpace.inner_single_right]
  have hd : ∑ i : Fin 7, f (σ i) = (7 : ℝ)/3 * ⟪e a 1, e b 1⟫ := by
    rw [Equiv.sum_comp]
    unfold f
    rw [design_form7 X hx.2.2, Q.symm.inner_map_map]
  simp only [f, he] at hd
  rw [hd]
  by_cases h : a = b <;> simp [e, EuclideanSpace.inner_single_right, h]

/-- Every design is within the quotient distance of a conjugate of `reference7`
with identity permutation. -/
lemma match_ref7 (X : P7) (hx : design7 X) :
    ∃ Y : P7, design7 Y ∧ shape Y = shape X ∧
      ∀ i, ‖Y i - reference7 i‖ ≤ dist (shape X) (shape reference7) := by
  obtain ⟨Q, σ, hq⟩ := (shape_dist_le_iff reference7 X dist_nonneg).mp le_rfl
  refine ⟨fun i => Q (X (σ i)), isotropic7 hx, (shape_eq_iff _ _).mpr ⟨Q, σ, fun _ => rfl⟩, ?_⟩
  intro i
  rw [norm_sub_rev, dist_comm]
  exact hq i

/-- `Y = near v d` lies on the design manifold to first order. -/
def near7 (v : P7) (d : ℝ) : P7 := fun i => reference7 i + d • v i

lemma near_radial (hM320 : M320) {Y v : P7} {d : ℝ} (hd : d ≠ 0)
    (hdY : Y = near7 v d) (hY : design7 Y) (i : Fin 7) :
    2 * ⟪reference7 i, v i⟫ + d * ‖v i‖^2 = 0 := by
  have hu : ‖reference7 i‖ = 1 := reference_unit hM320 i
  have hYunit : ‖Y i‖ = 1 := hY.1 i
  have hs : ‖reference7 i + d • v i‖ ^ 2 = 1 := by
    have := congrArg (fun z : E => ‖z‖ ^ 2) (congrFun hdY i)
    simpa [near7, hYunit] using this.symm
  rw [norm_add_sq_real, hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right] at hs
  have hd0 : d * (2 * ⟪reference7 i, v i⟫ + d * ‖v i‖^2) = 0 := by linarith
  exact (mul_eq_zero.mp hd0).resolve_left hd

lemma near_centered (hM320 : M320) {Y v : P7} {d : ℝ} (hd : d ≠ 0)
    (hdY : Y = near7 v d) (hY : design7 Y) : Centered v := by
  have he : Centered Y := hY.2.1
  have hr : Centered reference7 := (reference_design2 hM320).1
  unfold Centered at he hr ⊢
  have h := he
  rw [hdY] at h
  simp only [near7, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, hr, zero_add] at h
  exact (smul_eq_zero.mp h).resolve_left hd

lemma near_second (hM320 : M320) {Y v : P7} {d : ℝ} (hd : d ≠ 0)
    (hdY : Y = near7 v d) (hY : design7 Y) (a b : Fin 3) :
    dSecond reference7 v a b + d * (∑ i : Fin 7, v i a * v i b) = 0 := by
  have hy := hY.2.2 a b
  have hr := (reference_design2 hM320).2 a b
  have h := hy.trans hr.symm
  rw [hdY] at h
  have hh : d * (dSecond reference7 v a b + d * (∑ i : Fin 7, v i a * v i b)) = 0 := by
    rw [← sub_eq_zero.mpr h]
    unfold dSecond
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [near7, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact (mul_eq_zero.mp hh).resolve_left hd

lemma sum_pairs7_eq_half (g : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, g i j = g j i) :
    ∑ p ∈ pairs7, g p.1 p.2 =
      (1/2) * ∑ i : Fin 7, ∑ j : Fin 7, if i = j then 0 else g i j := by
  rw [sum_pairs7_eq_double]
  have h1 : ∀ i : Fin 7,
      ∑ j : Fin 7, (if i = j then (0 : ℝ) else g i j) =
        (∑ j : Fin 7, if i < j then g i j else 0) +
        (∑ j : Fin 7, if j < i then g i j else 0) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · have hnot : ¬ j < i := not_lt.mpr h.le
      have hne : i ≠ j := ne_of_lt h
      simp [h, hnot, hne]
    · simp
    · have hnot : ¬ i < j := not_lt.mpr h.le
      have hne : i ≠ j := ne_of_gt h
      simp [h, hnot, hne]
  have hswap : ∑ i : Fin 7, ∑ j : Fin 7, (if j < i then g i j else 0) =
      ∑ i : Fin 7, ∑ j : Fin 7, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h, hsym j i]
  have hdouble : ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then (0 : ℝ) else g i j) =
      2 * ∑ i : Fin 7, ∑ j : Fin 7, (if i < j then g i j else 0) := by
    calc
      ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then (0 : ℝ) else g i j)
          = ∑ i : Fin 7, ((∑ j : Fin 7, if i < j then g i j else 0) +
              (∑ j : Fin 7, if j < i then g i j else 0)) := by
                simp_rw [h1]
      _ = (∑ i : Fin 7, ∑ j : Fin 7, if i < j then g i j else 0) +
            (∑ i : Fin 7, ∑ j : Fin 7, if j < i then g i j else 0) := by
              rw [Finset.sum_add_distrib]
      _ = 2 * ∑ i : Fin 7, ∑ j : Fin 7, (if i < j then g i j else 0) := by
              rw [hswap]; ring
  have hfilter : ∑ i : Fin 7, ∑ j : Fin 7, (if i < j then g i j else 0) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hdouble, hfilter]
  ring

lemma sum_pairs7_perm {g : Fin 7 → Fin 7 → ℝ} (hsym : ∀ i j, g i j = g j i)
    (σ : Equiv.Perm (Fin 7)) :
    ∑ p ∈ pairs7, g (σ p.1) (σ p.2) = ∑ p ∈ pairs7, g p.1 p.2 := by
  have hsym' : ∀ i j, g (σ i) (σ j) = g (σ j) (σ i) := fun i j => hsym _ _
  rw [sum_pairs7_eq_half (fun i j => g (σ i) (σ j)) hsym', sum_pairs7_eq_half g hsym]
  congr 1
  have hdiag : ∀ i j : Fin 7, (σ i = σ j) ↔ (i = j) := by
    intro i j; constructor
    · intro h; exact σ.injective h
    · intro h; rw [h]
  have hstep : ∑ i : Fin 7, ∑ j : Fin 7,
        (if i = j then (0 : ℝ) else g (σ i) (σ j)) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        (if σ i = σ j then (0 : ℝ) else g (σ i) (σ j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h, hdiag i j]
  rw [hstep]
  let H : Fin 7 → Fin 7 → ℝ := fun i j => if i = j then 0 else g i j
  have houter : ∑ i : Fin 7, ∑ j : Fin 7, H (σ i) (σ j) = ∑ i : Fin 7, ∑ j : Fin 7, H i j := by
    calc
      ∑ i : Fin 7, ∑ j : Fin 7, H (σ i) (σ j)
          = ∑ i : Fin 7, (fun i => ∑ j : Fin 7, H i (σ j)) (σ i) := rfl
      _ = ∑ i : Fin 7, ∑ j : Fin 7, H i (σ j) :=
            Equiv.sum_comp σ (fun i => ∑ j : Fin 7, H i (σ j))
      _ = ∑ i : Fin 7, ∑ j : Fin 7, H i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Equiv.sum_comp σ (fun j : Fin 7 => H i j)
  exact houter

/-- Energy depends only on the quotient shape. -/
lemma energy_shape_eq (f : ℝ → ℝ) {X Y : P7} (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q, σ, hq⟩ := (shape_eq_iff X Y).mp h
  have hX : Energy (dot f) X = ∑ p ∈ pairs7, f ⟪Y (σ p.1), Y (σ p.2)⟫ := by
    unfold Energy dot
    rw [← sum_pairs7_eq_double]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hq p.1, hq p.2, Q.inner_map_map]
  have hY : Energy (dot f) Y = ∑ p ∈ pairs7, f ⟪Y p.1, Y p.2⟫ := by
    unfold Energy dot
    rw [← sum_pairs7_eq_double]
  rw [hX, hY]
  exact sum_pairs7_perm (g := fun i j : Fin 7 => f ⟪Y i, Y j⟫)
    (fun i j => congrArg f (real_inner_comm (Y i) (Y j)).symm) σ

lemma exp_ge_quadratic (t : ℝ) : 1 + t + (max t 0)^2 / 2 ≤ Real.exp t := by
  by_cases ht : 0 ≤ t
  · have hmax : max t 0 = t := max_eq_left ht
    rw [hmax]
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    have hval : ∑ i ∈ Finset.range 3, t ^ i / (i.factorial : ℝ) = 1 + t + t^2/2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have hmax : max t 0 = 0 := max_eq_right (le_of_not_ge ht)
    rw [hmax]
    have := Real.add_one_le_exp t
    linarith

lemma exp_sub_bound (t : ℝ) (ht : |t| ≤ 1) : t - t^2 ≤ Real.exp t - 1 := by
  have h := Real.abs_exp_sub_one_sub_id_le ht
  have hle : -(t^2) ≤ Real.exp t - 1 - t := (abs_le.mp h).1
  linarith

lemma dGram_near (v : P7) (d : ℝ) (i j : Fin 7) :
    dGram (near7 v d) i j =
      dGram reference7 i j + d * edgeD reference7 v i j + d^2 * dGram v i j := by
  unfold near7 dGram edgeD
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

lemma dGram_near_self (v : P7) (d : ℝ) :
    dGram (near7 v d) = fun i j =>
      dGram reference7 i j + d * edgeD reference7 v i j + d^2 * dGram v i j := by
  funext i j; exact dGram_near v d i j

lemma edgeD_unit_bound (hM320 : M320) {v : P7} (hv : ∀ i, ‖v i‖ ≤ 1)
    (i j : Fin 7) : |edgeD reference7 v i j| ≤ 2 := by
  unfold edgeD
  have h1 : |⟪v i, reference7 j⟫| ≤ 1 := by
    calc |⟪v i, reference7 j⟫| ≤ ‖v i‖ * ‖reference7 j‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (hv i) (le_of_eq (reference_unit hM320 j)) (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  have h2 : |⟪reference7 i, v j⟫| ≤ 1 := by
    calc |⟪reference7 i, v j⟫| ≤ ‖reference7 i‖ * ‖v j‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (le_of_eq (reference_unit hM320 i)) (hv j) (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  calc |⟪v i, reference7 j⟫ + ⟪reference7 i, v j⟫|
      ≤ |⟪v i, reference7 j⟫| + |⟪reference7 i, v j⟫| := abs_add_le _ _
    _ ≤ 2 := by linarith

lemma dGram_unit_bound {v : P7} (hv : ∀ i, ‖v i‖ ≤ 1) (i j : Fin 7) :
    |dGram v i j| ≤ 1 := by
  unfold dGram
  calc |⟪v i, v j⟫| ≤ ‖v i‖ * ‖v j‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (hv i) (hv j) (norm_nonneg _) zero_le_one
    _ = 1 := by ring

lemma coord_abs_le_norm (x : E) (a : Fin 3) : |x a| ≤ ‖x‖ := by
  let e : E := EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3) a 1
  have he : ⟪x, e⟫ = x a := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [← he]
  calc |⟪x, e⟫| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ = ‖x‖ := by
      rw [show ‖e‖ = 1 by
        dsimp [e]
        rw [EuclideanSpace.single, PiLp.norm_single]
        simp]
      ring

lemma exists_max_pair (X : P7) :
    ∃ p ∈ pairs7, dGram X p.1 p.2 = maxDot X := by
  have hne : pairs7.Nonempty := ⟨(0, 1), mem_pairs7.mpr (by decide)⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image pairs7 (fun p => dGram X p.1 p.2) hne
  refine ⟨p, hp, ?_⟩
  change dGram X p.1 p.2 = sSup (InnerValues X)
  apply le_antisymm
  · apply le_csSup (inner_finite7 X).bddAbove
    exact ⟨p.1, p.2, mem_pairs7.mp hp, rfl⟩
  · apply csSup_le
    · exact ⟨dGram X p.1 p.2, p.1, p.2, mem_pairs7.mp hp, rfl⟩
    · rintro t ⟨i, j, hij, rfl⟩
      exact hmax (i, j) (mem_pairs7.mpr hij)

lemma norm_Jmap_le_of_parts (v : P7) (C : ℝ) (hC : 0 ≤ C)
    (hr : ‖(fun i : Fin 7 => ⟪reference7 i, v i⟫)‖ ≤ C)
    (hs : ‖(∑ i : Fin 7, v i)‖ ≤ C)
    (hd : ‖dSecond reference7 v‖ ≤ C) : ‖Jmap v‖ ≤ C := by
  change ‖((fun i : Fin 7 => ⟪reference7 i, v i⟫),
    (∑ i : Fin 7, v i), (dSecond reference7 v))‖ ≤ C
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le hr (max_le hs hd)

lemma Jmap_near_bound (hM320 : M320) {v : P7} {d : ℝ} (hdpos : 0 < d)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hY : design7 (near7 v d)) :
    ‖Jmap v‖ ≤ 70 * d := by
  have hdne : d ≠ 0 := hdpos.ne'
  have hYeq : near7 v d = near7 v d := rfl
  have hrad : ‖(fun i : Fin 7 => ⟪reference7 i, v i⟫)‖ ≤ 70 * d := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    have h := near_radial hM320 hdne hYeq hY i
    have hsq : ‖v i‖^2 ≤ 1 := by
      have h0 := hv i
      nlinarith [norm_nonneg (v i)]
    have heq : ⟪reference7 i, v i⟫ = -(d/2) * ‖v i‖^2 := by linarith
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    have : (d/2) * ‖v i‖^2 ≤ d/2 := by nlinarith [sq_nonneg ‖v i‖]
    nlinarith [show 0 ≤ d by linarith]
  have hsum : ‖(∑ i : Fin 7, v i)‖ ≤ 70 * d := by
    have hc := near_centered hM320 hdne hYeq hY
    unfold Centered at hc
    rw [hc, norm_zero]
    positivity
  have hsec : ‖dSecond reference7 v‖ ≤ 70 * d := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro b
    rw [Real.norm_eq_abs]
    have h := near_second hM320 hdne hYeq hY a b
    have hsum_bound : |∑ i : Fin 7, v i a * v i b| ≤ 7 := by
      calc |∑ i : Fin 7, v i a * v i b|
          ≤ ∑ i : Fin 7, |v i a * v i b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 7, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have ha : |v i a| ≤ 1 := le_trans (coord_abs_le_norm (v i) a) (hv i)
              have hb : |v i b| ≤ 1 := le_trans (coord_abs_le_norm (v i) b) (hv i)
              nlinarith [abs_nonneg (v i a), abs_nonneg (v i b)]
        _ = 7 := by simp
    have heq : dSecond reference7 v a b = -(d * ∑ i : Fin 7, v i a * v i b) := by linarith
    rw [heq, abs_neg, abs_mul, abs_of_nonneg hdpos.le]
    nlinarith [abs_nonneg (∑ i : Fin 7, v i a * v i b)]
  exact norm_Jmap_le_of_parts v (70*d) (by positivity) hrad hsum hsec

/-- Weight function for the energy of `designForce H`, extended by zero off `pairs7`. -/
def cHf (H : ℝ) (p : Fin 7 × Fin 7) : ℝ :=
  if p.1 < p.2 then Real.exp (H * (dGram reference7 p.1 p.2 - qRef)) else 0

lemma sum_all_ite_lt (F : Fin 7 → Fin 7 → ℝ) :
    ∑ p : Fin 7 × Fin 7, (if p.1 < p.2 then F p.1 p.2 else 0) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), F i j := by
  rw [← sum_pairs7_eq_double]
  have h : ∑ p : Fin 7 × Fin 7, (if p.1 < p.2 then F p.1 p.2 else 0) =
      ∑ p : Fin 7 × Fin 7, if p ∈ pairs7 then F p.1 p.2 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < p.2 <;> simp [hp, mem_pairs7]
  rw [h]
  rw [← Finset.sum_filter]
  simp

lemma weighted_cHf_eq_double (H : ℝ) (v : P7) :
    ∑ p : Fin 7 × Fin 7, cHf H p * edgeD reference7 v p.1 p.2 =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        Real.exp (H * (dGram reference7 i j - qRef)) * edgeD reference7 v i j := by
  unfold cHf
  have h1 : ∀ p : Fin 7 × Fin 7,
      (if p.1 < p.2 then Real.exp (H * (dGram reference7 p.1 p.2 - qRef)) else 0) *
        edgeD reference7 v p.1 p.2 =
      (if p.1 < p.2 then Real.exp (H * (dGram reference7 p.1 p.2 - qRef)) *
        edgeD reference7 v p.1 p.2 else 0) := by
    intro p; split_ifs <;> ring
  simp only [h1]
  exact sum_all_ite_lt (fun i j => Real.exp (H * (dGram reference7 i j - qRef)) *
    edgeD reference7 v i j)

lemma weighted_cHf_zero (hM322 : M322) (H : ℝ) :
    ∀ w : P7, Jmap w = 0 →
      ∑ p : Fin 7 × Fin 7, cHf H p * edgeD reference7 w p.1 p.2 = 0 := by
  intro w hw
  have hwv : designVelocity w := (Jmap_eq_zero_iff w).mp hw
  rw [weighted_cHf_eq_double]
  exact weighted_innerValue_zero hM322 hwv (fun t => Real.exp (H * (t - qRef)))

lemma abs_cHf_le_one (hM320 : M320) {H : ℝ} (hH : 0 ≤ H) (p : Fin 7 × Fin 7) :
    |cHf H p| ≤ 1 := by
  unfold cHf
  by_cases hp : p.1 < p.2
  · simp only [hp, if_true, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have hle : dGram reference7 p.1 p.2 ≤ qRef := reference_maxLe hM320 p.1 p.2 hp
    nlinarith
  · simp [hp]

/-- The monotonicity of the exponential gives an exact mean-value bound. -/
lemma exp_sub_exp_eq (a b : ℝ) :
    Real.exp b - Real.exp a = Real.exp a * (Real.exp (b - a) - 1) := by
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero]

lemma exp_sub_exp_ge_linear {a b : ℝ} (hb : b - a ≤ 1) (hb2 : -1 ≤ b - a) :
    Real.exp b - Real.exp a ≥ Real.exp a * ((b - a) - (b - a)^2) := by
  rw [exp_sub_exp_eq]
  have habs : |b - a| ≤ 1 := abs_le.mpr ⟨hb2, hb⟩
  have h := exp_sub_bound (b - a) habs
  have he := Real.exp_pos a
  nlinarith [mul_le_mul_of_nonneg_left h he.le]

end M566Work
end Sphere.Proofs
