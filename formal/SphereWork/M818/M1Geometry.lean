import SphereWork.M818.M2Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818M2

namespace Sphere.Proofs.M818M1

def rr : ℝ := Real.sqrt 2 / 2
def cc : Fin 8 → ℝ := ![1, rr, 0, -rr, -1, -rr, 0, rr]
def ss : Fin 8 → ℝ := ![0, rr, 1, rr, 0, -rr, -1, -rr]
def cc3 : Fin 8 → ℝ := ![1, -rr, 0, rr, -1, rr, 0, -rr]
def ss3 : Fin 8 → ℝ := ![0, rr, -1, rr, 0, -rr, 1, -rr]
def eta : Fin 8 → ℝ := ![1, -1, 1, -1, 1, -1, 1, -1]
def origOfCyc : Fin 8 → Fin 8 := ![0, 4, 1, 5, 2, 6, 3, 7]
def cycOfOrig : Fin 8 → Fin 8 := ![0, 2, 4, 6, 1, 3, 5, 7]
def add4 (j : Fin 8) : Fin 8 := ⟨(j.val + 4) % 8, by omega⟩

def Xc (q : ℝ) (j : Fin 8) : E :=
  xyz (Real.sqrt (1 - q) * cc j) (Real.sqrt (1 - q) * ss j) (eta j * Real.sqrt q)
def ec (j : Fin 8) : E := xyz (-(ss j)) (cc j) 0
def bc (q : ℝ) (j : Fin 8) : E :=
  xyz (-(Real.sqrt q * cc j)) (-(Real.sqrt q * ss j)) (eta j * Real.sqrt (1 - q))

lemma rr_sq : rr ^ 2 = 1 / 2 := by
  unfold rr
  have h : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

lemma Xc_eq_explicit (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin 8) :
    Xc q j = explicitAntiprism q (origOfCyc j) := by
  fin_cases j <;> simp [Xc, explicitAntiprism, origOfCyc, cc, ss, eta, rr, xyz]

lemma inner_Xc_formula (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : Fin 8) :
    ⟪Xc q j, Xc q k⟫ = (1 - q) * (cc j * cc k + ss j * ss k) + eta j * eta k * q := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hsR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  rw [Xc, Xc, inner_xyz]
  ring_nf
  rw [hs, hsR]
  ring

lemma cc_sq_add (j : Fin 8) : cc j ^ 2 + ss j ^ 2 = 1 := by
  fin_cases j <;> simp [cc, ss] <;> rw [rr_sq] <;> norm_num

lemma eta_sq (j : Fin 8) : eta j ^ 2 = 1 := by
  fin_cases j <;> simp [eta]

lemma inner_Xc_ec (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin 8) :
    ⟪Xc q j, ec j⟫ = 0 := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hsR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  rw [Xc, ec, inner_xyz]
  ring_nf

lemma inner_Xc_bc (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin 8) :
    ⟪Xc q j, bc q j⟫ = 0 := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hsR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  rw [Xc, bc, inner_xyz]
  ring_nf
  linear_combination (Real.sqrt q * Real.sqrt (1 - q)) * (eta_sq j - cc_sq_add j)

lemma inner_ec_ec (j : Fin 8) : ⟪ec j, ec j⟫ = 1 := by
  rw [ec, inner_xyz]
  nlinarith [cc_sq_add j]

lemma inner_bc_bc (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin 8) :
    ⟪bc q j, bc q j⟫ = 1 := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hsR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hcc := cc_sq_add j
  have he := eta_sq j
  rw [bc, inner_xyz]
  ring_nf
  rw [hs, hsR]
  nlinarith [hcc, he]

lemma inner_ec_bc (q : ℝ) (j : Fin 8) : ⟪ec j, bc q j⟫ = 0 := by
  rw [ec, bc, inner_xyz]
  ring

lemma Xc_norm (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin 8) :
    ‖Xc q j‖ = 1 := by
  have h := inner_Xc_formula q hq0 hq1 j j
  have hcc := cc_sq_add j
  have he := eta_sq j
  have h2 : ‖Xc q j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h]
    nlinarith [hcc, he]
  nlinarith [norm_nonneg (Xc q j), h2]

-- test reconstruction statement
lemma antiPeriodic_repr (u : Fin 8 → ℝ) (hu : ∀ j, u (add4 j) = -u j) :
    let a1 := u 0 / 2 + rr * (u 1 - u 3) / 2
    let b1 := u 2 / 2 + rr * (u 1 + u 3) / 2
    let a3 := u 0 / 2 - rr * (u 1 - u 3) / 2
    let b3 := -u 2 / 2 + rr * (u 1 + u 3) / 2
    ∀ j, u j = a1 * cc j + b1 * ss j + a3 * cc3 j + b3 * ss3 j := by
  intro a1 b1 a3 b3 j
  have h0 : u 4 = -u 0 := by simpa [add4] using hu 0
  have h1 : u 5 = -u 1 := by simpa [add4] using hu 1
  have h2 : u 6 = -u 2 := by simpa [add4] using hu 2
  have h3 : u 7 = -u 3 := by simpa [add4] using hu 3
  have hr := rr_sq
  fin_cases j <;> dsimp only [a1, b1, a3, b3] <;>
    simp [cc, ss, cc3, ss3, h0, h1, h2, h3] <;> ring_nf <;> rw [hr] <;> ring

lemma basis_decomp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin 8) (v : E) :
    v = ⟪v, Xc q j⟫ • Xc q j + ⟪v, ec j⟫ • ec j + ⟪v, bc q j⟫ • bc q j := by
  let fam : Fin 3 → E := ![Xc q j, ec j, bc q j]
  have hXX : ⟪Xc q j, Xc q j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, Xc_norm q hq0 hq1 j]
    norm_num
  have h01 : ⟪Xc q j, ec j⟫ = 0 := inner_Xc_ec q hq0 hq1 j
  have h02 : ⟪Xc q j, bc q j⟫ = 0 := inner_Xc_bc q hq0 hq1 j
  have h10 : ⟪ec j, Xc q j⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪bc q j, Xc q j⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h11 : ⟪ec j, ec j⟫ = 1 := inner_ec_ec j
  have h12 : ⟪ec j, bc q j⟫ = 0 := inner_ec_bc q j
  have h21 : ⟪bc q j, ec j⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h22 : ⟪bc q j, bc q j⟫ = 1 := inner_bc_bc q hq0 hq1 j
  have hon : Orthonormal ℝ fam := by
    rw [orthonormal_iff_ite]
    intro i k
    fin_cases i <;> fin_cases k
    · simpa [fam] using hXX
    · simpa [fam] using h01
    · simpa [fam] using h02
    · simpa [fam] using h10
    · simpa [fam] using h11
    · simpa [fam] using h12
    · simpa [fam] using h20
    · simpa [fam] using h21
    · simpa [fam] using h22
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fam) := by
    have hli := hon.linearIndependent
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E := by
      simp [E]
    have htop := hli.span_eq_top_of_card_eq_finrank hcard
    rw [htop]
  let b : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hon hspan
  have hrepr := b.sum_repr' v
  have hsum : ∑ i : Fin 3, ⟪b i, v⟫ • b i =
      ⟪v, Xc q j⟫ • Xc q j + ⟪v, ec j⟫ • ec j + ⟪v, bc q j⟫ • bc q j := by
    simp only [Fin.sum_univ_three]
    simp [b, fam, real_inner_comm]
  rw [hsum] at hrepr
  exact hrepr.symm

lemma cycOfOrig_origOfCyc (j : Fin 8) : cycOfOrig (origOfCyc j) = j := by
  fin_cases j <;> rfl

lemma origOfCyc_cycOfOrig (i : Fin 8) : origOfCyc (cycOfOrig i) = i := by
  fin_cases i <;> rfl

lemma Xc_antiprism (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin 8) :
    antiprism q i = Xc q (cycOfOrig i) := by
  rw [antiprism_eq_explicit hq0]
  have h := Xc_eq_explicit q hq0 hq1 (cycOfOrig i)
  rw [origOfCyc_cycOfOrig] at h
  exact h.symm

lemma swapHalf_origOfCyc_add4 (j : Fin 8) :
    swapHalf (origOfCyc j) = origOfCyc (add4 j) := by
  fin_cases j <;> rfl

lemma halfTurn_z_apply (x : E) :
    halfTurn (xyz 0 0 1) x = xyz (-x 0) (-x 1) (x 2) := by
  rw [halfTurn, inner_eq_sum_fin3]
  simp [xyz]
  ext i
  fin_cases i <;> simp [xyz] <;> ring

lemma Xc_add4 (q : ℝ) (j : Fin 8) :
    Xc q (add4 j) = halfTurn (xyz 0 0 1) (Xc q j) := by
  rw [halfTurn_z_apply]
  fin_cases j <;> ext k <;> fin_cases k <;> simp [Xc, add4, cc, ss, eta, xyz]

lemma ec_add4 (j : Fin 8) : ec (add4 j) = - ec j := by
  fin_cases j <;> ext k <;> fin_cases k <;> simp [ec, add4, cc, ss, xyz]

lemma bc_add4 (q : ℝ) (j : Fin 8) :
    bc q (add4 j) = halfTurn (xyz 0 0 1) (bc q j) := by
  rw [halfTurn_z_apply]
  fin_cases j <;> ext k <;> fin_cases k <;> simp [bc, add4, cc, ss, eta, xyz]

lemma HZ_ec (j : Fin 8) :
    halfTurn (xyz 0 0 1) (ec j) = ec (add4 j) := by
  rw [ec_add4, halfTurn_z_apply]
  fin_cases j <;> ext k <;> fin_cases k <;> simp [ec, add4, cc, ss, xyz]

lemma HZ_inner (x y : E) :
    ⟪halfTurn (xyz 0 0 1) x, halfTurn (xyz 0 0 1) y⟫ = ⟪x, y⟫ := by
  rw [halfTurn_z_apply, halfTurn_z_apply, inner_eq_sum_fin3, inner_eq_sum_fin3]
  simp [xyz]

lemma odd_coeff_anti (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (v : Points 8) (hvtan : Tangent (antiprism q) v) (hodd : OddVelocity v) :
    ∀ j : Fin 8,
      ⟪v (origOfCyc (add4 j)), ec (add4 j)⟫ = - ⟪v (origOfCyc j), ec j⟫ ∧
      ⟪v (origOfCyc (add4 j)), bc q (add4 j)⟫ = - ⟪v (origOfCyc j), bc q j⟫ := by
  intro j
  have htan : ⟪Xc q j, v (origOfCyc j)⟫ = 0 := by
    have := hvtan (origOfCyc j)
    rw [Xc_antiprism q hq0 hq1, cycOfOrig_origOfCyc] at this
    exact this
  have hrel : v (origOfCyc (add4 j)) = - halfTurn (xyz 0 0 1) (v (origOfCyc j)) := by
    have h := hodd (origOfCyc j)
    rw [swapHalf_origOfCyc_add4] at h
    exact h
  have hdec : v (origOfCyc j) =
      ⟪v (origOfCyc j), ec j⟫ • ec j + ⟪v (origOfCyc j), bc q j⟫ • bc q j := by
    have h0 : ⟪v (origOfCyc j), Xc q j⟫ = 0 := by rw [real_inner_comm]; exact htan
    have h := basis_decomp q hq0 hq1 j (v (origOfCyc j))
    rw [h0, zero_smul, zero_add] at h
    exact h
  have h12 : ⟪bc q j, ec j⟫ = 0 := by rw [real_inner_comm]; exact inner_ec_bc q j
  constructor
  · rw [hrel]
    simp only [inner_neg_left]
    rw [← HZ_ec j, HZ_inner, hdec]
  · rw [hrel]
    simp only [inner_neg_left]
    rw [bc_add4 q j, HZ_inner, hdec]


/-! ## General inner products in the cyclic table basis -/

lemma inner_Xc_ec_gen (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : Fin 8) :
    ⟪Xc q j, ec k⟫ =
      Real.sqrt (1 - q) * (ss j * cc k - cc j * ss k) := by
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [Xc, ec, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hR]
    try rw [hq]
    try ring

lemma inner_ec_Xc_gen (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : Fin 8) :
    ⟪ec j, Xc q k⟫ =
      - Real.sqrt (1 - q) * (ss j * cc k - cc j * ss k) := by
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [Xc, ec, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hR]
    try rw [hq]
    try ring

lemma inner_ec_ec_gen (j k : Fin 8) :
    ⟪ec j, ec k⟫ = cc j * cc k + ss j * ss k := by
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [ec, cc, ss, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try ring

lemma inner_ec_bc_gen (q : ℝ) (hq0 : 0 ≤ q) (j k : Fin 8) :
    ⟪ec j, bc q k⟫ =
      Real.sqrt q * (ss j * cc k - cc j * ss k) := by
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [ec, bc, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hq]
    try ring

lemma inner_bc_ec_gen (q : ℝ) (hq0 : 0 ≤ q) (j k : Fin 8) :
    ⟪bc q j, ec k⟫ =
      - Real.sqrt q * (ss j * cc k - cc j * ss k) := by
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [ec, bc, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hq]
    try ring

lemma inner_Xc_bc_gen (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : Fin 8) :
    ⟪Xc q j, bc q k⟫ =
      Real.sqrt q * Real.sqrt (1 - q) * (eta j * eta k - (cc j * cc k + ss j * ss k)) := by
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [Xc, bc, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hR]
    try rw [hq]
    try ring

lemma inner_bc_Xc_gen (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : Fin 8) :
    ⟪bc q j, Xc q k⟫ =
      Real.sqrt q * Real.sqrt (1 - q) * (eta j * eta k - (cc j * cc k + ss j * ss k)) := by
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [Xc, bc, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hR]
    try rw [hq]
    try ring

lemma inner_bc_bc_gen (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : Fin 8) :
    ⟪bc q j, bc q k⟫ =
      q * (cc j * cc k + ss j * ss k) + (1 - q) * (eta j * eta k) := by
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  fin_cases j <;> fin_cases k <;>
    (rw [inner_eq_sum_fin3]; simp [bc, cc, ss, eta, rr, xyz])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [hR]
    try rw [hq]
    try ring


def Vvel (q : ℝ) (u w : Fin 8 → ℝ) : Points 8 :=
  fun j => u j • ec j + w j • bc q j

lemma inner_Vvel_Vvel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u w : Fin 8 → ℝ) (i j : Fin 8) :
    ⟪Vvel q u w i, Vvel q u w j⟫ =
      u i * u j * (cc i * cc j + ss i * ss j) +
      u i * w j * (Real.sqrt q * (ss i * cc j - cc i * ss j)) -
      w i * u j * (Real.sqrt q * (ss i * cc j - cc i * ss j)) +
      w i * w j * (q * (cc i * cc j + ss i * ss j) + (1 - q) * (eta i * eta j)) := by
  simp [Vvel, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ec_ec_gen i j, inner_ec_bc_gen q hq0 i j, inner_bc_ec_gen q hq0 i j,
    inner_bc_bc_gen q hq0 hq1 i j]
  try ring

lemma inner_Vvel_Xc (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u w : Fin 8 → ℝ) (i j : Fin 8) :
    ⟪Vvel q u w i, Xc q j⟫ =
      - u i * (Real.sqrt (1 - q) * (ss i * cc j - cc i * ss j)) +
      w i * (Real.sqrt q * Real.sqrt (1 - q) *
        (eta i * eta j - (cc i * cc j + ss i * ss j))) := by
  simp [Vvel, inner_add_left, inner_smul_left, inner_ec_Xc_gen q hq0 hq1 i j,
    inner_bc_Xc_gen q hq0 hq1 i j]
  try ring

lemma inner_Xc_Vvel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u w : Fin 8 → ℝ) (i j : Fin 8) :
    ⟪Xc q i, Vvel q u w j⟫ =
      u j * (Real.sqrt (1 - q) * (ss i * cc j - cc i * ss j)) +
      w j * (Real.sqrt q * Real.sqrt (1 - q) *
        (eta i * eta j - (cc i * cc j + ss i * ss j))) := by
  simp [Vvel, inner_add_right, inner_smul_right, inner_Xc_ec_gen q hq0 hq1 i j,
    inner_Xc_bc_gen q hq0 hq1 i j]
  try ring

lemma norm_Vvel_sq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u w : Fin 8 → ℝ) (i : Fin 8) :
    ‖Vvel q u w i‖ ^ 2 = u i ^ 2 + w i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_Vvel_Vvel q hq0 hq1]
  have hcd : cc i * cc i + ss i * ss i = 1 := by
    simpa [sq] using cc_sq_add i
  have hsd : ss i * cc i - cc i * ss i = 0 := by ring
  have he : eta i * eta i = 1 := by simpa [sq] using eta_sq i
  rw [hcd, hsd, he]
  ring

lemma edgeD_Vvel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u w : Fin 8 → ℝ) (i j : Fin 8) :
    edgeD (Xc q) (Vvel q u w) i j =
      Real.sqrt (1 - q) * (ss i * cc j - cc i * ss j) * (u j - u i) +
      Real.sqrt q * Real.sqrt (1 - q) *
        (eta i * eta j - (cc i * cc j + ss i * ss j)) * (w i + w j) := by
  unfold edgeD
  rw [inner_Vvel_Xc q hq0 hq1, inner_Xc_Vvel q hq0 hq1]
  ring

end Sphere.Proofs.M818M1

