import SphereWork.M818.Basic
import SphereWork.M818.Involution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Geometry of the square antiprism in the cyclic labelling (M818, task 1)

Structural-geometry layer for task M818:
* the cyclic relabelling of the two layers, with `swapHalf` being the shift
  by four (`sh4`);
* the tangent basis `(e_j, b_j)` at each antiprism vertex and the
  decomposition of tangent velocities;
* the parametrisation of half-turn-odd tangent velocities by anti-periodic
  coefficient pairs `(u,w)`;
* the equivalence between odd velocities and the `(-1)`-eigenspace of `Tvel`.
-/

noncomputable section
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M818Work.OddGeom
open Sphere Sphere.Tasks
open Sphere.Proofs.M818Work

/-! ## Cyclic indexing of the square antiprism -/

/-- Relabelling of the original antiprism indices by the cyclic order
`0,4,1,5,2,6,3,7`: even cyclic indices are on the upper layer at angle
`j π / 4`, odd cyclic indices on the lower layer at the same azimuth. -/
def cyc (j : Fin 8) : Fin 8 :=
  if h : j.val % 2 = 0 then ⟨j.val / 2, by omega⟩
  else ⟨4 + j.val / 2, by omega⟩

/-- Inverse of the cyclic relabelling `cyc`. -/
def cycInv (i : Fin 8) : Fin 8 :=
  if h : i.val < 4 then ⟨2 * i.val, by omega⟩ else ⟨2 * (i.val - 4) + 1, by omega⟩

lemma cycInv_cyc (j : Fin 8) : cycInv (cyc j) = j := by
  fin_cases j <;> simp [cyc, cycInv]

lemma cyc_cycInv (i : Fin 8) : cyc (cycInv i) = i := by
  fin_cases i <;> simp [cyc, cycInv]

lemma cyc_injective : Function.Injective cyc :=
  Function.LeftInverse.injective cycInv_cyc

/-- Half-turn on cyclic indices: shift by four, `j ↦ j+4 mod 8`. -/
def sh4 (j : Fin 8) : Fin 8 := ⟨(j.val + 4) % 8, by omega⟩

lemma cyc_sh4 (j : Fin 8) : cyc (sh4 j) = swapHalf (cyc j) := by
  fin_cases j <;> rfl

lemma cycInv_swapHalf (i : Fin 8) : cycInv (swapHalf i) = sh4 (cycInv i) := by
  apply cyc_injective
  rw [cyc_cycInv, cyc_sh4, cyc_cycInv]

/-- Azimuth `j π / 4`. -/
def ang (j : Fin 8) : ℝ := Real.pi * ((j.val : ℝ) / 4)

def cosTab : ℕ → ℝ
  | 0 => 1 | 1 => Real.sqrt 2 / 2 | 2 => 0 | 3 => -(Real.sqrt 2/2)
  | 4 => -1 | 5 => -(Real.sqrt 2/2) | 6 => 0 | _ => Real.sqrt 2/2

def sinTab : ℕ → ℝ
  | 0 => 0 | 1 => Real.sqrt 2 / 2 | 2 => 1 | 3 => Real.sqrt 2/2
  | 4 => 0 | 5 => -(Real.sqrt 2/2) | 6 => -1 | _ => -(Real.sqrt 2/2)

lemma cos_ang (j : Fin 8) : Real.cos (ang j) = cosTab j.val := by
  fin_cases j <;> simp only [ang]
  · have h : Real.pi * ((0:ℕ)/4 : ℝ) = 0 := by ring_nf
    rw [h, Real.cos_zero]; rfl
  · have h : Real.pi * ((1:ℕ)/4 : ℝ) = Real.pi/4 := by ring_nf
    rw [h, Real.cos_pi_div_four]; rfl
  · have h : Real.pi * ((2:ℕ)/4 : ℝ) = Real.pi/2 := by ring_nf
    rw [h, Real.cos_pi_div_two]; rfl
  · have h : Real.pi * ((3:ℕ)/4 : ℝ) = Real.pi - Real.pi/4 := by ring_nf
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]; rfl
  · have h : Real.pi * ((4:ℕ)/4 : ℝ) = Real.pi := by ring_nf
    rw [h, Real.cos_pi]; rfl
  · have h : Real.pi * ((5:ℕ)/4 : ℝ) = Real.pi/4 + Real.pi := by ring_nf
    rw [h, Real.cos_add_pi, Real.cos_pi_div_four]; rfl
  · have h : Real.pi * ((6:ℕ)/4 : ℝ) = Real.pi/2 + Real.pi := by ring_nf
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two]; rfl
  · have h : Real.pi * ((7:ℕ)/4 : ℝ) = 2*Real.pi - Real.pi/4 := by ring_nf
    rw [h, Real.cos_two_pi_sub, Real.cos_pi_div_four]; rfl

lemma sin_ang (j : Fin 8) : Real.sin (ang j) = sinTab j.val := by
  fin_cases j <;> simp only [ang]
  · have h : Real.pi * ((0:ℕ)/4 : ℝ) = 0 := by ring_nf
    rw [h, Real.sin_zero]; rfl
  · have h : Real.pi * ((1:ℕ)/4 : ℝ) = Real.pi/4 := by ring_nf
    rw [h, Real.sin_pi_div_four]; rfl
  · have h : Real.pi * ((2:ℕ)/4 : ℝ) = Real.pi/2 := by ring_nf
    rw [h, Real.sin_pi_div_two]; rfl
  · have h : Real.pi * ((3:ℕ)/4 : ℝ) = Real.pi - Real.pi/4 := by ring_nf
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]; rfl
  · have h : Real.pi * ((4:ℕ)/4 : ℝ) = Real.pi := by ring_nf
    rw [h, Real.sin_pi]; rfl
  · have h : Real.pi * ((5:ℕ)/4 : ℝ) = Real.pi/4 + Real.pi := by ring_nf
    rw [h, Real.sin_add_pi, Real.sin_pi_div_four]; rfl
  · have h : Real.pi * ((6:ℕ)/4 : ℝ) = Real.pi/2 + Real.pi := by ring_nf
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]; rfl
  · have h : Real.pi * ((7:ℕ)/4 : ℝ) = 2*Real.pi - Real.pi/4 := by ring_nf
    rw [h, Real.sin_two_pi_sub, Real.sin_pi_div_four]; rfl

/-- Alternating sign `η_j = (-1)^j`. -/
def eta (j : Fin 8) : ℝ := (-1 : ℝ) ^ j.val

/-- Antiprism vertices in the cyclic labelling:
`(√(1-q) cos φ_j, √(1-q) sin φ_j, η_j √q)`. -/
def Xc (q : ℝ) (j : Fin 8) : E :=
  xyz (Real.sqrt (1 - q) * Real.cos (ang j)) (Real.sqrt (1 - q) * Real.sin (ang j))
      (eta j * Real.sqrt q)

/-- Azimuthal tangent vector `e_j = (-sin φ_j, cos φ_j, 0)`. -/
def ec (j : Fin 8) : E := xyz (-(Real.sin (ang j))) (Real.cos (ang j)) 0

/-- Meridional tangent vector
`b_j = (-√q cos φ_j, -√q sin φ_j, η_j √(1-q))`. -/
def bc (q : ℝ) (j : Fin 8) : E :=
  xyz (-(Real.sqrt q) * Real.cos (ang j)) (-(Real.sqrt q) * Real.sin (ang j))
      (eta j * Real.sqrt (1 - q))

lemma eta_sq (j : Fin 8) : eta j ^ 2 = 1 := by
  fin_cases j <;> norm_num [eta]

lemma eta_sh4 (j : Fin 8) : eta (sh4 j) = eta j := by
  fin_cases j <;> norm_num [eta, sh4]

lemma antiprism_cyc (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin 8) :
    antiprism q (cyc j) = Xc q j := by
  rw [antiprism_eq_explicit h0]
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt h0
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  fin_cases j
  all_goals
    simp only [Xc, cyc, explicitAntiprism, polar, eta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.val_mk, Nat.cast_zero, Nat.cast_one, zero_div, mul_zero, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals
    simp only [cos_ang, sin_ang, cosTab, sinTab]
  all_goals
    simp only [hq, hR, hs2, hsq2]
  all_goals
    try (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  all_goals
    ring_nf
  all_goals
    try (simp [Real.cos_pi_div_four, Real.sin_pi_div_four, hsq2])
  all_goals
    ring

/-! ## Inner products of the vertex and tangent vectors -/

lemma sqrt_q_sq {q : ℝ} (h0 : 0 ≤ q) : Real.sqrt q ^ 2 = q := Real.sq_sqrt h0
lemma sqrt_R_sq {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : Real.sqrt (1 - q) ^ 2 = 1 - q :=
  Real.sq_sqrt (by linarith)

lemma inner_Xc_Xc {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i j : Fin 8) :
    ⟪Xc q i, Xc q j⟫ =
      (1 - q) * Real.cos (ang i - ang j) + q * (eta i * eta j) := by
  have hR := sqrt_R_sq h0 h1
  have hq := sqrt_q_sq h0
  have hcs : Real.cos (ang i - ang j) =
      Real.cos (ang i) * Real.cos (ang j) + Real.sin (ang i) * Real.sin (ang j) := Real.cos_sub _ _
  rw [hcs]
  simp only [Xc, inner_xyz, eta]
  ring_nf
  rw [hR, hq]
  ring

lemma inner_Xc_Xc_self {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : Fin 8) :
    ⟪Xc q i, Xc q i⟫ = 1 := by
  rw [inner_Xc_Xc h0 h1, sub_self, Real.cos_zero]
  have h : eta i * eta i = 1 := by
    have := eta_sq i; nlinarith [sq_nonneg (eta i)]
  rw [h]; ring

lemma inner_ec_ec (i j : Fin 8) :
    ⟪ec i, ec j⟫ = Real.cos (ang i - ang j) := by
  rw [Real.cos_sub]; simp only [ec, inner_xyz]; ring

lemma inner_ec_bc {q : ℝ} (i j : Fin 8) :
    ⟪ec i, bc q j⟫ = Real.sqrt q * Real.sin (ang i - ang j) := by
  rw [Real.sin_sub]; simp only [ec, bc, inner_xyz, eta]; ring

lemma inner_bc_ec {q : ℝ} (i j : Fin 8) :
    ⟪bc q i, ec j⟫ = -(Real.sqrt q * Real.sin (ang i - ang j)) := by
  rw [real_inner_comm, inner_ec_bc]
  have h : ang j - ang i = -(ang i - ang j) := by ring
  rw [h, Real.sin_neg]; ring

lemma inner_bc_bc {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i j : Fin 8) :
    ⟪bc q i, bc q j⟫ =
      q * Real.cos (ang i - ang j) + (1 - q) * (eta i * eta j) := by
  have hR := sqrt_R_sq h0 h1
  have hq := sqrt_q_sq h0
  have hcs : Real.cos (ang i - ang j) =
      Real.cos (ang i) * Real.cos (ang j) + Real.sin (ang i) * Real.sin (ang j) := Real.cos_sub _ _
  rw [hcs]
  simp only [bc, inner_xyz, eta]
  ring_nf
  rw [hR, hq]
  ring

lemma inner_Xc_ec {q : ℝ} (i j : Fin 8) :
    ⟪Xc q i, ec j⟫ = Real.sqrt (1 - q) * Real.sin (ang i - ang j) := by
  rw [Real.sin_sub]; simp only [Xc, ec, inner_xyz]; ring

lemma inner_ec_Xc {q : ℝ} (i j : Fin 8) :
    ⟪ec i, Xc q j⟫ = -(Real.sqrt (1 - q) * Real.sin (ang i - ang j)) := by
  rw [real_inner_comm, inner_Xc_ec]
  have h : ang j - ang i = -(ang i - ang j) := by ring
  rw [h, Real.sin_neg]; ring

lemma inner_Xc_bc {q : ℝ} (i j : Fin 8) :
    ⟪Xc q i, bc q j⟫ =
      Real.sqrt q * Real.sqrt (1 - q) * ((eta i * eta j) - Real.cos (ang i - ang j)) := by
  rw [Real.cos_sub]; simp only [Xc, bc, inner_xyz, eta]; ring

lemma inner_bc_Xc {q : ℝ} (i j : Fin 8) :
    ⟪bc q i, Xc q j⟫ = ⟪Xc q j, bc q i⟫ := real_inner_comm _ _

/-! ## Orthonormality of the tangent basis at a single vertex -/

lemma inner_ec_ec_self (j : Fin 8) : ⟪ec j, ec j⟫ = 1 := by
  rw [inner_ec_ec]
  simp

lemma inner_bc_bc_self {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin 8) :
    ⟪bc q j, bc q j⟫ = 1 := by
  rw [inner_bc_bc h0 h1 j j]
  have h : eta j * eta j = 1 := by
    have := eta_sq j; nlinarith [sq_nonneg (eta j)]
  rw [sub_self, Real.cos_zero, h]
  ring

lemma inner_ec_bc_self (q : ℝ) (j : Fin 8) : ⟪ec j, bc q j⟫ = 0 := by
  rw [inner_ec_bc]
  simp

lemma inner_bc_ec_self (q : ℝ) (j : Fin 8) : ⟪bc q j, ec j⟫ = 0 := by
  rw [inner_bc_ec]
  simp

lemma inner_Xc_ec_self (q : ℝ) (j : Fin 8) : ⟪Xc q j, ec j⟫ = 0 := by
  rw [inner_Xc_ec]
  simp

lemma inner_Xc_bc_self (q : ℝ) (j : Fin 8) : ⟪Xc q j, bc q j⟫ = 0 := by
  rw [inner_Xc_bc]
  have h : eta j * eta j = 1 := by
    have := eta_sq j; nlinarith [sq_nonneg (eta j)]
  rw [h]
  simp

/-- The three vectors `Xc, ec, bc` form an orthonormal frame in `E`. -/
lemma frame_decomp {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : Fin 8) (v : E) :
    v = ⟪v, Xc q i⟫ • Xc q i + ⟪v, ec i⟫ • ec i + ⟪v, bc q i⟫ • bc q i := by
  let fam : Fin 3 → E := ![Xc q i, ec i, bc q i]
  have hXX : ⟪Xc q i, Xc q i⟫ = 1 := inner_Xc_Xc_self h0 h1 i
  have h01 : ⟪Xc q i, ec i⟫ = 0 := inner_Xc_ec_self q i
  have h02 : ⟪Xc q i, bc q i⟫ = 0 := inner_Xc_bc_self q i
  have h10 : ⟪ec i, Xc q i⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪bc q i, Xc q i⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h11 : ⟪ec i, ec i⟫ = 1 := inner_ec_ec_self i
  have h12 : ⟪ec i, bc q i⟫ = 0 := inner_ec_bc_self q i
  have h21 : ⟪bc q i, ec i⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h22 : ⟪bc q i, bc q i⟫ = 1 := inner_bc_bc_self h0 h1 i
  have hon : Orthonormal ℝ fam := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b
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
  have hsum : ∑ k : Fin 3, ⟪b k, v⟫ • b k =
      ⟪v, Xc q i⟫ • Xc q i + ⟪v, ec i⟫ • ec i + ⟪v, bc q i⟫ • bc q i := by
    simp only [Fin.sum_univ_three]
    simp [b, fam, real_inner_comm]
  rw [hsum] at hrepr
  exact hrepr.symm

/-! ## Half-turn action on the tangent basis -/

lemma cos_ang_sh4 (j : Fin 8) : Real.cos (ang (sh4 j)) = - Real.cos (ang j) := by
  rw [cos_ang, cos_ang]
  fin_cases j <;> simp [sh4, cosTab]

lemma sin_ang_sh4 (j : Fin 8) : Real.sin (ang (sh4 j)) = - Real.sin (ang j) := by
  rw [sin_ang, sin_ang]
  fin_cases j <;> simp [sh4, sinTab]

lemma HZ_ec (j : Fin 8) : HZ (ec j) = ec (sh4 j) := by
  ext k
  fin_cases k <;> simp [HZ_apply, ec, xyz, sin_ang_sh4, cos_ang_sh4]

lemma HZ_bc (q : ℝ) (j : Fin 8) : HZ (bc q j) = bc q (sh4 j) := by
  ext k
  fin_cases k <;> simp [HZ_apply, bc, xyz, sin_ang_sh4, cos_ang_sh4, eta_sh4]

lemma HZ_Xc (q : ℝ) (j : Fin 8) : HZ (Xc q j) = Xc q (sh4 j) := by
  ext k
  fin_cases k <;> simp [HZ_apply, Xc, xyz, sin_ang_sh4, cos_ang_sh4, eta_sh4]

/-! ## Tangent decomposition and the odd coefficient pair -/

/-- Coefficient of the azimuthal tangent vector `e_j` in a velocity field. -/
def uCoeff (q : ℝ) (v : Points 8) (j : Fin 8) : ℝ := ⟪v (cyc j), ec j⟫

/-- Coefficient of the meridional tangent vector `b_j` in a velocity field. -/
def wCoeff (q : ℝ) (v : Points 8) (j : Fin 8) : ℝ := ⟪v (cyc j), bc q j⟫

/-- Every tangent velocity decomposes in the tangent basis at each vertex. -/
lemma tangent_decomp {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {v : Points 8}
    (hv : Tangent (antiprism q) v) (j : Fin 8) :
    v (cyc j) = uCoeff q v j • ec j + wCoeff q v j • bc q j := by
  have hX : ⟪Xc q j, v (cyc j)⟫ = 0 := by
    have h := hv (cyc j)
    rwa [antiprism_cyc q h0 h1 j] at h
  have hX' : ⟪v (cyc j), Xc q j⟫ = 0 := by
    rw [real_inner_comm]; exact hX
  have h := frame_decomp h0 h1 j (v (cyc j))
  rw [hX', zero_smul, zero_add] at h
  simpa [uCoeff, wCoeff] using h

/-- Half-turn oddness forces the tangent coefficients to be anti-periodic. -/
lemma odd_coeff_anti {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {v : Points 8}
    (hv : Tangent (antiprism q) v) (hodd : OddVelocity v) (j : Fin 8) :
    uCoeff q v (sh4 j) = - uCoeff q v j ∧
      wCoeff q v (sh4 j) = - wCoeff q v j := by
  have hdecj := tangent_decomp h0 h1 hv j
  have hdecj4 := tangent_decomp h0 h1 hv (sh4 j)
  have hrel : v (cyc (sh4 j)) = - HZ (v (cyc j)) := by
    have h := hodd (cyc j)
    rw [← cyc_sh4 j] at h
    rwa [HZ_eq_halfTurn]
  have heq : uCoeff q v (sh4 j) • ec (sh4 j) + wCoeff q v (sh4 j) • bc q (sh4 j)
      = (-uCoeff q v j) • ec (sh4 j) + (-wCoeff q v j) • bc q (sh4 j) := by
    rw [← hdecj4, hrel, hdecj, map_add, map_smul, map_smul, HZ_ec, HZ_bc]
    simp [neg_smul]
    abel
  constructor
  · have h := congrArg (fun x : E => ⟪x, ec (sh4 j)⟫) heq
    simp only [inner_add_left, real_inner_smul_left, inner_ec_ec_self,
      inner_bc_ec_self, mul_zero, mul_one, add_zero] at h
    linarith
  · have h := congrArg (fun x : E => ⟪x, bc q (sh4 j)⟫) heq
    simp only [inner_add_left, real_inner_smul_left, inner_ec_bc_self,
      inner_bc_bc_self h0 h1 (sh4 j), mul_zero, mul_one, add_zero] at h
    linarith

/-- Velocity field reconstructed from coefficient sequences `u, w` in the
cyclic labelling. -/
def mkVel (q : ℝ) (u w : Fin 8 → ℝ) : Points 8 :=
  fun i => u (cycInv i) • ec (cycInv i) + w (cycInv i) • bc q (cycInv i)

@[simp] lemma mkVel_cyc (q : ℝ) (u w : Fin 8 → ℝ) (j : Fin 8) :
    mkVel q u w (cyc j) = u j • ec j + w j • bc q j := by
  simp [mkVel, cycInv_cyc]

lemma mkVel_tangent {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (u w : Fin 8 → ℝ) :
    Tangent (antiprism q) (mkVel q u w) := by
  intro i
  have hi : cyc (cycInv i) = i := cyc_cycInv i
  rw [← hi, antiprism_cyc q h0 h1, mkVel_cyc]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_Xc_ec_self, inner_Xc_bc_self]
  ring

lemma mkVel_odd {q : ℝ} (u w : Fin 8 → ℝ)
    (hu : ∀ j, u (sh4 j) = - u j) (hw : ∀ j, w (sh4 j) = - w j) :
    OddVelocity (mkVel q u w) := by
  intro i
  set j := cycInv i with hj
  have hi : cyc j = i := cyc_cycInv i
  have h1 : swapHalf i = cyc (sh4 j) := by
    rw [← hi, ← cyc_sh4]
  rw [h1, ← hi, mkVel_cyc, mkVel_cyc, hu j, hw j, ← HZ_eq_halfTurn]
  rw [map_add, map_smul, map_smul, HZ_ec, HZ_bc]
  simp [neg_smul]
  abel

lemma eq_mkVel {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {v : Points 8}
    (hv : Tangent (antiprism q) v) :
    v = mkVel q (uCoeff q v) (wCoeff q v) := by
  funext i
  have hi : cyc (cycInv i) = i := cyc_cycInv i
  rw [← hi, mkVel_cyc]
  exact tangent_decomp h0 h1 hv (cycInv i)

lemma uCoeff_mkVel (q : ℝ) (u w : Fin 8 → ℝ) (j : Fin 8) :
    uCoeff q (mkVel q u w) j = u j := by
  rw [uCoeff, mkVel_cyc, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_ec_ec_self, inner_bc_ec_self]
  ring

lemma wCoeff_mkVel {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (u w : Fin 8 → ℝ) (j : Fin 8) :
    wCoeff q (mkVel q u w) j = w j := by
  rw [wCoeff, mkVel_cyc, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_ec_bc_self, inner_bc_bc_self h0 h1 j]
  ring

/-- Bijection between half-turn-odd tangent velocities and anti-periodic
coefficient pairs `(u, w)`. -/
theorem tangent_odd_iff {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (v : Points 8) :
    (Tangent (antiprism q) v ∧ OddVelocity v) ↔
      ∃ u w : Fin 8 → ℝ,
        (∀ j, u (sh4 j) = - u j) ∧ (∀ j, w (sh4 j) = - w j) ∧
        v = mkVel q u w := by
  constructor
  · rintro ⟨ht, ho⟩
    refine ⟨uCoeff q v, wCoeff q v,
      fun j => (odd_coeff_anti h0 h1 ht ho j).1,
      fun j => (odd_coeff_anti h0 h1 ht ho j).2,
      eq_mkVel h0 h1 ht⟩
  · rintro ⟨u, w, hu, hw, rfl⟩
    exact ⟨mkVel_tangent h0 h1 u w, mkVel_odd u w hu hw⟩

/-- `OddVelocity` is the `(-1)`-eigenspace of the involution `Tvel`. -/
lemma oddVelocity_iff_Tvel_neg (v : Points 8) : OddVelocity v ↔ Tvel v = -v := by
  constructor
  · intro h
    funext i
    have h1 := h i
    simp only [Tvel_apply, Pi.neg_apply, h1, map_neg]
    rw [← HZ_eq_halfTurn, HZ_involutive]
  · intro h i
    have h1 := congrFun h i
    simp only [Tvel_apply, Pi.neg_apply] at h1
    calc v (swapHalf i) = HZ (HZ (v (swapHalf i))) := (HZ_involutive _).symm
      _ = HZ (- v i) := by rw [h1]
      _ = - HZ (v i) := by rw [map_neg]
      _ = - halfTurn (xyz 0 0 1) (v i) := by rw [HZ_eq_halfTurn]


@[simp] lemma xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
@[simp] lemma xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
@[simp] lemma xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

/-! ## Horizontal rotations and odd rotational velocities -/

/-- First standard basis vector `e_0`. -/
def e0 : E := xyz 1 0 0
/-- Second standard basis vector `e_1`. -/
def e1 : E := xyz 0 1 0
/-- Third standard basis vector `e_2`. -/
def e2 : E := xyz 0 0 1

lemma xyz_repr (x : E) : x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
  ext i; fin_cases i <;> simp [e0, e1, e2, xyz]

lemma inner_e0 (x : E) : ⟪e0, x⟫ = x 0 := by
  rw [inner_eq_sum_fin3]; simp [e0, xyz]
lemma inner_e1 (x : E) : ⟪e1, x⟫ = x 1 := by
  rw [inner_eq_sum_fin3]; simp [e1, xyz]
lemma inner_e2 (x : E) : ⟪e2, x⟫ = x 2 := by
  rw [inner_eq_sum_fin3]; simp [e2, xyz]

/-- Rotation about the `x`-axis: `(x,y,z) ↦ (0,-z,y)`. -/
def rotAx : E →ₗ[ℝ] E where
  toFun x := xyz 0 (-x 2) (x 1)
  map_add' x y := by ext i; fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp [xyz] <;> ring

/-- Rotation about the `y`-axis: `(x,y,z) ↦ (z,0,-x)`. -/
def rotAy : E →ₗ[ℝ] E where
  toFun x := xyz (x 2) 0 (-x 0)
  map_add' x y := by ext i; fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp [xyz] <;> ring

@[simp] lemma rotAx_apply (x : E) : rotAx x = xyz 0 (-x 2) (x 1) := rfl
@[simp] lemma rotAy_apply (x : E) : rotAy x = xyz (x 2) 0 (-x 0) := rfl

lemma rotAx_skew (x y : E) : ⟪rotAx x, y⟫ + ⟪x, rotAx y⟫ = 0 := by
  rw [inner_eq_sum_fin3, inner_eq_sum_fin3]
  simp [rotAx, xyz]

lemma rotAy_skew (x y : E) : ⟪rotAy x, y⟫ + ⟪x, rotAy y⟫ = 0 := by
  rw [inner_eq_sum_fin3, inner_eq_sum_fin3]
  simp [rotAy, xyz]

/-- Velocity field generated by rotation about the `x`-axis. -/
def vRotX (q : ℝ) : Points 8 := fun i => rotAx (antiprism q i)

/-- Velocity field generated by rotation about the `y`-axis. -/
def vRotY (q : ℝ) : Points 8 := fun i => rotAy (antiprism q i)

/-- A rotational velocity is tangent. -/
lemma rotational_tangent {q : ℝ} {v : Points 8} (hr : Rotational (antiprism q) v) :
    Tangent (antiprism q) v := by
  obtain ⟨A, hA, hv⟩ := hr
  intro i
  rw [hv i]
  have h := hA (antiprism q i) (antiprism q i)
  rw [real_inner_comm] at h
  linarith

lemma rotAx_HZ (x : E) : rotAx (HZ x) = - HZ (rotAx x) := by
  ext i; fin_cases i <;> simp [rotAx, HZ_apply, xyz]

lemma rotAy_HZ (x : E) : rotAy (HZ x) = - HZ (rotAy x) := by
  ext i; fin_cases i <;> simp [rotAy, HZ_apply, xyz]

lemma vRotX_odd {q : ℝ} (hq0 : 0 ≤ q) : OddVelocity (vRotX q) := by
  intro i
  have hX : antiprism q (swapHalf i) = HZ (antiprism q i) := (HZ_antiprism hq0 i).symm
  change rotAx (antiprism q (swapHalf i)) =
    - halfTurn (xyz 0 0 1) (rotAx (antiprism q i))
  rw [hX, rotAx_HZ, HZ_eq_halfTurn]

lemma vRotY_odd {q : ℝ} (hq0 : 0 ≤ q) : OddVelocity (vRotY q) := by
  intro i
  have hX : antiprism q (swapHalf i) = HZ (antiprism q i) := (HZ_antiprism hq0 i).symm
  change rotAy (antiprism q (swapHalf i)) =
    - halfTurn (xyz 0 0 1) (rotAy (antiprism q i))
  rw [hX, rotAy_HZ, HZ_eq_halfTurn]

lemma vRotX_rotational (q : ℝ) : Rotational (antiprism q) (vRotX q) :=
  ⟨rotAx, rotAx_skew, fun _ => rfl⟩

lemma vRotY_rotational (q : ℝ) : Rotational (antiprism q) (vRotY q) :=
  ⟨rotAy, rotAy_skew, fun _ => rfl⟩

lemma rotational_add_smul {q : ℝ} {v w : Points 8}
    (hv : Rotational (antiprism q) v) (hw : Rotational (antiprism q) w)
    (a b : ℝ) : Rotational (antiprism q) (a • v + b • w) := by
  obtain ⟨A, hA, hvA⟩ := hv
  obtain ⟨B, hB, hwA⟩ := hw
  refine ⟨a • A + b • B, ?_, ?_⟩
  · intro x y
    have h1 := hA x y
    have h2 := hB x y
    calc ⟪(a • A + b • B) x, y⟫ + ⟪x, (a • A + b • B) y⟫
        = a * (⟪A x, y⟫ + ⟪x, A y⟫) + b * (⟪B x, y⟫ + ⟪x, B y⟫) := by
          simp [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right]
          ring
      _ = 0 := by rw [h1, h2]; ring
  · intro i
    simp [Pi.add_apply, Pi.smul_apply, hvA i, hwA i]

/-- Coordinate identity for skew-adjoint endomorphisms of `E`. -/
lemma skew_comp00 {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    (A e0) 0 = 0 := by
  have h := hA e0 e0
  have h2 : (A e0) 0 + (A e0) 0 = 0 := by
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3] at h
    simpa [e0, xyz] using h
  linarith

lemma skew_comp10 {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    (A e1) 0 = - (A e0) 1 := by
  have h := hA e0 e1
  have h2 : (A e0) 1 + (A e1) 0 = 0 := by
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3] at h
    simpa [e0, e1, xyz] using h
  linarith

lemma skew_comp20 {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    (A e2) 0 = - (A e0) 2 := by
  have h := hA e0 e2
  have h2 : (A e0) 2 + (A e2) 0 = 0 := by
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3] at h
    simpa [e0, e2, xyz] using h
  linarith

lemma skew_comp11 {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    (A e1) 1 = 0 := by
  have h := hA e1 e1
  have h2 : (A e1) 1 + (A e1) 1 = 0 := by
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3] at h
    simpa [e1, xyz] using h
  linarith

lemma skew_comp21 {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    (A e2) 1 = - (A e1) 2 := by
  have h := hA e1 e2
  have h2 : (A e1) 2 + (A e2) 1 = 0 := by
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3] at h
    simpa [e1, e2, xyz] using h
  linarith

lemma skew_comp22 {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    (A e2) 2 = 0 := by
  have h := hA e2 e2
  have h2 : (A e2) 2 + (A e2) 2 = 0 := by
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3] at h
    simpa [e2, xyz] using h
  linarith

lemma skew_apply {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (x : E) :
    A x = xyz (-(A e0) 1 * x 1 - (A e0) 2 * x 2)
              ((A e0) 1 * x 0 - (A e1) 2 * x 2)
              ((A e0) 2 * x 0 + (A e1) 2 * x 1) := by
  conv_lhs => rw [xyz_repr x]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  have h00 := skew_comp00 hA
  have h10 := skew_comp10 hA
  have h20 := skew_comp20 hA
  have h11 := skew_comp11 hA
  have h21 := skew_comp21 hA
  have h22 := skew_comp22 hA
  ext i
  fin_cases i <;> simp [xyz, h00, h10, h20, h11, h21, h22] <;> ring

/-- Every half-turn-odd rotational velocity is a combination of the two
horizontal axis rotations. -/
lemma rotational_odd_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {v : Points 8} (hrot : Rotational (antiprism q) v) (hodd : OddVelocity v) :
    ∃ c b : ℝ, v = c • vRotX q + b • vRotY q := by
  obtain ⟨A, hA, hv⟩ := hrot
  have hq0le : 0 ≤ q := hq0.le
  let B : E →ₗ[ℝ] E := A.comp HZ + HZ.comp A
  have hBrange : ∀ i : Fin 8, B (antiprism q i) = 0 := by
    intro i
    have h1 : antiprism q (swapHalf i) = HZ (antiprism q i) := (HZ_antiprism hq0le i).symm
    have h2 : A (antiprism q (swapHalf i)) = - HZ (A (antiprism q i)) := by
      have h := hodd i
      rw [hv (swapHalf i), hv i, ← HZ_eq_halfTurn] at h
      exact h
    have hBx : B (antiprism q i) =
        A (HZ (antiprism q i)) + HZ (A (antiprism q i)) := rfl
    rw [hBx, ← h1, h2, neg_add_cancel]
  have hspan : Submodule.span ℝ (Set.range (antiprism q)) = ⊤ :=
    antiprism_fullRank hq0 hq1
  have hAHZ : ∀ x : E, A (HZ x) = - HZ (A x) := by
    intro x
    have hle : Submodule.span ℝ (Set.range (antiprism q)) ≤ LinearMap.ker B := by
      rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      exact hBrange i
    rw [hspan] at hle
    have hx : x ∈ LinearMap.ker B := hle (show x ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)
    have hBx : B x = 0 := by simpa using hx
    have hsum : A (HZ x) + HZ (A x) = 0 := by simpa [B] using hBx
    exact eq_neg_iff_add_eq_zero.mpr hsum
  have ha : (A e0) 1 = 0 := by
    have hHz : HZ e0 = -e0 := by
      ext i; fin_cases i <;> simp [HZ_apply, e0, xyz]
    have h := hAHZ e0
    rw [hHz, map_neg] at h
    have h1 := congrArg (fun y : E => y 1) h
    have h1' : -((A e0) 1) = (A e0) 1 := by
      simpa [HZ_apply, e0, xyz] using h1
    linarith
  refine ⟨(A e1) 2, - (A e0) 2, ?_⟩
  funext i
  rw [hv i, skew_apply hA (antiprism q i)]
  simp only [Pi.add_apply, Pi.smul_apply, vRotX, vRotY, rotAx_apply, rotAy_apply,
    smul_eq_mul, xyz]
  ext k
  fin_cases k <;> simp [xyz, ha] <;> ring

theorem rotational_odd_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : Points 8) :
    (Rotational (antiprism q) v ∧ OddVelocity v) ↔
      ∃ c b : ℝ, v = c • vRotX q + b • vRotY q := by
  constructor
  · rintro ⟨hr, ho⟩
    exact rotational_odd_eq hq0 hq1 hr ho
  · rintro ⟨c, b, rfl⟩
    refine ⟨?_, ?_⟩
    · exact rotational_add_smul (vRotX_rotational q) (vRotY_rotational q) c b
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx := vRotX_odd hq0.le i
      have hy := vRotY_odd hq0.le i
      have hlin : halfTurn (xyz 0 0 1) (c • vRotX q i + b • vRotY q i)
          = c • halfTurn (xyz 0 0 1) (vRotX q i)
            + b • halfTurn (xyz 0 0 1) (vRotY q i) := by
        rw [← HZ_eq_halfTurn, ← HZ_eq_halfTurn, ← HZ_eq_halfTurn]
        simp only [map_add, map_smul]
      rw [hx, hy, hlin]
      simp [smul_neg, neg_add]
      abel

/-! ## Consequences of `M446`: height bounds and stationarity -/

/-- Derivative of a finite positive exponential sum on `(-∞, 1)`. -/
lemma hasDerivAt_finiteSpectrum {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {t : ℝ} (ht : t < 1) :
    HasDerivAt f (∑ j : Fin k, w j * lam j * expPot (lam j) t) t := by
  have hev : f =ᶠ[𝓝 t] (fun x => c + ∑ j : Fin k, w j * Real.exp (lam j * x)) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    rw [hrep x hx]
    simp [expPot]
  have hsum : HasDerivAt (fun x => ∑ j : Fin k, w j * Real.exp (lam j * x))
      (∑ j : Fin k, w j * lam j * Real.exp (lam j * t)) t := by
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have hlin : HasDerivAt (fun x : ℝ => lam j * x) (lam j) t := by
      simpa using (hasDerivAt_id t).const_mul (lam j)
    have h := (hlin.exp).const_mul (w j)
    convert h using 1
    ring
  have htot : HasDerivAt (fun x => c + ∑ j : Fin k, w j * Real.exp (lam j * x))
      (∑ j : Fin k, w j * lam j * expPot (lam j) t) t := by
    have h0 := (hasDerivAt_const t c).add hsum
    convert h0 using 1
    simp [expPot]
  exact htot.congr_of_eventuallyEq hev

/-- The derivative of a finite positive exponential sum is strictly positive. -/
lemma deriv_finiteSpectrum_pos {f : ℝ → ℝ} {k : ℕ} (hf : FiniteSpectrum f k)
    {t : ℝ} (ht : t < 1) : 0 < deriv f t := by
  obtain ⟨hk, w, lam, c, hpos, hrep⟩ := hf
  have h := hasDerivAt_finiteSpectrum w lam c hrep ht
  rw [h.deriv]
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  have hw := (hpos j).1
  have hl := (hpos j).2
  unfold expPot
  exact mul_pos (mul_pos hw hl) (Real.exp_pos _)

/-- Derivative of `squareEnergy f` in terms of the four edge derivatives. -/
lemma squareEnergy_hasDerivAt {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {q : ℝ} (hq0 : 0 ≤ q) (hq13 : q < 1/3) :
    HasDerivAt (squareEnergy f)
      (8 * (deriv f (c1 q) + deriv f (c2 q)
        - (1 + Real.sqrt 2 / 2) * deriv f (c3 q)
        - (1 - Real.sqrt 2 / 2) * deriv f (c4 q))) q := by
  have hlt : q < 1 := by linarith
  obtain ⟨hc1, hc2, hc3, hc4⟩ := c_lt_one hq0 hlt
  have hf1 : HasDerivAt f (deriv f (c1 q)) (c1 q) := by
    have h := hasDerivAt_finiteSpectrum w lam c hrep hc1
    exact h.congr_deriv h.deriv.symm
  have hf2 : HasDerivAt f (deriv f (c2 q)) (c2 q) := by
    have h := hasDerivAt_finiteSpectrum w lam c hrep hc2
    exact h.congr_deriv h.deriv.symm
  have hf3 : HasDerivAt f (deriv f (c3 q)) (c3 q) := by
    have h := hasDerivAt_finiteSpectrum w lam c hrep hc3
    exact h.congr_deriv h.deriv.symm
  have hf4 : HasDerivAt f (deriv f (c4 q)) (c4 q) := by
    have h := hasDerivAt_finiteSpectrum w lam c hrep hc4
    exact h.congr_deriv h.deriv.symm
  have hc1d : HasDerivAt c1 1 q := by
    change HasDerivAt (fun x : ℝ => x) 1 q
    exact hasDerivAt_id q
  have hc2d : HasDerivAt c2 2 q := by
    have h := ((hasDerivAt_id q).const_mul 2).sub_const 1
    convert h using 1
    · funext x; simp [c2]
    · ring
  have hc3d : HasDerivAt c3 (-(1 + Real.sqrt 2 / 2)) q := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) q := (hasDerivAt_id q).neg
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * (Real.sqrt 2 / 2))
        (-(Real.sqrt 2 / 2)) q := by
      have h := ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).mul_const
        (Real.sqrt 2 / 2)
      convert h using 1
      · funext x; simp
      · ring
    have hsum := h1.add h2
    convert hsum using 1
    · funext x; simp [c3]
    · ring
  have hc4d : HasDerivAt c4 (-(1 - Real.sqrt 2 / 2)) q := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) q := (hasDerivAt_id q).neg
    have h2 : HasDerivAt (fun x : ℝ => -((1 - x) * (Real.sqrt 2 / 2)))
        (Real.sqrt 2 / 2) q := by
      have h := ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).mul_const
        (Real.sqrt 2 / 2)
      have hneg := h.neg
      convert hneg using 1
      · funext x; simp
      · ring
    have hsum := h1.add h2
    convert hsum using 1
    · funext x; simp [c4]; ring
    · ring
  have h1 := (hf1.comp q hc1d).const_mul 8
  have h2 := (hf2.comp q hc2d).const_mul 4
  have h3 := (hf3.comp q hc3d).const_mul 8
  have h4 := (hf4.comp q hc4d).const_mul 8
  have hsum := ((h1.add h2).add h3).add h4
  have hsqrt2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  convert hsum using 1
  · funext x
    simp [squareEnergy, Function.comp, c1, c2, c3, c4, hsqrt2]
    ring
  · ring

/-- From `M446` at a family minimiser: `sqMin < q < 1/3` and the height
stationarity relation `A + B - (1+r) C - (1-r) D = 0`. -/
theorem familyMin_height_stationary {f : ℝ → ℝ} {k : ℕ}
    (hfin : FiniteSpectrum f k) {q : ℝ} (hfam : FamilyMin f q) (hM446 : M446) :
    (sqMin < q ∧ q < (1 : ℝ)/3) ∧
      deriv f (c1 q) + deriv f (c2 q)
        - (1 + Real.sqrt 2 / 2) * deriv f (c3 q)
        - (1 - Real.sqrt 2 / 2) * deriv f (c4 q) = 0 := by
  have hb := familyMin_height_bounds k hfin hfam hM446
  refine ⟨hb, ?_⟩
  have hspec : Spectrum f := spectrum_of_finite hfin
  obtain ⟨hk, w, lam, c, hpos, hrep⟩ := hfin
  obtain ⟨h, hlow, hhigh, hderiv, huniq⟩ := hM446 f hspec
  have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := hfam.1
  have heq : q = h := by
    by_contra hne
    have he : squareEnergy f h < squareEnergy f q := huniq q hq01.1.le hq01.2 hne
    have hh01 : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [sqMin_pos], by linarith⟩
    have hle : Energy (dot f) (antiprism q) ≤ Energy (dot f) (antiprism h) :=
      hfam.2 h hh01
    rw [antiprism_energy (le_of_lt hq01.1) (le_of_lt hq01.2),
      antiprism_energy (by linarith [sqMin_pos] : 0 ≤ h) (by linarith : h ≤ 1)] at hle
    linarith
  rw [← heq] at hderiv
  have hcomp := squareEnergy_hasDerivAt w lam c hrep
    (le_of_lt (lt_trans sqMin_pos hb.1)) hb.2
  have hval : 8 * (deriv f (c1 q) + deriv f (c2 q)
      - (1 + Real.sqrt 2 / 2) * deriv f (c3 q)
      - (1 - Real.sqrt 2 / 2) * deriv f (c4 q)) = 0 :=
    hcomp.unique hderiv
  linarith

/-! ## Fourier decomposition of anti-periodic coefficient sequences -/

lemma three_mul_ang (j : Fin 8) :
    3 * ang j = ang ⟨(3 * j.val) % 8, by omega⟩ +
      (((3 * j.val) / 8 : ℕ) : ℝ) * (2 * Real.pi) := by
  have h : 3 * j.val = 8 * ((3 * j.val) / 8) + (3 * j.val) % 8 :=
    (Nat.div_add_mod (3 * j.val) 8).symm
  have h' : (3 * (j.val : ℝ)) =
      8 * (((3 * j.val) / 8 : ℕ) : ℝ) + (((3 * j.val) % 8 : ℕ) : ℝ) := by
    exact_mod_cast h
  simp only [ang]
  linear_combination (Real.pi / 4) * h'

lemma cos_three_ang (j : Fin 8) : Real.cos (3 * ang j) = cosTab ((3 * j.val) % 8) := by
  rw [three_mul_ang, Real.cos_add_nat_mul_two_pi]
  exact cos_ang ⟨(3 * j.val) % 8, by omega⟩

lemma sin_three_ang (j : Fin 8) : Real.sin (3 * ang j) = sinTab ((3 * j.val) % 8) := by
  rw [three_mul_ang, Real.sin_add_nat_mul_two_pi]
  exact sin_ang ⟨(3 * j.val) % 8, by omega⟩

lemma four_ang (j : Fin 8) : 4 * ang j = (j.val : ℝ) * Real.pi := by
  unfold ang; ring

lemma cos_four_ang (j : Fin 8) : Real.cos (4 * ang j) = eta j := by
  rw [four_ang, Real.cos_nat_mul_pi]
  rfl

lemma sin_four_ang (j : Fin 8) : Real.sin (4 * ang j) = 0 := by
  rw [four_ang, Real.sin_nat_mul_pi]

lemma eta_mul_cos (j : Fin 8) : eta j * Real.cos (ang j) = Real.cos (3 * ang j) := by
  have h := Real.cos_sub (4 * ang j) (ang j)
  rw [show 4 * ang j - ang j = 3 * ang j by ring, cos_four_ang, sin_four_ang] at h
  simpa using h.symm

lemma eta_mul_sin (j : Fin 8) : eta j * Real.sin (ang j) = - Real.sin (3 * ang j) := by
  have h := Real.sin_sub (4 * ang j) (ang j)
  rw [show 4 * ang j - ang j = 3 * ang j by ring, sin_four_ang, cos_four_ang] at h
  simp at h
  linarith

/-- First Fourier coefficient (cosine, frequency 1) of a cyclic sequence. -/
def fc1 (u : Fin 8 → ℝ) : ℝ := (1 / 4) * ∑ k : Fin 8, u k * Real.cos (ang k)

/-- First Fourier coefficient (sine, frequency 1) of a cyclic sequence. -/
def fs1 (u : Fin 8 → ℝ) : ℝ := (1 / 4) * ∑ k : Fin 8, u k * Real.sin (ang k)

/-- Third Fourier coefficient (cosine, frequency 3) of a cyclic sequence. -/
def fc3 (u : Fin 8 → ℝ) : ℝ := (1 / 4) * ∑ k : Fin 8, u k * Real.cos (3 * ang k)

/-- Third Fourier coefficient (sine, frequency 3) of a cyclic sequence. -/
def fs3 (u : Fin 8 → ℝ) : ℝ := (1 / 4) * ∑ k : Fin 8, u k * Real.sin (3 * ang k)

lemma sqrt2_mul_sqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← pow_two, Real.sq_sqrt (by norm_num)]

/-- Reconstruction of an anti-periodic sequence from frequencies `1` and `3`. -/
lemma antiPeriodic_repr (u : Fin 8 → ℝ) (hu : ∀ j, u (sh4 j) = - u j) (j : Fin 8) :
    u j = fc1 u * Real.cos (ang j) + fs1 u * Real.sin (ang j)
        + fc3 u * Real.cos (3 * ang j) + fs3 u * Real.sin (3 * ang j) := by
  have hu0 : u 4 = - u 0 := by simpa [sh4] using hu 0
  have hu1 : u 5 = - u 1 := by simpa [sh4] using hu 1
  have hu2 : u 6 = - u 2 := by simpa [sh4] using hu 2
  have hu3 : u 7 = - u 3 := by simpa [sh4] using hu 3
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases j
  all_goals
    simp [fc1, fs1, fc3, fs3, Fin.sum_univ_eight, hu0, hu1, hu2, hu3,
      cos_ang, sin_ang, cos_three_ang, sin_three_ang, cosTab, sinTab]
  all_goals ring_nf
  all_goals try rw [hs2sq]
  all_goals ring

lemma antiPeriodic_repr_eq_zero {u : Fin 8 → ℝ} (hu : ∀ j, u (sh4 j) = - u j)
    (h : fc1 u = 0 ∧ fs1 u = 0 ∧ fc3 u = 0 ∧ fs3 u = 0) : ∀ j, u j = 0 := by
  intro j
  rw [antiPeriodic_repr u hu j, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ring

/-! ## Fourier coefficients of the horizontal rotations -/

lemma uCoeff_vRotX {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin 8) :
    uCoeff q (vRotX q) j = - Real.sqrt q * Real.cos (3 * ang j) := by
  rw [uCoeff, vRotX, antiprism_cyc q h0 h1]
  simp [rotAx_apply, ec, Xc, inner_eq_sum_fin3]
  calc eta j * Real.sqrt q * Real.cos (ang j)
      = Real.sqrt q * (eta j * Real.cos (ang j)) := by ring
    _ = Real.sqrt q * Real.cos (3 * ang j) := by rw [eta_mul_cos]

lemma wCoeff_vRotX {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin 8) :
    wCoeff q (vRotX q) j = - Real.sin (3 * ang j) := by
  rw [wCoeff, vRotX, antiprism_cyc q h0 h1]
  simp [rotAx_apply, bc, Xc, inner_eq_sum_fin3]
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt h0
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have h1' : Real.sqrt q ^ 2 + Real.sqrt (1 - q) ^ 2 = 1 := by rw [hq, hR]; ring
  calc eta j * Real.sqrt q * (Real.sqrt q * Real.sin (ang j))
        + Real.sqrt (1 - q) * Real.sin (ang j) * (eta j * Real.sqrt (1 - q))
      = (eta j * Real.sin (ang j)) * (Real.sqrt q ^ 2 + Real.sqrt (1 - q) ^ 2) := by ring
    _ = eta j * Real.sin (ang j) := by rw [h1', mul_one]
    _ = - Real.sin (3 * ang j) := by rw [eta_mul_sin]

lemma uCoeff_vRotY {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin 8) :
    uCoeff q (vRotY q) j = Real.sqrt q * Real.sin (3 * ang j) := by
  rw [uCoeff, vRotY, antiprism_cyc q h0 h1]
  simp [rotAy_apply, ec, Xc, inner_eq_sum_fin3]
  have he : eta j * Real.sin (ang j) = - Real.sin (3 * ang j) := eta_mul_sin j
  calc -(eta j * Real.sqrt q * Real.sin (ang j))
      = - (Real.sqrt q * (eta j * Real.sin (ang j))) := by ring
    _ = Real.sqrt q * Real.sin (3 * ang j) := by rw [he]; ring

lemma wCoeff_vRotY {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin 8) :
    wCoeff q (vRotY q) j = - Real.cos (3 * ang j) := by
  rw [wCoeff, vRotY, antiprism_cyc q h0 h1]
  simp [rotAy_apply, bc, Xc, inner_eq_sum_fin3]
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt h0
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have h1' : Real.sqrt q ^ 2 + Real.sqrt (1 - q) ^ 2 = 1 := by rw [hq, hR]; ring
  calc -(eta j * Real.sqrt q * (Real.sqrt q * Real.cos (ang j)))
        + -(Real.sqrt (1 - q) * Real.cos (ang j) * (eta j * Real.sqrt (1 - q)))
      = -(eta j * Real.cos (ang j)) * (Real.sqrt q ^ 2 + Real.sqrt (1 - q) ^ 2) := by ring
    _ = -(eta j * Real.cos (ang j)) := by rw [h1', mul_one]
    _ = - Real.cos (3 * ang j) := by rw [eta_mul_cos]


lemma fourier_basis_coeffs :
    (fc1 (fun j => Real.cos (ang j)) = 1 ∧ fs1 (fun j => Real.cos (ang j)) = 0 ∧
     fc3 (fun j => Real.cos (ang j)) = 0 ∧ fs3 (fun j => Real.cos (ang j)) = 0) ∧
    (fc1 (fun j => Real.sin (ang j)) = 0 ∧ fs1 (fun j => Real.sin (ang j)) = 1 ∧
     fc3 (fun j => Real.sin (ang j)) = 0 ∧ fs3 (fun j => Real.sin (ang j)) = 0) ∧
    (fc1 (fun j => Real.cos (3 * ang j)) = 0 ∧ fs1 (fun j => Real.cos (3 * ang j)) = 0 ∧
     fc3 (fun j => Real.cos (3 * ang j)) = 1 ∧ fs3 (fun j => Real.cos (3 * ang j)) = 0) ∧
    (fc1 (fun j => Real.sin (3 * ang j)) = 0 ∧ fs1 (fun j => Real.sin (3 * ang j)) = 0 ∧
     fc3 (fun j => Real.sin (3 * ang j)) = 0 ∧ fs3 (fun j => Real.sin (3 * ang j)) = 1) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [fc1, fs1, fc3, fs3, Fin.sum_univ_eight, cos_ang, sin_ang,
      cos_three_ang, sin_three_ang, cosTab, sinTab] <;>
    nlinarith [hs2]

lemma sum_basis_linear (g : Fin 8 → ℝ) (u v : Fin 8 → ℝ) (a b : ℝ) :
    (∑ j : Fin 8, (a * u j + b * v j) * g j)
      = a * (∑ j : Fin 8, u j * g j) + b * (∑ j : Fin 8, v j * g j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma fc1_add_smul (u v : Fin 8 → ℝ) (a b : ℝ) :
    fc1 (fun j => a * u j + b * v j) = a * fc1 u + b * fc1 v := by
  unfold fc1; rw [sum_basis_linear]; ring

lemma fs1_add_smul (u v : Fin 8 → ℝ) (a b : ℝ) :
    fs1 (fun j => a * u j + b * v j) = a * fs1 u + b * fs1 v := by
  unfold fs1; rw [sum_basis_linear]; ring

lemma fc3_add_smul (u v : Fin 8 → ℝ) (a b : ℝ) :
    fc3 (fun j => a * u j + b * v j) = a * fc3 u + b * fc3 v := by
  unfold fc3; rw [sum_basis_linear]; ring

lemma fs3_add_smul (u v : Fin 8 → ℝ) (a b : ℝ) :
    fs3 (fun j => a * u j + b * v j) = a * fs3 u + b * fs3 v := by
  unfold fs3; rw [sum_basis_linear]; ring

lemma fc1_smul (g : Fin 8 → ℝ) (k : ℝ) : fc1 (fun j => k * g j) = k * fc1 g := by
  unfold fc1
  rw [show (∑ j : Fin 8, (k * g j) * Real.cos (ang j))
      = k * (∑ j : Fin 8, g j * Real.cos (ang j)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  ring

lemma fs1_smul (g : Fin 8 → ℝ) (k : ℝ) : fs1 (fun j => k * g j) = k * fs1 g := by
  unfold fs1
  rw [show (∑ j : Fin 8, (k * g j) * Real.sin (ang j))
      = k * (∑ j : Fin 8, g j * Real.sin (ang j)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  ring

lemma fc3_smul (g : Fin 8 → ℝ) (k : ℝ) : fc3 (fun j => k * g j) = k * fc3 g := by
  unfold fc3
  rw [show (∑ j : Fin 8, (k * g j) * Real.cos (3 * ang j))
      = k * (∑ j : Fin 8, g j * Real.cos (3 * ang j)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  ring

lemma fs3_smul (g : Fin 8 → ℝ) (k : ℝ) : fs3 (fun j => k * g j) = k * fs3 g := by
  unfold fs3
  rw [show (∑ j : Fin 8, (k * g j) * Real.sin (3 * ang j))
      = k * (∑ j : Fin 8, g j * Real.sin (3 * ang j)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  ring

lemma fc1_neg (g : Fin 8 → ℝ) : fc1 (fun j => - g j) = - fc1 g := by
  have h := fc1_smul g (-1)
  simpa using h

lemma fs1_neg (g : Fin 8 → ℝ) : fs1 (fun j => - g j) = - fs1 g := by
  have h := fs1_smul g (-1)
  simpa using h

lemma fc3_neg (g : Fin 8 → ℝ) : fc3 (fun j => - g j) = - fc3 g := by
  have h := fc3_smul g (-1)
  simpa using h

lemma fs3_neg (g : Fin 8 → ℝ) : fs3 (fun j => - g j) = - fs3 g := by
  have h := fs3_smul g (-1)
  simpa using h

theorem freq3_null_iff_rotational {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u w : Fin 8 → ℝ) (hu : ∀ j, u (sh4 j) = - u j) (hw : ∀ j, w (sh4 j) = - w j) :
    (fc1 u = 0 ∧ fs1 u = 0 ∧ fc1 w = 0 ∧ fs1 w = 0 ∧
      fc3 u = Real.sqrt q * fs3 w ∧ fs3 u = - Real.sqrt q * fc3 w) ↔
    ∃ c b : ℝ, mkVel q u w = c • vRotX q + b • vRotY q := by
  constructor
  · rintro ⟨h1u, h2u, h1w, h2w, h3u, h3w⟩
    refine ⟨- fs3 w, - fc3 w, ?_⟩
    have hcoord : ∀ j : Fin 8,
        mkVel q u w (cyc j) =
          (-fs3 w) • vRotX q (cyc j) + (-fc3 w) • vRotY q (cyc j) := by
      intro j
      have huj : u j = fc3 u * Real.cos (3 * ang j) + fs3 u * Real.sin (3 * ang j) := by
        conv_lhs => rw [antiPeriodic_repr u hu j]
        rw [h1u, h2u]; ring
      have hwj : w j = fc3 w * Real.cos (3 * ang j) + fs3 w * Real.sin (3 * ang j) := by
        conv_lhs => rw [antiPeriodic_repr w hw j]
        rw [h1w, h2w]; ring
      have hsc1 : u j = (-fs3 w) * (-Real.sqrt q * Real.cos (3 * ang j))
          + (-fc3 w) * (Real.sqrt q * Real.sin (3 * ang j)) := by
        rw [huj, h3u, h3w]; ring
      have hsc2 : w j = (-fs3 w) * (- Real.sin (3 * ang j))
          + (-fc3 w) * (- Real.cos (3 * ang j)) := by
        rw [hwj]; ring
      rw [mkVel_cyc,
        tangent_decomp hq0.le hq1.le (rotational_tangent (vRotX_rotational q)) j,
        tangent_decomp hq0.le hq1.le (rotational_tangent (vRotY_rotational q)) j,
        hsc1, hsc2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        uCoeff_vRotX hq0.le hq1.le, wCoeff_vRotX hq0.le hq1.le,
        uCoeff_vRotY hq0.le hq1.le, wCoeff_vRotY hq0.le hq1.le]
      simp only [smul_add, smul_smul, add_smul]
      module
    funext i
    have hi := hcoord (cycInv i)
    simpa [cyc_cycInv i] using hi
  · rintro ⟨c, b, hvel⟩
    obtain ⟨⟨-, -, -, -⟩, ⟨-, -, -, -⟩,
      ⟨h31, h32, h33, h34⟩, ⟨h41, h42, h43, h44⟩⟩ := fourier_basis_coeffs
    have hu_eq : ∀ j, u j = c * (-Real.sqrt q * Real.cos (3 * ang j))
        + b * (Real.sqrt q * Real.sin (3 * ang j)) := by
      intro j
      rw [← uCoeff_mkVel q u w j, hvel]
      have hlin : uCoeff q (c • vRotX q + b • vRotY q) j
          = c * uCoeff q (vRotX q) j + b * uCoeff q (vRotY q) j := by
        simp [uCoeff, inner_add_left, real_inner_smul_left]
      rw [hlin, uCoeff_vRotX hq0.le hq1.le, uCoeff_vRotY hq0.le hq1.le]
    have hw_eq : ∀ j, w j = c * (- Real.sin (3 * ang j))
        + b * (- Real.cos (3 * ang j)) := by
      intro j
      rw [← wCoeff_mkVel hq0.le hq1.le u w j, hvel]
      have hlin : wCoeff q (c • vRotX q + b • vRotY q) j
          = c * wCoeff q (vRotX q) j + b * wCoeff q (vRotY q) j := by
        simp [wCoeff, inner_add_left, real_inner_smul_left]
      rw [hlin, wCoeff_vRotX hq0.le hq1.le, wCoeff_vRotY hq0.le hq1.le]
    have hufun : u = fun j => (-c * Real.sqrt q) * Real.cos (3 * ang j)
        + (b * Real.sqrt q) * Real.sin (3 * ang j) := by
      funext j; rw [hu_eq j]; ring
    have hwfun : w = fun j => (-c) * Real.sin (3 * ang j)
        + (-b) * Real.cos (3 * ang j) := by
      funext j; rw [hw_eq j]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hufun, fc1_add_smul, h31, h41]; ring
    · rw [hufun, fs1_add_smul, h32, h42]; ring
    · rw [hwfun, fc1_add_smul, h41, h31]; ring
    · rw [hwfun, fs1_add_smul, h42, h32]; ring
    · rw [hufun, hwfun, fc3_add_smul, fs3_add_smul, h33, h43, h44, h34]; ring
    · rw [hufun, hwfun, fs3_add_smul, fc3_add_smul, h34, h44, h43, h33]; ring
theorem mkVel_rotational_iff_freq3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u w : Fin 8 → ℝ) (hu : ∀ j, u (sh4 j) = - u j) (hw : ∀ j, w (sh4 j) = - w j) :
    Rotational (antiprism q) (mkVel q u w) ↔
      (fc1 u = 0 ∧ fs1 u = 0 ∧ fc1 w = 0 ∧ fs1 w = 0 ∧
        fc3 u = Real.sqrt q * fs3 w ∧ fs3 u = - Real.sqrt q * fc3 w) := by
  constructor
  · intro hr
    have hodd : OddVelocity (mkVel q u w) := mkVel_odd u w hu hw
    obtain ⟨c, b, hcb⟩ := (rotational_odd_iff hq0 hq1 (mkVel q u w)).mp ⟨hr, hodd⟩
    exact (freq3_null_iff_rotational hq0 hq1 u w hu hw).mpr ⟨c, b, hcb⟩
  · intro h
    obtain ⟨c, b, hcb⟩ := (freq3_null_iff_rotational hq0 hq1 u w hu hw).mp h
    rw [hcb]
    exact rotational_add_smul (vRotX_rotational q) (vRotY_rotational q) c b

end Sphere.Proofs.M818Work.OddGeom
