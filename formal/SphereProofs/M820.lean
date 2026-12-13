import SphereTasks.Part1B
import SphereTasks.Part8AB
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M820Work

private lemma rimRadius_sq {h : ℝ} (hh : h ^ 2 ≤ 1) : rimRadius h ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hh)

private lemma rimRadius_bracket {h lo hi : ℝ} (hle1 : lo ^ 2 ≤ 1 - h ^ 2)
    (hle2 : 1 - h ^ 2 ≤ hi ^ 2) (hhi : 0 ≤ hi) :
    lo ≤ rimRadius h ∧ rimRadius h ≤ hi := by
  rw [rimRadius]
  exact ⟨Real.le_sqrt_of_sq_le hle1, Real.sqrt_le_iff.mpr ⟨hhi, hle2⟩⟩

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (xyz x₁ y₁ z₁) (xyz x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xyz, mul_comm]

private lemma norm_xyz_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]
  ring

private lemma sq_dot3_le (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) ^ 2 ≤
      (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2) := by
  have hid : (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2) -
      (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) ^ 2 =
      (x₁ * y₂ - y₁ * x₂) ^ 2 + (y₁ * z₂ - z₁ * y₂) ^ 2 + (z₁ * x₂ - x₁ * z₂) ^ 2 := by ring
  nlinarith only [hid, sq_nonneg (x₁ * y₂ - y₁ * x₂), sq_nonneg (y₁ * z₂ - z₁ * y₂),
    sq_nonneg (z₁ * x₂ - x₁ * z₂)]

private lemma abs_dot2_le {x₁ y₁ x₂ y₂ b₁ b₂ B : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 ≤ b₁) (h2 : x₂ ^ 2 + y₂ ^ 2 ≤ b₂)
    (hb1 : 0 ≤ b₁) (_hb2 : 0 ≤ b₂) (hB : 0 ≤ B) (hprod : b₁ * b₂ ≤ B ^ 2) :
    |x₁ * x₂ + y₁ * y₂| ≤ B := by
  have hcs := sq_dot3_le x₁ y₁ 0 x₂ y₂ 0
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hcs
  have hmul : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) ≤ b₁ * b₂ :=
    mul_le_mul h1 h2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) hb1
  have hsq : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ B ^ 2 := hcs.trans (hmul.trans hprod)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hB)

private def px (i : Fin 8) (u : ℝ) : ℝ :=
  if i = 0 then (19 / 25 : ℝ) * Real.cos u - rimRadius (19 / 25) * Real.sin u
  else if i = 1 then (19 / 25 : ℝ) * Real.cos u + rimRadius (19 / 25) * Real.sin u
  else if i = 2 then -(99 / 250 : ℝ)
  else if i = 3 then -(99 / 250 : ℝ)
  else if i = 4 then -(19 / 25 : ℝ)
  else if i = 5 then -(19 / 25 : ℝ)
  else (199 / 500 : ℝ) * Real.cos ((380 / 199 : ℝ) * u)

private def py (i : Fin 8) (u : ℝ) : ℝ :=
  if i = 0 then (19 / 25 : ℝ) * Real.sin u + rimRadius (19 / 25) * Real.cos u
  else if i = 1 then (19 / 25 : ℝ) * Real.sin u - rimRadius (19 / 25) * Real.cos u
  else if i = 2 then rimRadius (99 / 250)
  else if i = 3 then -rimRadius (99 / 250)
  else if i = 4 then 0
  else if i = 5 then 0
  else -((199 / 500 : ℝ) * Real.sin ((380 / 199 : ℝ) * u))

private def pz (i : Fin 8) : ℝ :=
  if i.val ≤ 3 then 0
  else if i = 4 then rimRadius (19 / 25)
  else if i = 5 then -rimRadius (19 / 25)
  else if i = 6 then rimRadius (199 / 500)
  else -rimRadius (199 / 500)

private def vx (i : Fin 8) (u : ℝ) : ℝ :=
  if i = 0 then -(19 / 25 : ℝ) * Real.sin u - rimRadius (19 / 25) * Real.cos u
  else if i = 1 then -(19 / 25 : ℝ) * Real.sin u + rimRadius (19 / 25) * Real.cos u
  else if i.val ≤ 5 then 0
  else -(19 / 25 : ℝ) * Real.sin ((380 / 199 : ℝ) * u)

private def vy (i : Fin 8) (u : ℝ) : ℝ :=
  if i = 0 then (19 / 25 : ℝ) * Real.cos u - rimRadius (19 / 25) * Real.sin u
  else if i = 1 then (19 / 25 : ℝ) * Real.cos u + rimRadius (19 / 25) * Real.sin u
  else if i.val ≤ 5 then 0
  else -(19 / 25 : ℝ) * Real.cos ((380 / 199 : ℝ) * u)

private def ax2 (i : Fin 8) (u : ℝ) : ℝ :=
  if i = 0 then -(19 / 25 : ℝ) * Real.cos u + rimRadius (19 / 25) * Real.sin u
  else if i = 1 then -(19 / 25 : ℝ) * Real.cos u - rimRadius (19 / 25) * Real.sin u
  else if i.val ≤ 5 then 0
  else -(1444 / 995 : ℝ) * Real.cos ((380 / 199 : ℝ) * u)

private def ay2 (i : Fin 8) (u : ℝ) : ℝ :=
  if i = 0 then -(19 / 25 : ℝ) * Real.sin u - rimRadius (19 / 25) * Real.cos u
  else if i = 1 then -(19 / 25 : ℝ) * Real.sin u + rimRadius (19 / 25) * Real.cos u
  else if i.val ≤ 5 then 0
  else (1444 / 995 : ℝ) * Real.sin ((380 / 199 : ℝ) * u)

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma ext_xyz {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    xyz x₁ y₁ z₁ = xyz x₂ y₂ z₂ := by
  rw [hx, hy, hz]

private lemma sqrt_eq_rim (a b : ℝ) (h : a = 1 - b ^ 2) : Real.sqrt a = rimRadius b := by
  rw [rimRadius, h]

private lemma neg_sqrt_eq_neg_rim (a b : ℝ) (h : a = 1 - b ^ 2) : -Real.sqrt a = -rimRadius b := by
  rw [rimRadius, h]

private lemma cos_neg_scale {a b c d : ℝ} (hab : a = -b) (hcd : c = d) :
    Real.cos a * c = d * Real.cos b := by
  rw [hab, hcd, Real.cos_neg, mul_comm]

private lemma sin_neg_scale {a b c d : ℝ} (hab : a = -b) (hcd : c = d) :
    Real.sin a * c = -(d * Real.sin b) := by
  rw [hab, hcd, Real.sin_neg]
  ring

private lemma anglePath_eq (u : ℝ) (i : Fin 8) :
    anglePath u i = xyz (px i u) (py i u) (pz i) := by
  fin_cases i <;> dsimp [anglePath, turn, pairPoint, pairBack, px, py, pz]
  · simp only [xyz0, xyz1, xyz2]; exact ext_xyz (by ring) (by ring) (by ring)
  · simp only [xyz0, xyz1, xyz2]; exact ext_xyz (by ring) (by ring) (by ring)
  · exact ext_xyz (by ring) (by ring) (sqrt_eq_rim _ _ (by norm_num))
  · exact ext_xyz (by ring) (by ring) (neg_sqrt_eq_neg_rim _ _ (by norm_num))
  · simp only [xyz0, xyz1, xyz2, mul_zero, sub_zero, add_zero, one_mul]
    exact ext_xyz (cos_neg_scale (by ring) (by ring)) (sin_neg_scale (by ring) (by ring))
      (sqrt_eq_rim _ _ (by norm_num))
  · simp only [xyz0, xyz1, xyz2, mul_zero, sub_zero, add_zero, one_mul]
    exact ext_xyz (cos_neg_scale (by ring) (by ring)) (sin_neg_scale (by ring) (by ring))
      (neg_sqrt_eq_neg_rim _ _ (by norm_num))

private lemma inner_anglePath (u : ℝ) (i j : Fin 8) :
    ⟪anglePath u i, anglePath u j⟫ = px i u * px j u + py i u * py j u + pz i * pz j := by
  rw [anglePath_eq, anglePath_eq, inner_xyz]

private lemma anglePath_unit (u : ℝ) : UnitPoints (anglePath u) := by
  intro i
  have hsq : ‖anglePath u i‖ ^ 2 = 1 := by
    rw [anglePath_eq, norm_xyz_sq]
    have hrr := rimRadius_sq (by norm_num : (19 / 25 : ℝ) ^ 2 ≤ 1)
    have hrb := rimRadius_sq (by norm_num : (99 / 250 : ℝ) ^ 2 ≤ 1)
    have hrd := rimRadius_sq (by norm_num : (199 / 500 : ℝ) ^ 2 ≤ 1)
    have hc1 := Real.sin_sq_add_cos_sq u
    have hc2 := Real.sin_sq_add_cos_sq ((380 / 199 : ℝ) * u)
    fin_cases i <;> dsimp [px, py, pz]
    · calc ((19 / 25 : ℝ) * Real.cos u - rimRadius (19 / 25) * Real.sin u) ^ 2 +
            ((19 / 25 : ℝ) * Real.sin u + rimRadius (19 / 25) * Real.cos u) ^ 2 + 0 ^ 2
          = ((19 / 25 : ℝ) ^ 2 + rimRadius (19 / 25) ^ 2) * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
        _ = 1 := by rw [hrr, hc1]; norm_num
    · calc ((19 / 25 : ℝ) * Real.cos u + rimRadius (19 / 25) * Real.sin u) ^ 2 +
            ((19 / 25 : ℝ) * Real.sin u - rimRadius (19 / 25) * Real.cos u) ^ 2 + 0 ^ 2
          = ((19 / 25 : ℝ) ^ 2 + rimRadius (19 / 25) ^ 2) * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
        _ = 1 := by rw [hrr, hc1]; norm_num
    · linear_combination hrb
    · linear_combination hrb
    · linear_combination hrr
    · linear_combination hrr
    · calc ((199 / 500 : ℝ) * Real.cos ((380 / 199 : ℝ) * u)) ^ 2 +
            (-((199 / 500 : ℝ) * Real.sin ((380 / 199 : ℝ) * u))) ^ 2 + rimRadius (199 / 500) ^ 2
          = (199 / 500 : ℝ) ^ 2 * (Real.sin ((380 / 199 : ℝ) * u) ^ 2 +
              Real.cos ((380 / 199 : ℝ) * u) ^ 2) + rimRadius (199 / 500) ^ 2 := by ring
        _ = 1 := by rw [hc2, hrd]; norm_num
    · calc ((199 / 500 : ℝ) * Real.cos ((380 / 199 : ℝ) * u)) ^ 2 +
            (-((199 / 500 : ℝ) * Real.sin ((380 / 199 : ℝ) * u))) ^ 2 + (-rimRadius (199 / 500)) ^ 2
          = (199 / 500 : ℝ) ^ 2 * (Real.sin ((380 / 199 : ℝ) * u) ^ 2 +
              Real.cos ((380 / 199 : ℝ) * u) ^ 2) + rimRadius (199 / 500) ^ 2 := by ring
        _ = 1 := by rw [hc2, hrd]; norm_num
  nlinarith only [norm_nonneg (anglePath u i), hsq]

private lemma config_of_maxLt {u : ℝ} (hmax : MaxLt (anglePath u) (61 / 200)) :
    Configuration (anglePath u) := by
  refine ⟨fun i j hij => ?_, anglePath_unit u⟩
  by_contra hne
  have hdot : ⟪anglePath u i, anglePath u j⟫ < 61 / 200 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmax i j hlt
    · rw [real_inner_comm]; exact hmax j i hgt
  rw [hij, real_inner_self_eq_norm_sq, anglePath_unit u j, one_pow] at hdot
  linarith only [hdot]

private lemma maxLt_anglePath_zero : MaxLt (anglePath 0) (61 / 200) := by
  have hrr : 64 / 100 ≤ rimRadius (19 / 25) ∧ rimRadius (19 / 25) ≤ 65 / 100 :=
    rimRadius_bracket (by norm_num) (by norm_num) (by norm_num)
  have hrb : 91 / 100 ≤ rimRadius (99 / 250) ∧ rimRadius (99 / 250) ≤ 92 / 100 :=
    rimRadius_bracket (by norm_num) (by norm_num) (by norm_num)
  have hrd : 91 / 100 ≤ rimRadius (199 / 500) ∧ rimRadius (199 / 500) ≤ 92 / 100 :=
    rimRadius_bracket (by norm_num) (by norm_num) (by norm_num)
  have hr_sq : rimRadius (19 / 25) ^ 2 = 1 - (19 / 25 : ℝ) ^ 2 :=
    rimRadius_sq (by norm_num)
  have hrb_sq : rimRadius (99 / 250) ^ 2 = 1 - (99 / 250 : ℝ) ^ 2 :=
    rimRadius_sq (by norm_num)
  have hrd_sq : rimRadius (199 / 500) ^ 2 = 1 - (199 / 500 : ℝ) ^ 2 :=
    rimRadius_sq (by norm_num)
  have h01 : (19 / 25 : ℝ) * (19 / 25) + rimRadius (19 / 25) * -rimRadius (19 / 25) < 61 / 200 := by
    nlinarith only [hr_sq]
  have h02 : (19 / 25 : ℝ) * -(99 / 250) + rimRadius (19 / 25) * rimRadius (99 / 250) < 61 / 200 := by
    nlinarith only [hrr.1, hrr.2, hrb.1, hrb.2]
  have h03 : (19 / 25 : ℝ) * -(99 / 250) + rimRadius (19 / 25) * -rimRadius (99 / 250) < 61 / 200 := by
    nlinarith only [hrr.1, hrb.1]
  have h46 : -(19 / 25 : ℝ) * (199 / 500) + rimRadius (19 / 25) * rimRadius (199 / 500) < 61 / 200 := by
    nlinarith only [hrr.1, hrr.2, hrd.1, hrd.2]
  have h47 : -(19 / 25 : ℝ) * (199 / 500) + rimRadius (19 / 25) * -rimRadius (199 / 500) < 61 / 200 := by
    nlinarith only [hrr.1, hrd.1]
  intro i j hij
  rw [inner_anglePath]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (dsimp [px, py, pz]; simp only [Real.cos_zero, Real.sin_zero, mul_zero, mul_one,
         add_zero, zero_add, sub_zero, neg_zero];
       linarith only [h01, h02, h03, h46, h47, hr_sq, hrb_sq, hrd_sq])

private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => f (g z)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x :=
  hf.add hg

private lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x :=
  hf.mul hg

private lemma hasDerivAt_cmul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  have h := hasDerivAt_mul' (hasDerivAt_const x c) hf
  convert h using 1
  ring

private lemma hasDerivAt_trig (a b u : ℝ) :
    HasDerivAt (fun t => a * Real.cos t + b * Real.sin t) (-a * Real.sin u + b * Real.cos u) u := by
  convert hasDerivAt_add' (hasDerivAt_cmul a (Real.hasDerivAt_cos u))
    (hasDerivAt_cmul b (Real.hasDerivAt_sin u)) using 1
  ring

private lemma hasDerivAt_id' (u : ℝ) : HasDerivAt (fun t : ℝ => t) 1 u :=
  hasDerivAt_id u

private lemma hasDerivAt_linear (c u : ℝ) : HasDerivAt (fun t : ℝ => c * t) c u := by
  convert hasDerivAt_mul' (hasDerivAt_const u c) (hasDerivAt_id' u) using 1
  ring

private lemma hasDerivAt_cos_mul (c u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (c * t)) (-Real.sin (c * u) * c) u :=
  hasDerivAt_comp' (Real.hasDerivAt_cos (c * u)) (hasDerivAt_linear c u)

private lemma hasDerivAt_sin_mul (c u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * u) * c) u :=
  hasDerivAt_comp' (Real.hasDerivAt_sin (c * u)) (hasDerivAt_linear c u)

private lemma hasDerivAt_eq_of {f g : ℝ → ℝ} {f' g' u : ℝ}
    (hg : HasDerivAt g g' u) (hf : ∀ t, f t = g t) (hv : f' = g') :
    HasDerivAt f f' u := by
  rw [show f = g from funext hf, hv]
  exact hg

private lemma hasDerivAt_px (i : Fin 8) (u : ℝ) : HasDerivAt (px i) (vx i u) u := by
  have hca := hasDerivAt_cos_mul (380 / 199 : ℝ) u
  fin_cases i
  · exact hasDerivAt_eq_of (hasDerivAt_trig (19 / 25 : ℝ) (-rimRadius (19 / 25)) u)
      (fun t => by simp [px]; ring) (by simp [vx]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_trig (19 / 25 : ℝ) (rimRadius (19 / 25)) u)
      (fun t => by simp [px]) (by simp [vx])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (-(99 / 250 : ℝ)))
      (fun t => by simp [px]) (by simp [vx])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (-(99 / 250 : ℝ)))
      (fun t => by simp [px]) (by simp [vx])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (-(19 / 25 : ℝ)))
      (fun t => by simp [px]) (by simp [vx])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (-(19 / 25 : ℝ)))
      (fun t => by simp [px]) (by simp [vx])
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (199 / 500 : ℝ) hca)
      (fun t => by simp [px]) (by simp [vx]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (199 / 500 : ℝ) hca)
      (fun t => by simp [px]) (by simp [vx]; ring)

private lemma hasDerivAt_py (i : Fin 8) (u : ℝ) : HasDerivAt (py i) (vy i u) u := by
  have hsa := hasDerivAt_sin_mul (380 / 199 : ℝ) u
  fin_cases i
  · exact hasDerivAt_eq_of (hasDerivAt_trig (rimRadius (19 / 25)) (19 / 25 : ℝ) u)
      (fun t => by simp [py]; ring) (by simp [vy]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_trig (-rimRadius (19 / 25)) (19 / 25 : ℝ) u)
      (fun t => by simp [py]; ring) (by simp [vy]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_const u (rimRadius (99 / 250)))
      (fun t => by simp [py]) (by simp [vy])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (-rimRadius (99 / 250)))
      (fun t => by simp [py]) (by simp [vy])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [py]) (by simp [vy])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [py]) (by simp [vy])
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (-(199 / 500 : ℝ)) hsa)
      (fun t => by simp [py]) (by simp [vy]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (-(199 / 500 : ℝ)) hsa)
      (fun t => by simp [py]) (by simp [vy]; ring)

private lemma hasDerivAt_vx (i : Fin 8) (u : ℝ) : HasDerivAt (vx i) (ax2 i u) u := by
  have hsa := hasDerivAt_sin_mul (380 / 199 : ℝ) u
  fin_cases i
  · exact hasDerivAt_eq_of (hasDerivAt_trig (-rimRadius (19 / 25)) (-(19 / 25 : ℝ)) u)
      (fun t => by simp [vx]; ring) (by simp [ax2]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_trig (rimRadius (19 / 25)) (-(19 / 25 : ℝ)) u)
      (fun t => by simp [vx]; ring) (by simp [ax2]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vx]) (by simp [ax2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vx]) (by simp [ax2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vx]) (by simp [ax2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vx]) (by simp [ax2])
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (-(19 / 25 : ℝ)) hsa)
      (fun t => by simp [vx]) (by simp [ax2]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (-(19 / 25 : ℝ)) hsa)
      (fun t => by simp [vx]) (by simp [ax2]; ring)

private lemma hasDerivAt_vy (i : Fin 8) (u : ℝ) : HasDerivAt (vy i) (ay2 i u) u := by
  have hca := hasDerivAt_cos_mul (380 / 199 : ℝ) u
  fin_cases i
  · exact hasDerivAt_eq_of (hasDerivAt_trig (19 / 25 : ℝ) (-rimRadius (19 / 25)) u)
      (fun t => by simp [vy]; ring) (by simp [ay2]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_trig (19 / 25 : ℝ) (rimRadius (19 / 25)) u)
      (fun t => by simp [vy]) (by simp [ay2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vy]) (by simp [ay2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vy]) (by simp [ay2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vy]) (by simp [ay2])
  · exact hasDerivAt_eq_of (hasDerivAt_const u (0 : ℝ))
      (fun t => by simp [vy]) (by simp [ay2])
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (-(19 / 25 : ℝ)) hca)
      (fun t => by simp [vy]) (by simp [ay2]; ring)
  · exact hasDerivAt_eq_of (hasDerivAt_cmul (-(19 / 25 : ℝ)) hca)
      (fun t => by simp [vy]) (by simp [ay2]; ring)

private lemma edge_hasDerivAt (i j : Fin 8) (u : ℝ) :
    HasDerivAt (fun t => ⟪anglePath t i, anglePath t j⟫)
      (vx i u * px j u + px i u * vx j u + (vy i u * py j u + py i u * vy j u)) u := by
  have he : (fun t => ⟪anglePath t i, anglePath t j⟫) =
      (fun t => px i t * px j t + py i t * py j t + pz i * pz j) :=
    funext fun t => inner_anglePath t i j
  rw [he]
  exact (((hasDerivAt_px i u).mul (hasDerivAt_px j u)).add
    ((hasDerivAt_py i u).mul (hasDerivAt_py j u))).add_const _

private lemma edge_deriv_hasDerivAt (i j : Fin 8) (u : ℝ) :
    HasDerivAt (fun t => vx i t * px j t + px i t * vx j t + (vy i t * py j t + py i t * vy j t))
      ((ax2 i u * px j u + vx i u * vx j u) + (vx i u * vx j u + px i u * ax2 j u) +
       ((ay2 i u * py j u + vy i u * vy j u) + (vy i u * vy j u + py i u * ay2 j u))) u :=
  (((hasDerivAt_vx i u).mul (hasDerivAt_px j u)).add
    ((hasDerivAt_px i u).mul (hasDerivAt_vx j u))).add
    (((hasDerivAt_vy i u).mul (hasDerivAt_py j u)).add
      ((hasDerivAt_py i u).mul (hasDerivAt_vy j u)))

private lemma norm2_bounds_zero (i : Fin 8) :
    px i 0 ^ 2 + py i 0 ^ 2 ≤ 1 ∧
    vx i 0 ^ 2 + vy i 0 ^ 2 ≤ 1 ∧
    ax2 i 0 ^ 2 + ay2 i 0 ^ 2 ≤ 9 / 4 := by
  have hrr := rimRadius_sq (by norm_num : (19 / 25 : ℝ) ^ 2 ≤ 1)
  have hrb := rimRadius_sq (by norm_num : (99 / 250 : ℝ) ^ 2 ≤ 1)
  fin_cases i <;> dsimp [px, py, vx, vy, ax2, ay2] <;>
    simp only [Real.cos_zero, Real.sin_zero, mul_zero, mul_one, add_zero, zero_add, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0)] <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hrr, hrb]

private lemma edge_zero_deriv_bounds (i j : Fin 8) :
    |⟪anglePath 0 i, anglePath 0 j⟫| ≤ 1 ∧
    |vx i 0 * px j 0 + px i 0 * vx j 0 + (vy i 0 * py j 0 + py i 0 * vy j 0)| ≤ 2 ∧
    |(ax2 i 0 * px j 0 + vx i 0 * vx j 0) + (vx i 0 * vx j 0 + px i 0 * ax2 j 0) +
      ((ay2 i 0 * py j 0 + vy i 0 * vy j 0) + (vy i 0 * vy j 0 + py i 0 * ay2 j 0))| ≤ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · have hcs := real_inner_le_norm (anglePath 0 i) (anglePath 0 j)
    have hcs' : -⟪anglePath 0 i, anglePath 0 j⟫ ≤ ‖anglePath 0 i‖ * ‖anglePath 0 j‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-anglePath 0 i) (anglePath 0 j)
    rw [anglePath_unit 0 i, anglePath_unit 0 j, mul_one] at hcs hcs'
    exact abs_le.mpr ⟨by linarith only [hcs'], hcs⟩
  · have hi := norm2_bounds_zero i
    have hj := norm2_bounds_zero j
    have h1 := abs_dot2_le hi.2.1 hj.1 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    have h2 := abs_dot2_le hi.1 hj.2.1 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    have hsum : vx i 0 * px j 0 + px i 0 * vx j 0 + (vy i 0 * py j 0 + py i 0 * vy j 0) =
        (vx i 0 * px j 0 + vy i 0 * py j 0) + (px i 0 * vx j 0 + py i 0 * vy j 0) := by ring
    rw [hsum]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  · have hi := norm2_bounds_zero i
    have hj := norm2_bounds_zero j
    have h1 := abs_dot2_le hi.2.2 hj.1 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num)
    have h2 := abs_dot2_le hi.1 hj.2.2 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num)
    have h3 := abs_dot2_le hi.2.1 hj.2.1 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    have hsum : (ax2 i 0 * px j 0 + vx i 0 * vx j 0) + (vx i 0 * vx j 0 + px i 0 * ax2 j 0) +
          ((ay2 i 0 * py j 0 + vy i 0 * vy j 0) + (vy i 0 * vy j 0 + py i 0 * ay2 j 0)) =
        (ax2 i 0 * px j 0 + ay2 i 0 * py j 0) +
          ((px i 0 * ax2 j 0 + py i 0 * ay2 j 0) + 2 * (vx i 0 * vx j 0 + vy i 0 * vy j 0)) := by ring
    rw [hsum]
    have hab1 := abs_add_le (ax2 i 0 * px j 0 + ay2 i 0 * py j 0)
      ((px i 0 * ax2 j 0 + py i 0 * ay2 j 0) + 2 * (vx i 0 * vx j 0 + vy i 0 * vy j 0))
    have hab2 := abs_add_le (px i 0 * ax2 j 0 + py i 0 * ay2 j 0)
      (2 * (vx i 0 * vx j 0 + vy i 0 * vy j 0))
    have h2abs : |2 * (vx i 0 * vx j 0 + vy i 0 * vy j 0)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h3]
    linarith only [hab1, hab2, h1, h2, h2abs]

private lemma exp_sub_one_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - 1| ≤ 2 * |y| ∧ Real.exp y ≤ 2 := by
  have hy_bd := abs_le.mp hy
  have hlo : 1 + y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  have hpos_den : 0 < 1 - y := by linarith only [hy_bd.2]
  have hinv_le : 1 - y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
  have hmul_le : (1 - y) * Real.exp y ≤ 1 := by
    calc (1 - y) * Real.exp y
        ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos y).le
      _ = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos y).ne']
  have hexp_le : Real.exp y ≤ (1 - y)⁻¹ := by
    calc Real.exp y
        = (1 - y)⁻¹ * ((1 - y) * Real.exp y) := by rw [inv_mul_cancel_left₀ hpos_den.ne']
      _ ≤ (1 - y)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hpos_den.le)
      _ = (1 - y)⁻¹ := mul_one _
  have hexp2 : Real.exp y ≤ 2 := by
    have h2 : (1 - y)⁻¹ ≤ 2 := by
      calc (1 - y)⁻¹ = (1 - y)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 - y)⁻¹ * (2 * (1 - y)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hy_bd.2]) (inv_nonneg.mpr hpos_den.le)
        _ = 2 := by field_simp [hpos_den.ne']
    exact hexp_le.trans h2
  have hub : Real.exp y - 1 ≤ 2 * |y| := by
    have hlin : (1 - y)⁻¹ - 1 ≤ 2 * |y| := by
      have hid : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp [hpos_den.ne']; ring
      rw [hid, div_le_iff₀ hpos_den]
      nlinarith only [hy_bd.1, hy_bd.2, le_abs_self y, neg_le_abs y]
    linarith only [hexp_le, hlin]
  have hlb : -(2 * |y|) ≤ Real.exp y - 1 := by
    linarith only [hlo, neg_le_abs y, abs_nonneg y]
  exact ⟨abs_le.mpr ⟨hlb, hub⟩, hexp2⟩

private lemma anglePath_symm (u : ℝ) (f : ℝ → ℝ) :
    Energy (dot f) (anglePath (-u)) = Energy (dot f) (anglePath u) := by
  let τ : Fin 8 → Fin 8 := ![1, 0, 3, 2, 4, 5, 6, 7]
  have hdot : ∀ i j : Fin 8, ⟪anglePath (-u) i, anglePath (-u) j⟫ =
      ⟪anglePath u (τ i), anglePath u (τ j)⟫ := by
    have hcoord : ∀ i : Fin 8,
        px i (-u) = px (τ i) u ∧ py i (-u) = -py (τ i) u ∧ pz i = pz (τ i) := by
      intro i
      have hmul_neg : (380 / 199 : ℝ) * (-u) = -((380 / 199 : ℝ) * u) := by ring
      fin_cases i <;>
        (dsimp [τ, px, py, pz]; refine ⟨?_, ?_, ?_⟩)
      all_goals try rw [hmul_neg]
      all_goals try rw [Real.cos_neg]
      all_goals try rw [Real.sin_neg]
      all_goals ring
    intro i j
    rw [inner_anglePath, inner_anglePath]
    obtain ⟨hx1, hy1, hz1⟩ := hcoord i
    obtain ⟨hx2, hy2, hz2⟩ := hcoord j
    rw [hx1, hx2, hy1, hy2, hz1, hz2]
    ring
  dsimp [Energy, dot]
  simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue]
  simp_rw [hdot, τ]
  norm_num [Fin.isValue]
  rw [real_inner_comm (anglePath u 1) (anglePath u 0),
    real_inner_comm (anglePath u 3) (anglePath u 2)]
  ring

private def fin1Equiv : (Fin 1 → Fin 3) ≃ Fin 3 where
  toFun f := f 0
  invFun b _ := b
  left_inv f := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl

private lemma moment1_anglePath (hM121 : M121) (u : ℝ) :
    moment (anglePath u) 1 =
      ((2 * (19 / 25 : ℝ) * Real.cos u - 2 * (99 / 250) - 2 * (19 / 25) +
          2 * (199 / 500) * Real.cos ((380 / 199 : ℝ) * u)) ^ 2 +
        (2 * (19 / 25 : ℝ) * Real.sin u - 2 * (199 / 500) * Real.sin ((380 / 199 : ℝ) * u)) ^ 2 - 8) / 2 := by
  have hm := hM121 8 1 (anglePath u) (anglePath_unit u)
  have hts : tensorSq (anglePath u) 1 = ‖∑ i : Fin 8, anglePath u i‖ ^ 2 := by
    unfold tensorSq
    have h1 : (∑ a : Fin 1 → Fin 3, (∑ i : Fin 8, ∏ j : Fin 1, anglePath u i (a j)) ^ 2) =
        ∑ b : Fin 3, (∑ i : Fin 8, anglePath u i b) ^ 2 :=
      Fintype.sum_equiv fin1Equiv _ (fun b : Fin 3 => (∑ i : Fin 8, anglePath u i b) ^ 2)
        fun f => by simp [fin1Equiv]
    have hsum_apply : ∀ b : Fin 3, (∑ i : Fin 8, anglePath u i) b = ∑ i : Fin 8, anglePath u i b := by
      intro b
      simp
    rw [h1, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, ← hsum_apply, sq]
  have hxsum : (∑ i : Fin 8, anglePath u i).ofLp 0 =
      2 * (19 / 25 : ℝ) * Real.cos u - 2 * (99 / 250) - 2 * (19 / 25) +
        2 * (199 / 500) * Real.cos ((380 / 199 : ℝ) * u) := by
    change ∑ i : Fin 8, (anglePath u i).ofLp 0 = _
    rw [Fin.sum_univ_eight]
    simp only [anglePath_eq]
    dsimp [px, xyz]
    ring
  have hysum : (∑ i : Fin 8, anglePath u i).ofLp 1 =
      2 * (19 / 25 : ℝ) * Real.sin u - 2 * (199 / 500) * Real.sin ((380 / 199 : ℝ) * u) := by
    change ∑ i : Fin 8, (anglePath u i).ofLp 1 = _
    rw [Fin.sum_univ_eight]
    simp only [anglePath_eq]
    dsimp [py, xyz]
    ring
  have hzsum : (∑ i : Fin 8, anglePath u i).ofLp 2 = 0 := by
    change ∑ i : Fin 8, (anglePath u i).ofLp 2 = 0
    rw [Fin.sum_univ_eight]
    simp only [anglePath_eq]
    dsimp [pz, xyz]
    ring
  have hnorm_sum : ‖∑ i : Fin 8, anglePath u i‖ ^ 2 =
      ((∑ i : Fin 8, anglePath u i).ofLp 0) ^ 2 +
        ((∑ i : Fin 8, anglePath u i).ofLp 1) ^ 2 +
        ((∑ i : Fin 8, anglePath u i).ofLp 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hts, hnorm_sum, hxsum, hysum, hzsum] at hm
  linarith only [hm]

private lemma neg_lt_half {x : ℝ} (hx : x < 0) : x < x / 2 ∧ x / 2 < 0 :=
  ⟨by linarith only [hx], by linarith only [hx]⟩

end M820Work
open M820Work

theorem verifiedM820 (hM121 : M121) : M820 := by
  intro s hs
  rcases hs with ⟨hs_pos, hs_hi⟩
  let F : ℝ → ℝ := fun u => Energy (dot (expPot s)) (anglePath u)
  let Sx : ℝ → ℝ := fun u => 2 * (19 / 25 : ℝ) * Real.cos u - 2 * (99 / 250) - 2 * (19 / 25) +
    2 * (199 / 500) * Real.cos ((380 / 199 : ℝ) * u)
  let Sx' : ℝ → ℝ := fun u => -(2 * (19 / 25 : ℝ) * Real.sin u) -
    2 * (19 / 25 : ℝ) * Real.sin ((380 / 199 : ℝ) * u)
  let Sx'' : ℝ := -(2 * (19 / 25 : ℝ)) - 2 * (1444 / 995 : ℝ)
  let Sy : ℝ → ℝ := fun u => 2 * (19 / 25 : ℝ) * Real.sin u -
    2 * (199 / 500) * Real.sin ((380 / 199 : ℝ) * u)
  let Sy' : ℝ → ℝ := fun u => 2 * (19 / 25 : ℝ) * Real.cos u -
    2 * (19 / 25 : ℝ) * Real.cos ((380 / 199 : ℝ) * u)
  let mom1' : ℝ → ℝ := fun u => Sx u * Sx' u + Sy u * Sy' u
  let edge : Fin 8 → Fin 8 → ℝ → ℝ := fun i j u => ⟪anglePath u i, anglePath u j⟫
  let edge' : Fin 8 → Fin 8 → ℝ → ℝ := fun i j u =>
    vx i u * px j u + px i u * vx j u + (vy i u * py j u + py i u * vy j u)
  let edge''₀ : Fin 8 → Fin 8 → ℝ := fun i j =>
    (ax2 i 0 * px j 0 + vx i 0 * vx j 0) + (vx i 0 * vx j 0 + px i 0 * ax2 j 0) +
      ((ay2 i 0 * py j 0 + vy i 0 * vy j 0) + (vy i 0 * vy j 0 + py i 0 * ay2 j 0))
  let R' : ℝ → ℝ := fun u =>
    ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      s * (Real.exp (s * edge i j u) - 1) * edge' i j u
  let R''₀ : ℝ :=
    ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (s ^ 2 * Real.exp (s * edge i j 0) * edge' i j 0 ^ 2 +
        s * (Real.exp (s * edge i j 0) - 1) * edge''₀ i j)
  let F' : ℝ → ℝ := fun u => s * mom1' u + R' u
  have hF_split : ∀ u : ℝ, F u = 28 + s * moment (anglePath u) 1 +
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (Real.exp (s * edge i j u) - 1 - s * edge i j u) := by
    intro u
    have hcnt : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ)) = 28 := by
      simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue]; norm_num
    dsimp [F, Energy, dot, expPot, moment, edge]
    simp only [pow_one]
    have hid : ∀ i : Fin 8,
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), Real.exp (s * ⟪anglePath u i, anglePath u j⟫) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
          ((1 + s * ⟪anglePath u i, anglePath u j⟫) +
            (Real.exp (s * ⟪anglePath u i, anglePath u j⟫) - 1 - s * ⟪anglePath u i, anglePath u j⟫)) := by
      intro i
      refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
          Real.exp (s * ⟪anglePath u i, anglePath u j⟫)
        = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
            ((1 + s * ⟪anglePath u i, anglePath u j⟫) +
              (Real.exp (s * ⟪anglePath u i, anglePath u j⟫) - 1 - s * ⟪anglePath u i, anglePath u j⟫)) :=
          Finset.sum_congr rfl fun i _ => hid i
      _ = (28 + s * ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
            ⟪anglePath u i, anglePath u j⟫) +
          ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
            (Real.exp (s * ⟪anglePath u i, anglePath u j⟫) - 1 - s * ⟪anglePath u i, anglePath u j⟫) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, hcnt]
  have hSx_d : ∀ u : ℝ, HasDerivAt Sx (Sx' u) u := by
    intro u
    have h1 := hasDerivAt_cmul (2 * (19 / 25 : ℝ)) (Real.hasDerivAt_cos u)
    have h2 := hasDerivAt_cmul (2 * (199 / 500 : ℝ)) (hasDerivAt_cos_mul (380 / 199 : ℝ) u)
    convert hasDerivAt_add' (hasDerivAt_add' h1 (hasDerivAt_const u (-(2 * (99 / 250 : ℝ) + 2 * (19 / 25))))) h2 using 1
    · funext t; dsimp [Sx]; ring
    · dsimp [Sx']; ring
  have hSy_d : ∀ u : ℝ, HasDerivAt Sy (Sy' u) u := by
    intro u
    have h1 := hasDerivAt_cmul (2 * (19 / 25 : ℝ)) (Real.hasDerivAt_sin u)
    have h2 := hasDerivAt_cmul (-(2 * (199 / 500 : ℝ))) (hasDerivAt_sin_mul (380 / 199 : ℝ) u)
    convert hasDerivAt_add' h1 h2 using 1
    · funext t; dsimp [Sy]; ring
    · dsimp [Sy']; ring
  have hF1 : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have hm1 : HasDerivAt (fun t => moment (anglePath t) 1) (mom1' u) u := by
      have hm_eq : (fun t => moment (anglePath t) 1) = (fun t => (Sx t ^ 2 + Sy t ^ 2 - 8) / 2) :=
        funext fun t => moment1_anglePath hM121 t
      rw [hm_eq]
      have hsqx : HasDerivAt (fun t => Sx t ^ 2) (2 * Sx u * Sx' u) u := by
        convert (hSx_d u).mul (hSx_d u) using 1
        · funext t; simp only [Pi.mul_apply]; ring
        · ring
      have hsqy : HasDerivAt (fun t => Sy t ^ 2) (2 * Sy u * Sy' u) u := by
        convert (hSy_d u).mul (hSy_d u) using 1
        · funext t; simp only [Pi.mul_apply]; ring
        · ring
      convert (((hsqx.add hsqy).sub_const 8).div_const 2) using 1
      dsimp [mom1']; ring
    have hR1 : HasDerivAt (fun t => ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (Real.exp (s * edge i j t) - 1 - s * edge i j t)) (R' u) u := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have he := edge_hasDerivAt i j u
      have hexp : HasDerivAt (fun t => Real.exp (s * edge i j t))
          (Real.exp (s * edge i j u) * (s * edge' i j u)) u :=
        HasDerivAt.exp (he.const_mul s)
      convert ((hexp.sub_const 1).sub (he.const_mul s)) using 1
      ring
    have hFeq : F = (fun t => 28 + s * moment (anglePath t) 1 +
        ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (Real.exp (s * edge i j t) - 1 - s * edge i j t)) := funext hF_split
    rw [hFeq]
    exact (((hm1.const_mul s).const_add 28).add hR1)
  have hSx'_d0 : HasDerivAt Sx' Sx'' 0 := by
    have h1 := hasDerivAt_cmul (-(2 * (19 / 25 : ℝ))) (Real.hasDerivAt_sin 0)
    have h2 := hasDerivAt_cmul (-(2 * (19 / 25 : ℝ))) (hasDerivAt_sin_mul (380 / 199 : ℝ) 0)
    convert hasDerivAt_add' h1 h2 using 1
    · funext t; dsimp [Sx']; ring
    · dsimp [Sx'']; simp only [mul_zero, Real.cos_zero]; ring
  have hSy'_d0 : HasDerivAt Sy' 0 0 := by
    have h1 := hasDerivAt_cmul (2 * (19 / 25 : ℝ)) (Real.hasDerivAt_cos 0)
    have h2 := hasDerivAt_cmul (-(2 * (19 / 25 : ℝ))) (hasDerivAt_cos_mul (380 / 199 : ℝ) 0)
    convert hasDerivAt_add' h1 h2 using 1
    · funext t; dsimp [Sy']; ring
    · simp only [mul_zero, Real.sin_zero]; ring
  have hm1''0 : HasDerivAt mom1' (Sx 0 * Sx'') 0 := by
    have hSx0' : Sx' 0 = 0 := by simp [Sx']
    have hSy0 : Sy 0 = 0 := by simp [Sy]
    have hSy0' : Sy' 0 = 0 := by simp [Sy']
    have hx := (hSx_d 0).mul hSx'_d0
    have hy := (hSy_d 0).mul hSy'_d0
    convert hx.add hy using 1
    rw [hSx0', hSy0, hSy0']
    ring
  have hR'2 : HasDerivAt R' R''₀ 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hexp : HasDerivAt (fun t => Real.exp (s * edge i j t) - 1)
        (Real.exp (s * edge i j 0) * (s * edge' i j 0)) 0 :=
      (HasDerivAt.exp ((edge_hasDerivAt i j 0).const_mul s)).sub_const 1
    have hprod := (hexp.const_mul s).mul (edge_deriv_hasDerivAt i j 0)
    convert hprod using 1
    ring
  have hF2 : HasDerivAt F' (s * (Sx 0 * Sx'') + R''₀) 0 :=
    (hm1''0.const_mul s).add hR'2
  have hF2_lt : s * (Sx 0 * Sx'') + R''₀ < 0 := by
    have hmain : Sx 0 * Sx'' = -(11001 / 621875 : ℝ) := by
      dsimp [Sx, Sx'']; simp only [Real.cos_zero, mul_zero]; norm_num
    have hterm_ub : ∀ i j : Fin 8,
        s ^ 2 * Real.exp (s * edge i j 0) * edge' i j 0 ^ 2 +
          s * (Real.exp (s * edge i j 0) - 1) * edge''₀ i j ≤ 18 * s ^ 2 := by
      intro i j
      obtain ⟨he0, he1, he2⟩ := edge_zero_deriv_bounds i j
      have hsy_abs : |s * edge i j 0| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hs_pos]
        nlinarith only [hs_pos, hs_hi, he0]
      obtain ⟨hexp_sub, hexp_ub⟩ := exp_sub_one_le hsy_abs
      have hexp_sub' : |Real.exp (s * edge i j 0) - 1| ≤ 2 * s := by
        have hsy_le : |s * edge i j 0| ≤ s := by
          rw [abs_mul, abs_of_pos hs_pos]
          nlinarith only [hs_pos, he0]
        linarith only [hexp_sub, hsy_le]
      have he1_sq : edge' i j 0 ^ 2 ≤ 4 := by
        have h := sq_le_sq' (abs_le.mp he1).1 (abs_le.mp he1).2
        linarith only [h]
      have ht1 : s ^ 2 * Real.exp (s * edge i j 0) * edge' i j 0 ^ 2 ≤ 8 * s ^ 2 := by
        have h_le : Real.exp (s * edge i j 0) * edge' i j 0 ^ 2 ≤ 8 :=
          (mul_le_mul hexp_ub he1_sq (sq_nonneg _) (by norm_num)).trans (by norm_num)
        calc s ^ 2 * Real.exp (s * edge i j 0) * edge' i j 0 ^ 2
            = s ^ 2 * (Real.exp (s * edge i j 0) * edge' i j 0 ^ 2) := by ring
          _ ≤ s ^ 2 * 8 := mul_le_mul_of_nonneg_left h_le (sq_nonneg s)
          _ = 8 * s ^ 2 := by ring
      have ht2 : s * (Real.exp (s * edge i j 0) - 1) * edge''₀ i j ≤ 10 * s ^ 2 := by
        have hprod := mul_le_mul hexp_sub' he2 (abs_nonneg _) (by linarith only [hs_pos])
        have hmul_le : (Real.exp (s * edge i j 0) - 1) * edge''₀ i j ≤
            |Real.exp (s * edge i j 0) - 1| * |edge''₀ i j| := by
          rw [← abs_mul]; exact le_abs_self _
        have h10 : (Real.exp (s * edge i j 0) - 1) * edge''₀ i j ≤ 10 * s :=
          hmul_le.trans (by linarith only [hprod])
        calc s * (Real.exp (s * edge i j 0) - 1) * edge''₀ i j
            = s * ((Real.exp (s * edge i j 0) - 1) * edge''₀ i j) := by ring
          _ ≤ s * (10 * s) := mul_le_mul_of_nonneg_left h10 hs_pos.le
          _ = 10 * s ^ 2 := by ring
      linarith only [ht1, ht2]
    have hR''_ub : R''₀ ≤ 504 * s ^ 2 := by
      have h28 : (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ)) = 28 := by
        simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue]; norm_num
      have hcnt : (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (18 * s ^ 2 : ℝ)) =
          504 * s ^ 2 := by
        have hmul : (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (18 * s ^ 2 : ℝ)) =
            (18 * s ^ 2) * ∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => (mul_one _).symm
        rw [hmul, h28]
        ring
      dsimp [R''₀]
      calc ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (s ^ 2 * Real.exp (s * edge i j 0) * edge' i j 0 ^ 2 +
                s * (Real.exp (s * edge i j 0) - 1) * edge''₀ i j)
          ≤ ∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (18 * s ^ 2 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_ub i j
        _ = 504 * s ^ 2 := hcnt
    have hs2_le : 504 * s ^ 2 ≤ (504 / 100000 : ℝ) * s := by nlinarith only [hs_pos, hs_hi]
    rw [hmain]
    nlinarith only [hs_pos, hR''_ub, hs2_le]
  have h_id2 : iteratedDeriv 2 F 0 = s * (Sx 0 * Sx'') + R''₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have hF1' : deriv F = F' := funext fun t => (hF1 t).deriv
    rw [hF1', hF2.deriv]
  refine ⟨by rw [h_id2]; exact hF2_lt, ?_⟩
  have hF'0 : F' 0 = 0 := by
    have hneg_id : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
      convert hasDerivAt_linear (-1 : ℝ) 0 using 1
      · funext t; ring
    have hF_0 : HasDerivAt F (F' 0) (-0 : ℝ) := by rw [neg_zero]; exact hF1 0
    have hrev : HasDerivAt (fun t => F (-t)) (-F' 0) 0 := by
      convert hasDerivAt_comp' hF_0 hneg_id using 1
      ring
    have heq : (fun t => F (-t)) = F := funext fun t => anglePath_symm t (expPot s)
    rw [heq] at hrev
    have hneg : F' 0 = -F' 0 := (hF1 0).unique hrev
    linarith only [hneg]
  have hev_edge : ∀ i j : Fin 8, i < j → ∀ᶠ u in 𝓝 (0 : ℝ), edge i j u < 61 / 200 := fun i j hij =>
    ((edge_hasDerivAt i j 0).continuousAt).eventually_lt continuousAt_const (maxLt_anglePath_zero i j hij)
  have hev_max : ∀ᶠ u in 𝓝 (0 : ℝ), MaxLt (anglePath u) (61 / 200) := by
    have h_pair : ∀ p : Fin 8 × Fin 8, ∀ᶠ u in 𝓝 (0 : ℝ), p.1 < p.2 → edge p.1 p.2 u < 61 / 200 := by
      intro p
      by_cases hij : p.1 < p.2
      · exact (hev_edge p.1 p.2 hij).mono fun u hu _ => hu
      · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    have hev_finset : ∀ T : Finset (Fin 8 × Fin 8),
        ∀ᶠ u in 𝓝 (0 : ℝ), ∀ p ∈ T, p.1 < p.2 → edge p.1 p.2 u < 61 / 200 := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact Filter.Eventually.of_forall fun _ _ hp => absurd hp (by simp)
      | @insert a T ha ih =>
        refine (h_pair a).and ih |>.mono fun u ⟨hu1, hu2⟩ p hp hij => ?_
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hu1 hij
        · exact hu2 p hp' hij
    exact (hev_finset Finset.univ).mono fun u hu i j hij => hu (i, j) (Finset.mem_univ _) hij
  obtain ⟨hL_lt, hhalf_neg⟩ := neg_lt_half hF2_lt
  have hslope : ∀ᶠ u in 𝓝[≠] (0 : ℝ), (F' u - F' 0) / (u - 0) < (s * (Sx 0 * Sx'') + R''₀) / 2 := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hF2).eventually (gt_mem_nhds hL_lt)
    refine h.mono fun u hu => ?_
    rwa [slope_def_field] at hu
  have hev_deriv_neg : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < u → F' u < 0 := by
    have hnh := eventually_nhdsWithin_iff.mp hslope
    refine hnh.mono fun u hu hu_pos => ?_
    have hlt := hu hu_pos.ne'
    rw [hF'0, sub_zero, sub_zero] at hlt
    have hlt0 : F' u / u < 0 := lt_trans hlt hhalf_neg
    have hmul := mul_lt_mul_of_pos_right hlt0 hu_pos
    rwa [div_mul_cancel₀ _ hu_pos.ne', zero_mul] at hmul
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hev_max.and hev_deriv_neg)
  refine ⟨δ, hδ_pos, fun u hu_abs hu_ne => ?_⟩
  have hdist : dist u 0 < δ := by rwa [Real.dist_eq, sub_zero]
  have hdist_neg : dist (-u) 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_neg]
  have hmax_u : MaxLt (anglePath u) (61 / 200) := (hδ_prop hdist).1
  refine ⟨config_of_maxLt hmax_u, hmax_u, (anglePath_symm u (expPot s)).symm, ?_⟩
  have hpos_dec : ∀ y : ℝ, 0 < y → |y| < δ → F y < F 0 := by
    intro y hy_pos hy_abs
    have hcont : ContinuousOn F (Set.Icc 0 y) :=
      fun t _ => (hF1 t).continuousAt.continuousWithinAt
    have hder : ∀ t ∈ Set.Ioo 0 y, HasDerivAt F (F' t) t := fun t _ => hF1 t
    obtain ⟨ξ, ⟨hξ0, hξy⟩, hξeq⟩ := exists_hasDerivAt_eq_slope F F' hy_pos hcont hder
    have hξdist : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]
      exact hξy.trans (by rwa [← abs_of_pos hy_pos])
    have hF'ξ : F' ξ < 0 := (hδ_prop hξdist).2 hξ0
    rw [sub_zero, eq_div_iff hy_pos.ne'] at hξeq
    have hmul : F' ξ * y < 0 := mul_neg_of_neg_of_pos hF'ξ hy_pos
    linarith only [hξeq, hmul]
  rcases lt_or_gt_of_ne hu_ne with hneg | hpos
  · exact lt_of_eq_of_lt (anglePath_symm u (expPot s)).symm
      (hpos_dec (-u) (neg_pos.mpr hneg) (by rwa [abs_neg]))
  · exact hpos_dec u hpos hu_abs

end Sphere.Proofs
