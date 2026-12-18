import SphereTasks.Part5C
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# M594-only conditional bridge

This file isolates the M594 inequality from the external eight-point
reduction.  It uses only `SphereTasks.Part5C`, avoids all seven-point
material, and does not reproduce the equality/congruence conclusion.

The first namespace copies verbatim the definitions and the final theorem
signature from the pinned upstream repository

  lukasliehr/Energy-Minimization-8-Points
  commit 51c415bc78d4c3b164e4296d458a9d0e98c3f74d

at `LeanCode/AllS/ThomsonCompact/Main/Bridge.lean` (lines 24-68) and
`LeanCode/AllS/ThomsonCompact/Main/Final.lean` (lines 46-51).

Local anchors:
* `formal/SphereTasks/Part5C.lean:6-22` : `bestRieszHeight`, `M594`
* `formal/SphereTasks/Part5.lean:636-637` : `rieszNormal`
* `formal/SphereStatements.lean:17-35` : `Configuration`, `Energy`, `dot`
* `formal/SphereTasks/Common.lean:66-72` : `polar`, `antiprism`
* `formal/external/Bridges.lean:112-181` : square, external energy,
  per-edge conversion, and affine energy conversion

The main results below are:
* `M594Upstream.AllSStatement` : the exact type of
  `ThomsonCompact.Statement.all_s_global_optimality`;
* `ReducedM594Input` : the order-only positive-exponent input that is
  actually sufficient for M594;
* `EightInputM594` : a task-local EightInput-shaped predicate;
* `m594_of_exactUpstream : M594Upstream.AllSStatement → Sphere.Tasks.M594`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Real

namespace M594Upstream

/-- Three-dimensional Euclidean space, copied from the pinned upstream file. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eight distinct points on the unit sphere, copied from the pinned upstream file. -/
def IsConfiguration (Y : Fin 8 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The unscaled `E_s`, copied from `ThomsonCompact.Main.Bridge` (no division by `s`). -/
def E (s : ℝ) (Y : Fin 8 → Point) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

/-- Congruence up to an orthogonal transformation and a permutation. -/
def Congruent (Y Z : Fin 8 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)),
    ∀ i, Y i = U (Z (σ i))

/-- Global minimum with exact congruence equality case. -/
def IsUniqueMinimizer (s : ℝ) (Z : Fin 8 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E s Z ≤ E s Y ∧ (E s Y = E s Z ↔ Congruent Y Z)

/-- The square antiprism `X(a)`, copied from the pinned upstream file. -/
def X (a : ℝ) : Fin 8 → Point :=
  let r := √(1 - a)
  let h := √a
  let d := r / √2
  ![!₂[r, 0, h], !₂[0, r, h], !₂[-r, 0, h], !₂[0, -r, h],
    !₂[d, d, -h], !₂[-d, d, -h], !₂[-d, -d, -h], !₂[d, -d, -h]]

/-- The four squared distances in `X(a)`, copied verbatim. -/
def dA (a : ℝ) : ℝ := 2 * (1 - a)
def dB (a : ℝ) : ℝ := 4 * (1 - a)
def dC (a : ℝ) : ℝ := 2 - √2 + (2 + √2) * a
def dD (a : ℝ) : ℝ := 2 + √2 + (2 - √2) * a

/-- The stationarity equation, copied verbatim. -/
def F (s a : ℝ) : ℝ :=
  let q := 1 + s / 2
  16 * dA a ^ (-q) + 16 * dB a ^ (-q)
    - 8 * (2 + √2) * dC a ^ (-q) - 8 * (2 - √2) * dD a ^ (-q)

/-- Exact statement type of `ThomsonCompact.Statement.all_s_global_optimality`. -/
def AllSStatement : Prop :=
    ∃ a : ℝ → ℝ,
      (∀ s ≥ (0 : ℝ), a s ∈ Set.Ioo 0 1 ∧
        ∀ b ∈ Set.Ioo (0 : ℝ) 1, F s b = 0 ↔ b = a s) ∧
      a 0 = (2 * √58 - 13) / 7 ∧
      ∀ s ≥ (0 : ℝ), IsUniqueMinimizer s (X (a s))

end M594Upstream

namespace Sphere.External.M594

open Sphere Sphere.Tasks

/-- Order-matched version of `Configuration`, copied from `Bridges.lean`. -/
def unitInjective {n : ℕ} (X : Points n) := (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- The antiprism in explicit coordinates, copied from `Bridges.lean`. -/
def square (a : ℝ) : Points 8 :=
  let r := √(1-a)
  let h := √a
  let d := r / √2
  ![xyz r 0 h, xyz 0 r h, xyz (-r) 0 h, xyz 0 (-r) h,
    xyz d d (-h), xyz (-d) d (-h), xyz (-d) (-d) (-h), xyz d (-d) (-h)]

/-- The unscaled external energy, copied from `Bridges.lean`. -/
def externalE (s : ℝ) (Y : Points 8) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

/-- M594-only EightInput-shaped input: positive exponents, inequality only. -/
def EightInputM594 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ a ∈ Set.Ioo (0 : ℝ) 1,
    unitInjective (square a) ∧ ∀ Y : Points 8, unitInjective Y →
      externalE s (square a) ≤ externalE s Y

/-- Order-only input in the exact upstream vocabulary: no root equation,
zero-height value, uniqueness, or congruence clause is required. -/
def ReducedM594Input : Prop :=
  ∀ s : ℝ, 0 < s → ∃ a ∈ Set.Ioo (0 : ℝ) 1,
    M594Upstream.IsConfiguration (M594Upstream.X a) ∧
      ∀ Y : Fin 8 → M594Upstream.Point, M594Upstream.IsConfiguration Y →
        M594Upstream.E s (M594Upstream.X a) ≤ M594Upstream.E s Y

/-- `square a` equals the Sphere antiprism for `0 ≤ a`. -/
theorem square_eq {a : ℝ} (ha : 0 ≤ a) : square a = antiprism a := by
  have hc : cos (3 * (π / 2)) = 0 := by
    rw [show 3 * (π / 2) = π + π / 2 by ring, cos_add]
    simp
  have hs : sin (3 * (π / 2)) = -1 := by
    rw [show 3 * (π / 2) = π + π / 2 by ring, sin_add]
    simp
  have hd : (√(2 : ℝ))⁻¹ = √2 / 2 := by
    have hpos : 0 < √(2 : ℝ) := by positivity
    apply (inv_eq_iff_eq_inv.mpr ?_)
    rw [inv_div]
    exact (eq_div_iff hpos.ne').mpr (by rw [← sq, sq_sqrt (by norm_num)])
  funext i
  fin_cases i <;> norm_num [square, antiprism, polar, neg_sq, sq_sqrt ha,
    cos_add, sin_add, cos_pi_div_four, sin_pi_div_four, hc, hs,
    show 2 * (π / 2) = π by ring]
  all_goals simp only [div_eq_mul_inv,hd]

/-- The upstream coordinate expression and the task-local expression agree. -/
theorem X_eq_square (a : ℝ) : M594Upstream.X a = square a := by
  funext i
  fin_cases i <;> rfl

/-- The upstream antiprism is the task-local antiprism for `0 ≤ a`. -/
theorem X_eq_antiprism {a : ℝ} (ha : 0 ≤ a) : M594Upstream.X a = antiprism a :=
  (X_eq_square a).trans (square_eq ha)

/-- The upstream energy and the task-local energy are definitionally equal. -/
theorem E_eq_externalE (s : ℝ) (Y : Points 8) : M594Upstream.E s Y = externalE s Y := rfl

/-- Chord-length form of the dot-product energy (local copy of
`Sphere.chord_energy_eq`; avoids `SphereFinite`). -/
theorem chord_energy_eq {n : ℕ} (X : Points n) (hx : Configuration X) (f : ℝ → ℝ) :
    Energy (chord (fun d => f (1 - d/2))) X = Energy (dot f) X := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f (1 - ‖X i - X j‖^2 / 2) = f ⟪X i,X j⟫
  rw [norm_sub_sq_real, hx.2 i, hx.2 j]
  congr 1
  ring

/-- The positive-exponent normalization coefficient, copied from `Bridges.lean`. -/
def scale (p : ℝ) := if p = 0 then 2 else 2 ^ p / p

/-- The positive-exponent additive constant, copied from `Bridges.lean`. -/
def offset (p : ℝ) := if p = 0 then log 2 else -(1/p)

/-- Exponential-height per-edge conversion, copied from `Bridges.lean`. -/
theorem per_edge {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < d) :
    rieszNormal p (1 - d^2/2) =
    scale p * (if 2*p = 0 then -log d else d ^ (-(2*p))) + offset p := by
  unfold rieszNormal
  rw [show 1 - (1 - d^2 / 2) = d^2 / 2 by ring]
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [scale, offset, mul_zero, ite_true]
    rw [log_div (by positivity) (by norm_num), log_pow]
    push_cast
    ring
  · have hp' : 2*p ≠ 0 := by positivity
    simp only [scale, offset, if_neg h.ne', if_neg hp']
    rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul, show -(2*p) = 2 * (-p) by ring, rpow_mul hd.le,
      rpow_two]
    ring

/-- Energy conversion to the unscaled external energy, copied from `Bridges.lean`. -/
theorem external_eq {p : ℝ} (hp : 0 ≤ p) (Y : Points 8) (hy : Configuration Y) :
    Energy (dot (rieszNormal p)) Y =
      scale p * externalE (2*p) Y + (∑ i : Fin 8, ∑ j : Fin 8 with i < j, offset p) := by
  rw [← chord_energy_eq Y hy]
  unfold Energy externalE
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact per_edge hp (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne (Finset.mem_filter.mp hj).2.ne)))

/-- Positive-exponent scale coefficient is strictly positive. -/
theorem scale_pos {p : ℝ} (hp : 0 < p) : 0 < scale p := by
  rw [scale, if_neg hp.ne']
  exact div_pos (rpow_pos_of_pos (by norm_num) _) hp

/-- The M594-only reduced input implies the task-local EightInput-shaped input. -/
theorem eightInputM594_of_reducedM594Input (h : ReducedM594Input) : EightInputM594 := by
  intro s hs
  obtain ⟨a, ha, hconf, hm⟩ := h s hs
  refine ⟨a, ha, ?_, fun Y hY => ?_⟩
  · rw [← X_eq_square a]
    exact ⟨hconf.1, hconf.2⟩
  · have hY' : M594Upstream.IsConfiguration Y := ⟨hY.1, hY.2⟩
    have hle : M594Upstream.E s (M594Upstream.X a) ≤ M594Upstream.E s Y := hm Y hY'
    rwa [E_eq_externalE, E_eq_externalE, X_eq_square] at hle

/-- The task-local EightInput-shaped input implies M594. -/
theorem m594_of_eightInputM594 (inp : EightInputM594) : M594 := by
  intro p h hp hh X hx
  obtain ⟨a, ha, hconf, hm⟩ := inp (2*p) (by positivity)
  have ha' : 0 ≤ a := ha.1.le
  have hx' : Configuration (antiprism a) := by
    rw [← square_eq ha']
    exact ⟨hconf.2, hconf.1⟩
  have hle_ext : externalE (2*p) (antiprism a) ≤ externalE (2*p) X := by
    have h := hm X ⟨hx.2, hx.1⟩
    rw [square_eq ha'] at h
    exact h
  have hle : Energy (dot (rieszNormal p)) (antiprism a) ≤
      Energy (dot (rieszNormal p)) X := by
    rw [external_eq hp.le (antiprism a) hx', external_eq hp.le X hx]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hle_ext (scale_pos hp).le) _
  exact (hh.2.2 a ha).trans hle

/-- The exact upstream signature gives the reduced order-only input. -/
theorem reducedM594Input_of_exactUpstream (h : M594Upstream.AllSStatement) : ReducedM594Input := by
  obtain ⟨a, ha, _, hm⟩ := h
  intro s hs
  have hs0 : (0 : ℝ) ≤ s := hs.le
  refine ⟨a s, (ha s hs0).1, (hm s hs0).1, fun Y hY => ?_⟩
  exact ((hm s hs0).2 Y hY).1

/-- The exact upstream signature gives the task-local EightInput-shaped input. -/
theorem eightInputM594_of_exactUpstream (h : M594Upstream.AllSStatement) : EightInputM594 :=
  eightInputM594_of_reducedM594Input (reducedM594Input_of_exactUpstream h)

/-- M594 follows from the exact statement type of
`ThomsonCompact.Statement.all_s_global_optimality`. -/
theorem m594_of_exactUpstream (h : M594Upstream.AllSStatement) : M594 :=
  m594_of_eightInputM594 (eightInputM594_of_exactUpstream h)

/-- The order-only input directly gives M594. -/
theorem m594_of_reducedM594Input (h : ReducedM594Input) : M594 :=
  m594_of_eightInputM594 (eightInputM594_of_reducedM594Input h)

end Sphere.External.M594
