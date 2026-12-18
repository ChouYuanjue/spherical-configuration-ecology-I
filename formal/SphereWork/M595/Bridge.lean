import SphereTasks.Part1A
import SphereTasks.Part5C

/-!
# M595: exact upstream interface and conditional rigidity bridge

This file isolates the M595-specific reduction from the published eight-point
all-exponent theorem (Kryvonos--Liehr--Taylor, pinned source declaration
`ThomsonCompact.Statement.all_s_global_optimality`) to the required task
signature `M594 → M101 → M595`.

No upstream theorem is asserted here.  `UpstreamAllS` is a `Prop` definition
whose body is the verbatim type of the pinned upstream declaration, using local
synonyms.  `m595_of_upstream` takes an explicit `hUp : UpstreamAllS` argument.
-/

noncomputable section
open Real
open scoped BigOperators RealInnerProductSpace

namespace Sphere.Work.M595.Bridge
open Sphere Sphere.Tasks

/-! ## Exact upstream vocabulary and declaration type -/

/-- Upstream `ThomsonCompact.Statement.Point`, definitionally `Sphere.E`. -/
abbrev UPoint := EuclideanSpace ℝ (Fin 3)

/-- Upstream `IsConfiguration` (unit sphere first, then injectivity). -/
def upConfig (Y : Fin 8 → UPoint) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- Upstream `E`: unnormalised chord-length energy summed over `i < j`. -/
def externalE (s : ℝ) (Y : Fin 8 → UPoint) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -Real.log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

/-- Upstream `Congruent`, with one common orthogonal map and one permutation. -/
def upCongruent (Y Z : Fin 8 → UPoint) : Prop :=
  ∃ (U : UPoint ≃ₗᵢ[ℝ] UPoint) (σ : Equiv.Perm (Fin 8)),
    ∀ i, Y i = U (Z (σ i))

/-- Upstream `X(a)`: square antiprism of squared height `a`. -/
def upX (a : ℝ) : Fin 8 → UPoint :=
  let r := √(1 - a)
  let h := √a
  let d := r / √2
  ![!₂[r, 0, h], !₂[0, r, h], !₂[-r, 0, h], !₂[0, -r, h],
    !₂[d, d, -h], !₂[-d, d, -h], !₂[-d, -d, -h], !₂[d, -d, -h]]

/-- Upstream squared-distance helpers and stationarity function `F`. -/
def updA (a : ℝ) : ℝ := 2 * (1 - a)
def updB (a : ℝ) : ℝ := 4 * (1 - a)
def updC (a : ℝ) : ℝ := 2 - √2 + (2 + √2) * a
def updD (a : ℝ) : ℝ := 2 + √2 + (2 - √2) * a

def upF (s a : ℝ) : ℝ :=
  let q := 1 + s / 2
  16 * updA a ^ (-q) + 16 * updB a ^ (-q)
    - 8 * (2 + √2) * updC a ^ (-q) - 8 * (2 - √2) * updD a ^ (-q)

/-- Upstream `IsUniqueMinimizer`: global minimum plus equality case. -/
def upUniqueMin (s : ℝ) (Z : Fin 8 → UPoint) : Prop :=
  upConfig Z ∧ ∀ Y, upConfig Y →
    externalE s Z ≤ externalE s Y ∧
      (externalE s Y = externalE s Z ↔ upCongruent Y Z)

/-- The verbatim type of the pinned upstream theorem
`ThomsonCompact.Statement.all_s_global_optimality` (commit
`51c415bc78d4c3b164e4296d458a9d0e98c3f74d`, `Main/Final.lean:46-51`).
Only the function `a` and its global-minimality/uniqueness conjunct are
consumed below; the stationary-root and zero-height fields are retained so
that this `Prop` is definitionally the complete upstream declaration type. -/
def UpstreamAllS : Prop :=
  ∃ a : ℝ → ℝ,
    (∀ s ≥ (0 : ℝ), a s ∈ Set.Ioo 0 1 ∧
      ∀ b ∈ Set.Ioo (0 : ℝ) 1, upF s b = 0 ↔ b = a s) ∧
    a 0 = (2 * √58 - 13) / 7 ∧
    ∀ s ≥ (0 : ℝ), upUniqueMin s (upX (a s))

/-! ## Local eight-point energy conversion (reused from `external/Bridges.lean`) -/

/-- The six-line chord argument, local to this module so unrelated
finite-mixture machinery is not needed. -/
theorem chord_energy_eq_local {n : ℕ} (X : Points n) (hx : Configuration X) (f : ℝ → ℝ) :
    Energy (chord (fun d => f (1 - d / 2))) X = Energy (dot f) X := by
  unfold Energy chord dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq_real, hx.2 i, hx.2 j]
  ring

def scale (p : ℝ) := if p = 0 then 2 else 2 ^ p / p
def offset (p : ℝ) := if p = 0 then log 2 else -(1 / p)

theorem per_edge {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < d) :
    rieszNormal p (1 - d ^ 2 / 2) =
    scale p * (if 2 * p = 0 then -log d else d ^ (-(2 * p))) + offset p := by
  unfold rieszNormal
  rw [show 1 - (1 - d ^ 2 / 2) = d ^ 2 / 2 by ring]
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [scale, offset, mul_zero, ite_true]
    rw [log_div (by positivity) (by norm_num), log_pow]
    push_cast
    ring
  · have hp' : 2 * p ≠ 0 := by positivity
    simp only [scale, offset, if_neg h.ne', if_neg hp']
    rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, show -(2 * p) = 2 * (-p) by ring, rpow_mul hd.le,
      rpow_two]
    ring

theorem external_eq {p : ℝ} (hp : 0 ≤ p) (Y : Points 8) (hy : Configuration Y) :
    Energy (dot (rieszNormal p)) Y =
      scale p * externalE (2 * p) Y +
        (∑ i : Fin 8, ∑ j : Fin 8 with i < j, offset p) := by
  rw [← chord_energy_eq_local Y hy]
  unfold Energy externalE
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact per_edge hp (norm_pos_iff.mpr
    (sub_ne_zero.mpr (hy.1.ne (Finset.mem_filter.mp hj).2.ne)))

theorem scale_pos {p : ℝ} (hp : 0 < p) : 0 < scale p := by
  rw [scale, if_neg hp.ne']
  exact div_pos (rpow_pos_of_pos (by norm_num) _) hp

/-! ## The rigidity-only external premise and its sufficiency -/

/-- Equality rigidity for global minimizers of the eight-point Riesz energy.
This does not mention `bestRieszHeight`, `antiprism h`, or a family optimum:
it only says that any two global minimizers have matching Gram matrices under
one common permutation.  It is the equality-classification input needed after
`M594` supplies global minimality. -/
def GlobalMinRigidity : Prop :=
  ∀ p : ℝ, 0 < p → ∀ X Y : Points 8, Configuration X → Configuration Y →
    (∀ Z : Points 8, Configuration Z →
      Energy (dot (rieszNormal p)) X ≤ Energy (dot (rieszNormal p)) Z) →
    (∀ Z : Points 8, Configuration Z →
      Energy (dot (rieszNormal p)) Y ≤ Energy (dot (rieszNormal p)) Z) →
    ∃ σ : Equiv.Perm (Fin 8),
      ∀ i j, ⟪X i, X j⟫ = ⟪Y (σ i), Y (σ j)⟫

/-- The pinned upstream theorem implies the rigidity-only premise.  The proof
uses the affine energy conversion `external_eq` and positivity of `scale p`. -/
theorem globalMinRigidity_of_upstream (hUp : UpstreamAllS) : GlobalMinRigidity := by
  intro p hp X Y hx hy hXmin hYmin
  obtain ⟨a, -, -, hmin⟩ := hUp
  have hs : (0 : ℝ) ≤ 2 * p := by positivity
  have hm := hmin (2 * p) hs
  obtain ⟨hAconf, hAuniq⟩ := hm
  let A : Points 8 := upX (a (2 * p))
  have hA : Configuration A := ⟨hAconf.2, hAconf.1⟩
  have hXup : upConfig X := ⟨hx.2, hx.1⟩
  have hYup : upConfig Y := ⟨hy.2, hy.1⟩
  have hsc := scale_pos hp
  have hXeq := external_eq hp.le X hx
  have hYeq := external_eq hp.le Y hy
  have hAeq := external_eq hp.le A hA
  have hXle_ext : externalE (2 * p) X ≤ externalE (2 * p) A := by
    have hle := hXmin A hA
    rw [hXeq, hAeq] at hle
    exact (mul_le_mul_iff_right₀ hsc).mp (add_le_add_iff_right _ |>.mp hle)
  have hYle_ext : externalE (2 * p) Y ≤ externalE (2 * p) A := by
    have hle := hYmin A hA
    rw [hYeq, hAeq] at hle
    exact (mul_le_mul_iff_right₀ hsc).mp (add_le_add_iff_right _ |>.mp hle)
  have hAX_ext : externalE (2 * p) A ≤ externalE (2 * p) X :=
    (hAuniq X hXup).1
  have hAY_ext : externalE (2 * p) A ≤ externalE (2 * p) Y :=
    (hAuniq Y hYup).1
  have hXcong : upCongruent X A :=
    (hAuniq X hXup).2.mp (le_antisymm hXle_ext hAX_ext)
  have hYcong : upCongruent Y A :=
    (hAuniq Y hYup).2.mp (le_antisymm hYle_ext hAY_ext)
  obtain ⟨Ux, σx, hXrep⟩ := hXcong
  obtain ⟨Uy, σy, hYrep⟩ := hYcong
  refine ⟨σx.trans σy.symm, fun i j => ?_⟩
  calc
    ⟪X i, X j⟫ = ⟪A (σx i), A (σx j)⟫ := by
      rw [hXrep i, hXrep j]
      simp only [Ux.inner_map_map]
    _ = ⟪Y (σx.trans σy.symm i), Y (σx.trans σy.symm j)⟫ := by
      rw [hYrep, hYrep]
      simp only [Uy.inner_map_map, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- M595 follows from the rigidity-only premise, `M594` and `M101`.
`M594` identifies the family optimum `antiprism h` as a global minimizer and
hence the equal-energy `X` as a global minimizer; `GlobalMinRigidity` supplies
the common permutation matching all inner products; `M101` converts that Gram
match into equality of shapes. -/
theorem m595_of_globalMinRigidity (hRig : GlobalMinRigidity)
    (hM594 : M594) (hM101 : M101) : M595 := by
  intro p h hp hbest X hx hEq
  have hHmin : ∀ Z : Points 8, Configuration Z →
      Energy (dot (rieszNormal p)) (antiprism h) ≤ Energy (dot (rieszNormal p)) Z :=
    fun Z hZ => hM594 p h hp hbest Z hZ
  have hXmin : ∀ Z : Points 8, Configuration Z →
      Energy (dot (rieszNormal p)) X ≤ Energy (dot (rieszNormal p)) Z := by
    intro Z hZ
    exact hEq.symm.le.trans (hHmin Z hZ)
  obtain ⟨σ, hσ⟩ := hRig p hp (antiprism h) X hbest.2.1 hx hHmin hXmin
  refine (hM101 8 X (antiprism h)).1.mpr ⟨σ.symm, fun i j => ?_⟩
  have h := hσ (σ.symm i) (σ.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.symm

/-- Conversely, `M595` together with the family-existence input `M592` and the
global comparison `M594` recovers the rigidity-only premise.  Thus
`GlobalMinRigidity` is exactly the equality-classification part of the problem,
not a disguised restatement of `M595`. -/
theorem globalMinRigidity_of_M595 (hM592 : M592) (hM594 : M594)
    (hM101 : M101) (hM595 : M595) : GlobalMinRigidity := by
  intro p hp X Y hx hy hXmin hYmin
  obtain ⟨h, hh, _⟩ := hM592 p hp.le
  have hHcfg : Configuration (antiprism h) := hh.2.1
  have hXH : Energy (dot (rieszNormal p)) X =
      Energy (dot (rieszNormal p)) (antiprism h) :=
    le_antisymm (hXmin (antiprism h) hHcfg) (hM594 p h hp hh X hx)
  have hYH : Energy (dot (rieszNormal p)) Y =
      Energy (dot (rieszNormal p)) (antiprism h) :=
    le_antisymm (hYmin (antiprism h) hHcfg) (hM594 p h hp hh Y hy)
  have hshapeX : shape X = shape (antiprism h) :=
    hM595 p h hp hh X hx hXH.symm
  have hshapeY : shape Y = shape (antiprism h) :=
    hM595 p h hp hh Y hy hYH.symm
  exact (hM101 8 X Y).1.mp (hshapeX.trans hshapeY.symm)

/-- Under `M592`, `M594` and `M101`, the rigidity-only premise is equivalent
to `M595`. -/
theorem globalMinRigidity_iff_M595 (hM592 : M592) (hM594 : M594) (hM101 : M101) :
    GlobalMinRigidity ↔ M595 :=
  ⟨fun hRig => m595_of_globalMinRigidity hRig hM594 hM101,
    fun hM595 => globalMinRigidity_of_M595 hM592 hM594 hM101 hM595⟩

/-- Main conditional export with the exact upstream declaration as its last
explicit parameter; `hM594` and `hM101` remain the first two explicit
parameters in the required order. -/
theorem m595_of_upstream (hM594 : M594) (hM101 : M101) (hUp : UpstreamAllS) : M595 :=
  m595_of_globalMinRigidity (globalMinRigidity_of_upstream hUp) hM594 hM101

end Sphere.Work.M595.Bridge
