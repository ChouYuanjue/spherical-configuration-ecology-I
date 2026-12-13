import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M562Aux

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  fin_cases i <;> simp

private lemma fin12_cases (i : Fin 12) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
  fin_cases i <;> simp

private noncomputable def X0 : Points 8 := antiprism (1 / 3)
private noncomputable def s0 : ℝ := Real.sqrt (1 / 3)
private noncomputable def r0 : ℝ := Real.sqrt (2 / 3)

private lemma s0_sq : s0 ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
private lemma r0_sq : r0 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
private lemma s0_pos : 0 < s0 := Real.sqrt_pos.mpr (by norm_num)
private lemma r0_pos : 0 < r0 := Real.sqrt_pos.mpr (by norm_num)
private lemma s0_cube : s0 ^ 3 = s0 / 3 := by linear_combination s0 * s0_sq
private lemma s0_pow4 : s0 ^ 4 = 1 / 9 := by linear_combination (s0 ^ 2 + 1 / 3) * s0_sq

private lemma r0_mul_cos_pi_div_4 : r0 * (Real.sqrt 2 / 2) = s0 := by
  apply (sq_eq_sq₀ (mul_nonneg r0_pos.le (by positivity)) s0_pos.le).mp
  rw [mul_pow, div_pow, r0_sq, Real.sq_sqrt (by norm_num), s0_sq]
  norm_num

private lemma sqrt_one_sub_s0_sq : Real.sqrt (1 - s0 ^ 2) = r0 := by
  rw [s0_sq]
  norm_num [r0]

private lemma X0_0 : X0 0 = xyz r0 0 s0 := by
  dsimp [X0, antiprism, polar]
  rw [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero,
    ← show s0 = Real.sqrt (1 / 3) from rfl, sqrt_one_sub_s0_sq, mul_one, mul_zero]

private lemma X0_1 : X0 1 = xyz 0 r0 s0 := by
  dsimp [X0, antiprism, polar]
  rw [Nat.cast_one, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two,
    ← show s0 = Real.sqrt (1 / 3) from rfl, sqrt_one_sub_s0_sq, mul_zero, mul_one]

private lemma X0_2 : X0 2 = xyz (-r0) 0 s0 := by
  dsimp [X0, antiprism, polar]
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
    Real.cos_pi, Real.sin_pi, ← show s0 = Real.sqrt (1 / 3) from rfl,
    sqrt_one_sub_s0_sq, mul_neg_one, mul_zero]

private lemma X0_3 : X0 3 = xyz 0 (-r0) s0 := by
  dsimp [X0, antiprism, polar]
  rw [show (3 : ℝ) * (Real.pi / 2) = 2 * Real.pi - Real.pi / 2 by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    ← show s0 = Real.sqrt (1 / 3) from rfl, sqrt_one_sub_s0_sq, mul_zero, mul_neg_one]

private lemma X0_4 : X0 4 = xyz s0 s0 (-s0) := by
  dsimp [X0, antiprism, polar]
  rw [Nat.cast_zero, zero_mul, zero_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, ← show s0 = Real.sqrt (1 / 3) from rfl,
    neg_sq, sqrt_one_sub_s0_sq, r0_mul_cos_pi_div_4]

private lemma X0_5 : X0 5 = xyz (-s0) s0 (-s0) := by
  dsimp [X0, antiprism, polar]
  rw [Nat.cast_one, one_mul,
    show Real.pi / 2 + Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
    ← show s0 = Real.sqrt (1 / 3) from rfl, neg_sq, sqrt_one_sub_s0_sq,
    mul_neg, r0_mul_cos_pi_div_4]

private lemma X0_6 : X0 6 = xyz (-s0) (-s0) (-s0) := by
  dsimp [X0, antiprism, polar]
  rw [show (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi + Real.pi / 4 by ring,
    Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_four, Real.sin_pi_div_four, ← show s0 = Real.sqrt (1 / 3) from rfl,
    neg_sq, sqrt_one_sub_s0_sq]
  ext k
  rcases fin3_cases k with rfl | rfl | rfl
  · simp [xyz]; linarith [r0_mul_cos_pi_div_4]
  · simp [xyz]; linarith [r0_mul_cos_pi_div_4]
  · simp [xyz]

private lemma X0_7 : X0 7 = xyz s0 (-s0) (-s0) := by
  dsimp [X0, antiprism, polar]
  rw [show (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
    ← show s0 = Real.sqrt (1 / 3) from rfl, neg_sq, sqrt_one_sub_s0_sq,
    mul_neg, r0_mul_cos_pi_div_4]

private lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

private lemma X0_xy_sq (i : Fin 8) : X0 i 0 ^ 2 + X0 i 1 ^ 2 = 2 / 3 := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [X0_0]; simp [xyz]; linarith [r0_sq]
  · rw [X0_1]; simp [xyz]; linarith [r0_sq]
  · rw [X0_2]; simp [xyz]; linarith [r0_sq]
  · rw [X0_3]; simp [xyz]; linarith [r0_sq]
  · rw [X0_4]; simp [xyz]; linarith [s0_sq]
  · rw [X0_5]; simp [xyz]; linarith [s0_sq]
  · rw [X0_6]; simp [xyz]; linarith [s0_sq]
  · rw [X0_7]; simp [xyz]; linarith [s0_sq]

private lemma X0_z_sq (i : Fin 8) : X0 i 2 ^ 2 = 1 / 3 := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [X0_0]; simp [xyz]; linarith [s0_sq]
  · rw [X0_1]; simp [xyz]; linarith [s0_sq]
  · rw [X0_2]; simp [xyz]; linarith [s0_sq]
  · rw [X0_3]; simp [xyz]; linarith [s0_sq]
  · rw [X0_4]; simp [xyz]; linarith [s0_sq]
  · rw [X0_5]; simp [xyz]; linarith [s0_sq]
  · rw [X0_6]; simp [xyz]; linarith [s0_sq]
  · rw [X0_7]; simp [xyz]; linarith [s0_sq]

private noncomputable def vHt (i : Fin 8) : E :=
  xyz (-3 / 2 * X0 i 2 * X0 i 0) (-3 / 2 * X0 i 2 * X0 i 1) 1

private noncomputable def vAz (i : Fin 8) : E :=
  xyz (-(X0 i 1)) (X0 i 0) 0

private lemma vHt_tan (i : Fin 8) : ⟪X0 i, vHt i⟫ = 0 := by
  have hx : X0 i = xyz (X0 i 0) (X0 i 1) (X0 i 2) := by
    ext k; fin_cases k <;> rfl
  conv_lhs => rw [hx]
  rw [vHt, inner_xyz]
  have hxy := X0_xy_sq i
  calc
    X0 i 0 * (-3 / 2 * X0 i 2 * X0 i 0) + X0 i 1 * (-3 / 2 * X0 i 2 * X0 i 1) + X0 i 2 * 1 =
      X0 i 2 * (1 - 3 / 2 * (X0 i 0 ^ 2 + X0 i 1 ^ 2)) := by ring
    _ = 0 := by rw [hxy]; ring

private lemma vAz_tan (i : Fin 8) : ⟪X0 i, vAz i⟫ = 0 := by
  have hx : X0 i = xyz (X0 i 0) (X0 i 1) (X0 i 2) := by
    ext k; fin_cases k <;> rfl
  conv_lhs => rw [hx]
  rw [vAz, inner_xyz]
  ring

private lemma tan_decomp (i : Fin 8) (w : E) (hw : ⟪X0 i, w⟫ = 0) :
    w = (w 2) • vHt i + (3 / 2 * ⟪w, vAz i⟫) • vAz i := by
  have hx : X0 i = xyz (X0 i 0) (X0 i 1) (X0 i 2) := by
    ext k; fin_cases k <;> rfl
  have hw' : w = xyz (w 0) (w 1) (w 2) := by
    ext k; fin_cases k <;> rfl
  rw [hx, hw', inner_xyz] at hw
  have hvaz : ⟪w, vAz i⟫ = -(X0 i 1) * w 0 + X0 i 0 * w 1 := by
    conv_lhs => rw [hw', vAz, inner_xyz]
    ring
  have hxy := X0_xy_sq i
  ext k
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [hvaz]; simp [vHt, vAz, xyz]
    linear_combination -(3 / 2 * w 0) * hxy + (3 / 2 * X0 i 0) * hw
  · rw [hvaz]; simp [vHt, vAz, xyz]
    linear_combination -(3 / 2 * w 1) * hxy + (3 / 2 * X0 i 1) * hw
  · simp [vHt, vAz, xyz]

private lemma dite_true' {c : Prop} [Decidable c] {α : Sort _} (hc : c)
    (t : c → α) (e : ¬c → α) : (if h : c then t h else e h) = t hc := by
  split_ifs; rfl

private lemma dite_false' {c : Prop} [Decidable c] {α : Sort _} (hnc : ¬c)
    (t : c → α) (e : ¬c → α) : (if h : c then t h else e h) = e hnc := by
  split_ifs; rfl

private abbrev T0 := {w : Points 8 // Tangent X0 w}
private abbrev E16 := EuclideanSpace ℝ (Fin 16)

private noncomputable def mkTan (u v : Fin 8 → ℝ) : T0 :=
  ⟨fun i => u i • vHt i + v i • vAz i, fun i => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      vHt_tan, vAz_tan, mul_zero, mul_zero, add_zero]⟩

private noncomputable def basisTan (m : Fin 16) : T0 :=
  if _hm : m.val < 8 then
    mkTan (fun i => if i.val = m.val then 1 else 0) 0
  else
    mkTan 0 (fun i => if i.val + 8 = m.val then 1 else 0)

private noncomputable def tanCoeff (w : T0) (m : Fin 16) : ℝ :=
  if hm : m.val < 8 then w.1 ⟨m.val, hm⟩ 2
  else 3 / 2 * ⟪w.1 ⟨m.val - 8, by omega⟩, vAz ⟨m.val - 8, by omega⟩⟫

private lemma tan_eq_sum_basisTan (w : T0) :
    w.1 = ∑ m : Fin 16, tanCoeff w m • (basisTan m).1 := by
  ext i c
  have hsum_eval : ∀ (f : Fin 16 → Points 8),
      (∑ m : Fin 16, f m) i c = ∑ m : Fin 16, f m i c := by
    intro f
    have : ∀ (s : Finset (Fin 16)), (∑ m ∈ s, f m) i c = ∑ m ∈ s, f m i c := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    exact this Finset.univ
  rw [hsum_eval]
  have hdec := tan_decomp i (w.1 i) (w.2 i)
  have hsplit : (Finset.univ : Finset (Fin 16)) =
      (Finset.univ.image (fun j : Fin 8 => (⟨j.val, by omega⟩ : Fin 16))) ∪
      (Finset.univ.image (fun j : Fin 8 => (⟨j.val + 8, by omega⟩ : Fin 16))) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases hm : m.val < 8
    · left; exact ⟨⟨m.val, hm⟩, Fin.ext rfl⟩
    · right; exact ⟨⟨m.val - 8, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hdisj : Disjoint
      (Finset.univ.image (fun j : Fin 8 => (⟨j.val, by omega⟩ : Fin 16)))
      (Finset.univ.image (fun j : Fin 8 => (⟨j.val + 8, by omega⟩ : Fin 16))) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, hb⟩
    have := congrArg Fin.val hb
    dsimp at this
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hinj1 : Function.Injective (fun j : Fin 8 => (⟨j.val, by omega⟩ : Fin 16)) := by
    intro a b h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
  have hinj2 : Function.Injective (fun j : Fin 8 => (⟨j.val + 8, by omega⟩ : Fin 16)) := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [Finset.sum_image (fun a _ b _ h => hinj1 h),
    Finset.sum_image (fun a _ b _ h => hinj2 h)]
  have hs1 :
      ∑ j : Fin 8, (tanCoeff w ⟨j.val, by omega⟩ • (basisTan ⟨j.val, by omega⟩).1) i c =
        w.1 i 2 * vHt i c := by
    have hterm (j : Fin 8) :
        (tanCoeff w ⟨j.val, by omega⟩ • (basisTan ⟨j.val, by omega⟩).1) i c =
          if j = i then w.1 i 2 * vHt i c else 0 := by
      have hj8 : (⟨j.val, by omega⟩ : Fin 16).val < 8 := j.isLt
      dsimp only [tanCoeff, basisTan]
      rw [dite_true' hj8, dite_true' hj8]
      by_cases hji : j = i
      · subst hji; simp [mkTan]
      · have hval : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [mkTan, hval, hji]
    simp_rw [hterm]
    simp
  have hs2 :
      ∑ j : Fin 8, (tanCoeff w ⟨j.val + 8, by omega⟩ • (basisTan ⟨j.val + 8, by omega⟩).1) i c =
        3 / 2 * ⟪w.1 i, vAz i⟫ * vAz i c := by
    have hterm (j : Fin 8) :
        (tanCoeff w ⟨j.val + 8, by omega⟩ • (basisTan ⟨j.val + 8, by omega⟩).1) i c =
          if j = i then 3 / 2 * ⟪w.1 i, vAz i⟫ * vAz i c else 0 := by
      have hj8 : ¬ (⟨j.val + 8, by omega⟩ : Fin 16).val < 8 := by dsimp; omega
      dsimp only [tanCoeff, basisTan]
      rw [dite_false' hj8, dite_false' hj8]
      have hjidx : (⟨(⟨j.val + 8, by omega⟩ : Fin 16).val - 8, by omega⟩ : Fin 8) = j :=
        Fin.ext (by dsimp; omega)
      rw [hjidx]
      by_cases hji : j = i
      · subst hji; simp [mkTan]
      · have hval : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [mkTan, hval, hji]
    simp_rw [hterm]
    simp
  rw [hs1, hs2]
  conv_lhs => rw [hdec]
  simp

private noncomputable def eval16 : (T0 → ℝ) →ₗ[ℝ] E16 where
  toFun f := WithLp.toLp 2 (fun m => f (basisTan m))
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl

private lemma eval16_apply (f : T0 → ℝ) (m : Fin 16) : eval16 f m = f (basisTan m) := rfl

private lemma cos_mul_deriv (a : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t * a)) 0 0 := by
  have hm : HasDerivAt (fun t : ℝ => t * a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have hc := (Real.hasDerivAt_cos (0 * a)).comp (0 : ℝ) hm
  simpa [Function.comp_def] using hc

private lemma sin_mul_div_deriv {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sin (t * a) / a) 1 0 := by
  have hm : HasDerivAt (fun t : ℝ => t * a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have hs := ((Real.hasDerivAt_sin (0 * a)).comp (0 : ℝ) hm).div_const a
  simpa [Function.comp_def, ha] using hs

private lemma sphericalPath_deriv (w : T0) (i : Fin 8) (c : Fin 3) :
    HasDerivAt (fun t => sphericalPath X0 w.1 t i c) (w.1 i c) 0 := by
  by_cases hw : w.1 i = 0
  · have hconst : (fun t => sphericalPath X0 w.1 t i c) = fun _ => X0 i c := by
      ext t
      simp [sphericalPath, hw]
    rw [hconst, hw, PiLp.zero_apply]
    exact hasDerivAt_const 0 (X0 i c)
  · have hnorm : ‖w.1 i‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hcos := cos_mul_deriv ‖w.1 i‖
    have hsin := sin_mul_div_deriv hnorm
    have hcomb := (hcos.mul_const (X0 i c)).add (hsin.mul_const (w.1 i c))
    have hfun : (fun t : ℝ => sphericalPath X0 w.1 t i c) =
        fun t : ℝ => Real.cos (t * ‖w.1 i‖) * X0 i c + Real.sin (t * ‖w.1 i‖) / ‖w.1 i‖ * w.1 i c := by
      ext t
      simp [sphericalPath, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hw0 : (0 : ℝ) * X0 i c + 1 * w.1 i c = w.1 i c := by ring
    rw [hw0] at hcomb
    rw [hfun]
    exact hcomb

private noncomputable def row1LM (a : Fin 3) : Points 8 →ₗ[ℝ] ℝ where
  toFun w := ∑ i : Fin 8, w i a
  map_add' w₁ w₂ := by simp [Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.mul_sum]

private noncomputable def row2LM (a b : Fin 3) : Points 8 →ₗ[ℝ] ℝ where
  toFun w := ∑ i : Fin 8, (w i a * X0 i b + X0 i a * w i b)
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  map_smul' c w := by
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def row3LM (a b c : Fin 3) : Points 8 →ₗ[ℝ] ℝ where
  toFun w := ∑ i : Fin 8, (w i a * X0 i b * X0 i c + X0 i a * w i b * X0 i c +
    X0 i a * X0 i b * w i c)
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  map_smul' r w := by
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def row1 (a : Fin 3) (w : T0) : ℝ := row1LM a w.1
private noncomputable def row2 (a b : Fin 3) (w : T0) : ℝ := row2LM a b w.1
private noncomputable def row3 (a b c : Fin 3) (w : T0) : ℝ := row3LM a b c w.1

private noncomputable def genRow {r : ℕ} (h : (j : Fin (r + 1)) × (Fin j.val → Fin 3))
    (w : T0) : ℝ :=
  deriv (fun t => ∑ i : Fin 8, ∏ j : Fin h.1.val, sphericalPath X0 w.1 t i (h.2 j)) 0

private lemma genRow_eq_zero {r : ℕ} (j : Fin (r + 1)) (hj : j.val = 0)
    (α : Fin j.val → Fin 3) :
    genRow (r := r) ⟨j, α⟩ = 0 := by
  ext w
  dsimp [genRow]
  have hconst : (fun t : ℝ => ∑ i : Fin 8, ∏ m : Fin j.val,
      sphericalPath X0 w.1 t i (α m)) = fun _ => (8 : ℝ) := by
    ext t
    have hprod : ∀ i : Fin 8,
        (∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m)) = 1 :=
      fun i => Finset.prod_eq_one fun m _ => absurd m.isLt (by omega)
    simp_rw [hprod]
    simp
  rw [hconst, deriv_const]

private lemma genRow_eq_row1 {r : ℕ} (j : Fin (r + 1)) (hj : j.val = 1)
    (α : Fin j.val → Fin 3) :
    genRow (r := r) ⟨j, α⟩ = row1 (α ⟨0, by omega⟩) := by
  ext w
  dsimp [genRow, row1, row1LM]
  let m0 : Fin j.val := ⟨0, by omega⟩
  have hd : HasDerivAt (fun t : ℝ => ∑ i : Fin 8,
      ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m)) (∑ i : Fin 8, w.1 i (α m0)) 0 := by
    have hpt (i : Fin 8) : HasDerivAt
        (fun t : ℝ => ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m)) (w.1 i (α m0)) 0 := by
      have hfun : (fun t : ℝ => ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m)) =
          fun t => sphericalPath X0 w.1 t i (α m0) := by
        ext t
        have huniv : (Finset.univ : Finset (Fin j.val)) = {m0} := by
          ext m
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
          have := m.isLt
          change m.val = 0
          omega
        rw [huniv, Finset.prod_singleton]
      rw [hfun]
      exact sphericalPath_deriv w i (α m0)
    exact HasDerivAt.fun_sum fun i _ => hpt i
  exact hd.deriv

private lemma genRow_eq_row2 {r : ℕ} (j : Fin (r + 1)) (hj : j.val = 2)
    (α : Fin j.val → Fin 3) :
    genRow (r := r) ⟨j, α⟩ = row2 (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) := by
  ext w
  dsimp [genRow, row2, row2LM]
  let m0 : Fin j.val := ⟨0, by omega⟩
  let m1 : Fin j.val := ⟨1, by omega⟩
  have hd : HasDerivAt (fun t : ℝ => ∑ i : Fin 8,
      ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m))
      (∑ i : Fin 8, (w.1 i (α m0) * X0 i (α m1) + X0 i (α m0) * w.1 i (α m1))) 0 := by
    have hpt (i : Fin 8) : HasDerivAt
        (fun t : ℝ => ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m))
        (w.1 i (α m0) * X0 i (α m1) + X0 i (α m0) * w.1 i (α m1)) 0 := by
      have h0 := sphericalPath_deriv w i (α m0)
      have h1 := sphericalPath_deriv w i (α m1)
      have hm := h0.mul h1
      have hval (c : Fin 3) : sphericalPath X0 w.1 0 i c = X0 i c := by
        simp [sphericalPath]
      have hfun : (fun t : ℝ => ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m)) =
          (fun t => sphericalPath X0 w.1 t i (α m0)) * (fun t => sphericalPath X0 w.1 t i (α m1)) := by
        ext t
        have huniv : (Finset.univ : Finset (Fin j.val)) = {m0, m1} := by
          ext m
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
          have := m.isLt
          change m.val = 0 ∨ m.val = 1
          omega
        have hne : m0 ≠ m1 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [m0, m1] at hv
          omega
        rw [huniv, Finset.prod_pair hne]
        rfl
      rw [hfun]
      simpa [hval] using hm
    exact HasDerivAt.fun_sum fun i _ => hpt i
  exact hd.deriv

private lemma genRow_eq_row3 {r : ℕ} (j : Fin (r + 1)) (hj : j.val = 3)
    (α : Fin j.val → Fin 3) :
    genRow (r := r) ⟨j, α⟩ = row3 (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) (α ⟨2, by omega⟩) := by
  ext w
  dsimp [genRow, row3, row3LM]
  let m0 : Fin j.val := ⟨0, by omega⟩
  let m1 : Fin j.val := ⟨1, by omega⟩
  let m2 : Fin j.val := ⟨2, by omega⟩
  have hd : HasDerivAt (fun t : ℝ => ∑ i : Fin 8,
      ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m))
      (∑ i : Fin 8, (w.1 i (α m0) * X0 i (α m1) * X0 i (α m2) +
        X0 i (α m0) * w.1 i (α m1) * X0 i (α m2) +
        X0 i (α m0) * X0 i (α m1) * w.1 i (α m2))) 0 := by
    have hpt (i : Fin 8) : HasDerivAt
        (fun t : ℝ => ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m))
        (w.1 i (α m0) * X0 i (α m1) * X0 i (α m2) +
          X0 i (α m0) * w.1 i (α m1) * X0 i (α m2) +
          X0 i (α m0) * X0 i (α m1) * w.1 i (α m2)) 0 := by
      have h0 := sphericalPath_deriv w i (α m0)
      have h1 := sphericalPath_deriv w i (α m1)
      have h2 := sphericalPath_deriv w i (α m2)
      have hm12 := h1.mul h2
      have hm := h0.mul hm12
      have hval (c : Fin 3) : sphericalPath X0 w.1 0 i c = X0 i c := by
        simp [sphericalPath]
      have hfun : (fun t : ℝ => ∏ m : Fin j.val, sphericalPath X0 w.1 t i (α m)) =
          (fun t => sphericalPath X0 w.1 t i (α m0)) *
          ((fun t => sphericalPath X0 w.1 t i (α m1)) * (fun t => sphericalPath X0 w.1 t i (α m2))) := by
        ext t
        have huniv : (Finset.univ : Finset (Fin j.val)) = {m0, m1, m2} := by
          ext m
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
          have := m.isLt
          change m.val = 0 ∨ m.val = 1 ∨ m.val = 2
          omega
        have h012 : m0 ∉ ({m1, m2} : Finset (Fin j.val)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp [m0, m1, m2]
          omega
        have h12 : m1 ≠ m2 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [m1, m2] at hv
          omega
        rw [huniv, Finset.prod_insert h012, Finset.prod_pair h12]
        rfl
      rw [hfun]
      have hder : w.1 i (α m0) * (X0 i (α m1) * X0 i (α m2)) +
            X0 i (α m0) * (w.1 i (α m1) * X0 i (α m2) + X0 i (α m1) * w.1 i (α m2)) =
          w.1 i (α m0) * X0 i (α m1) * X0 i (α m2) +
            X0 i (α m0) * w.1 i (α m1) * X0 i (α m2) +
            X0 i (α m0) * X0 i (α m1) * w.1 i (α m2) := by ring
      rw [← hder]
      simpa [hval] using hm
    exact HasDerivAt.fun_sum fun i _ => hpt i
  exact hd.deriv

private noncomputable def genRowLM {r : ℕ} (_hr : r ≤ 3)
    (h : (j : Fin (r + 1)) × (Fin j.val → Fin 3)) : Points 8 →ₗ[ℝ] ℝ :=
  if h0 : h.1.val = 0 then 0
  else if h1 : h.1.val = 1 then row1LM (h.2 ⟨0, by omega⟩)
  else if h2 : h.1.val = 2 then row2LM (h.2 ⟨0, by omega⟩) (h.2 ⟨1, by omega⟩)
  else row3LM (h.2 ⟨0, by omega⟩) (h.2 ⟨1, by omega⟩) (h.2 ⟨2, by have := h.1.isLt; omega⟩)

private lemma genRow_eq_genRowLM {r : ℕ} (hr : r ≤ 3)
    (h : (j : Fin (r + 1)) × (Fin j.val → Fin 3)) (w : T0) :
    genRow (r := r) h w = genRowLM hr h w.1 := by
  rcases h with ⟨⟨j, hj⟩, α⟩
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj3 with rfl | rfl | rfl | rfl
  · dsimp only [genRowLM]
    rw [dite_true' rfl, genRow_eq_zero ⟨0, hj⟩ rfl α]
    rfl
  · dsimp only [genRowLM]
    rw [dite_false' (by decide), dite_true' rfl, genRow_eq_row1 ⟨1, hj⟩ rfl α]
    rfl
  · dsimp only [genRowLM]
    rw [dite_false' (by decide), dite_false' (by decide),
      dite_true' rfl, genRow_eq_row2 ⟨2, hj⟩ rfl α]
    rfl
  · dsimp only [genRowLM]
    rw [dite_false' (by decide), dite_false' (by decide),
      dite_false' (by decide), genRow_eq_row3 ⟨3, hj⟩ rfl α]
    rfl

private lemma span_finrank_eq_eval16 {r : ℕ} (hr : r ≤ 3) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (genRow (r := r)))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := r) h))) := by
  let S := Submodule.span ℝ (Set.range (genRow (r := r)))
  have hrep : ∀ f ∈ S, ∃ L : Points 8 →ₗ[ℝ] ℝ, ∀ w : T0, f w = L w.1 := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨h, rfl⟩
      exact ⟨genRowLM hr h, fun w => genRow_eq_genRowLM hr h w⟩
    · exact ⟨0, fun _ => rfl⟩
    · rintro f₁ f₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
      exact ⟨L₁ + L₂, fun w => by simp [hL₁ w, hL₂ w]⟩
    · rintro a f _ ⟨L, hL⟩
      exact ⟨a • L, fun w => by simp [hL w]⟩
  have hinj : ∀ f ∈ S, eval16 f = 0 → f = 0 := by
    intro f hf hev
    obtain ⟨L, hL⟩ := hrep f hf
    ext w
    rw [hL w, tan_eq_sum_basisTan w, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, smul_eq_mul]
    have hm : eval16 f m = 0 := by rw [hev]; rfl
    rw [eval16_apply, hL (basisTan m)] at hm
    rw [hm, mul_zero]
  have hmap : S.map eval16 = Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := r) h)) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp [Set.mem_image, Set.mem_range]
  rw [← hmap]
  let e : S ≃ₗ[ℝ] S.map eval16 :=
    LinearEquiv.ofBijective (eval16.restrict fun _ hx => Submodule.mem_map_of_mem hx)
      ⟨fun x y hxy => Subtype.ext (sub_eq_zero.mp (hinj (x.1 - y.1) (S.sub_mem x.2 y.2)
          (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy))),
       fun ⟨y, hy⟩ => by
         rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact e.finrank_eq

private lemma row2_trace (w : T0) : row2 0 0 w + row2 1 1 w + row2 2 2 w = 0 := by
  dsimp [row2, row2LM]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hw := w.2 i
  have hx : X0 i = xyz (X0 i 0) (X0 i 1) (X0 i 2) := by ext k; fin_cases k <;> rfl
  have hw' : w.1 i = xyz (w.1 i 0) (w.1 i 1) (w.1 i 2) := by ext k; fin_cases k <;> rfl
  rw [hx, hw', inner_xyz] at hw
  linarith

private lemma row2_symm (a b : Fin 3) : row2 a b = row2 b a := by
  ext w
  dsimp [row2, row2LM]
  refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def gVecLM : Fin 12 → (Points 8 →ₗ[ℝ] ℝ)
  | 0 => row1LM 2
  | 1 => row2LM 2 2
  | 2 => row1LM 0
  | 3 => row1LM 1
  | 4 => row2LM 2 0
  | 5 => row2LM 2 1
  | 6 => row2LM 0 0 - row2LM 1 1
  | 7 => row2LM 0 1
  | 8 => row3LM 2 2 0 - (1 / 3 : ℝ) • row1LM 0
  | 9 => row3LM 2 2 1 - (1 / 3 : ℝ) • row1LM 1
  | 10 => row3LM 2 0 0 - row3LM 2 1 1
  | 11 => row3LM 2 0 1

private noncomputable def gVec (a : Fin 12) (w : T0) : ℝ := gVecLM a w.1

private lemma gVec_eq (a : Fin 12) (w : T0) :
    (a = 0 → gVec a w = ∑ i : Fin 8, w.1 i 2) ∧
    (a = 1 → gVec a w = 2 * ∑ i : Fin 8, X0 i 2 * w.1 i 2) ∧
    (a = 2 → gVec a w = ∑ i : Fin 8, w.1 i 0) ∧
    (a = 3 → gVec a w = ∑ i : Fin 8, w.1 i 1) ∧
    (a = 4 → gVec a w = ∑ i : Fin 8, (w.1 i 2 * X0 i 0 + X0 i 2 * w.1 i 0)) ∧
    (a = 5 → gVec a w = ∑ i : Fin 8, (w.1 i 2 * X0 i 1 + X0 i 2 * w.1 i 1)) ∧
    (a = 6 → gVec a w = 2 * ∑ i : Fin 8, (X0 i 0 * w.1 i 0 - X0 i 1 * w.1 i 1)) ∧
    (a = 7 → gVec a w = ∑ i : Fin 8, (w.1 i 0 * X0 i 1 + X0 i 0 * w.1 i 1)) ∧
    (a = 8 → gVec a w = 2 * ∑ i : Fin 8, X0 i 2 * X0 i 0 * w.1 i 2) ∧
    (a = 9 → gVec a w = 2 * ∑ i : Fin 8, X0 i 2 * X0 i 1 * w.1 i 2) ∧
    (a = 10 → gVec a w = ∑ i : Fin 8,
      (w.1 i 2 * (X0 i 0 ^ 2 - X0 i 1 ^ 2) + 2 * X0 i 2 * (X0 i 0 * w.1 i 0 - X0 i 1 * w.1 i 1))) ∧
    (a = 11 → gVec a w = ∑ i : Fin 8,
      (w.1 i 2 * X0 i 0 * X0 i 1 + X0 i 2 * (w.1 i 0 * X0 i 1 + X0 i 0 * w.1 i 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro rfl
    simp only [gVec, gVecLM, row2LM, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro rfl; rfl
  · rintro rfl; rfl
  · rintro rfl; rfl
  · rintro rfl; rfl
  · rintro rfl
    simp only [gVec, gVecLM, LinearMap.sub_apply, row2LM, LinearMap.coe_mk, AddHom.coe_mk,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro rfl; rfl
  · rintro rfl
    simp only [gVec, gVecLM, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      row3LM, row1LM, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := X0_z_sq i
    calc
      w.1 i 2 * X0 i 2 * X0 i 0 + X0 i 2 * w.1 i 2 * X0 i 0 + X0 i 2 * X0 i 2 * w.1 i 0 -
          1 / 3 * w.1 i 0 =
        2 * (X0 i 2 * X0 i 0 * w.1 i 2) + (X0 i 2 ^ 2 - 1 / 3) * w.1 i 0 := by ring
      _ = 2 * (X0 i 2 * X0 i 0 * w.1 i 2) := by rw [hz]; ring
  · rintro rfl
    simp only [gVec, gVecLM, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      row3LM, row1LM, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := X0_z_sq i
    calc
      w.1 i 2 * X0 i 2 * X0 i 1 + X0 i 2 * w.1 i 2 * X0 i 1 + X0 i 2 * X0 i 2 * w.1 i 1 -
          1 / 3 * w.1 i 1 =
        2 * (X0 i 2 * X0 i 1 * w.1 i 2) + (X0 i 2 ^ 2 - 1 / 3) * w.1 i 1 := by ring
      _ = 2 * (X0 i 2 * X0 i 1 * w.1 i 2) := by rw [hz]; ring
  · rintro rfl
    simp only [gVec, gVecLM, LinearMap.sub_apply, row3LM, LinearMap.coe_mk, AddHom.coe_mk,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro rfl
    simp only [gVec, gVecLM, row3LM, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma gVec_mem_span {r : ℕ} (hr : r ≤ 3) (a : Fin 12)
    (ha : (r = 1 ∧ (a = 0 ∨ a = 2 ∨ a = 3)) ∨ (r = 2 ∧ a.val < 8) ∨ r = 3) :
    eval16 (gVec a) ∈ Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := r) h)) := by
  have hmem_row1 (c : Fin 3) (hr1 : 1 ≤ r) :
      eval16 (row1 c) ∈ Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := r) h)) := by
    apply Submodule.subset_span
    refine ⟨⟨⟨1, by omega⟩, fun _ => c⟩, ?_⟩
    dsimp only
    rw [genRow_eq_row1 ⟨1, by omega⟩ rfl]
  have hmem_row2 (c d : Fin 3) (hr2 : 2 ≤ r) :
      eval16 (row2 c d) ∈ Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := r) h)) := by
    apply Submodule.subset_span
    refine ⟨⟨⟨2, by omega⟩, ![c, d]⟩, ?_⟩
    dsimp only
    rw [genRow_eq_row2 ⟨2, by omega⟩ rfl]
    rfl
  have hmem_row3 (c d e : Fin 3) (hr3 : 3 ≤ r) :
      eval16 (row3 c d e) ∈ Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := r) h)) := by
    apply Submodule.subset_span
    refine ⟨⟨⟨3, by omega⟩, ![c, d, e]⟩, ?_⟩
    dsimp only
    rw [genRow_eq_row3 ⟨3, by omega⟩ rfl]
    rfl
  have h1 : 1 ≤ r := by rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl <;> omega
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmem_row1 2 h1
  · have h2 : 2 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, _⟩ | rfl <;> omega
    exact hmem_row2 2 2 h2
  · exact hmem_row1 0 h1
  · exact hmem_row1 1 h1
  · have h2 : 2 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, _⟩ | rfl <;> omega
    exact hmem_row2 2 0 h2
  · have h2 : 2 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, _⟩ | rfl <;> omega
    exact hmem_row2 2 1 h2
  · have h2 : 2 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, _⟩ | rfl <;> omega
    change eval16 (row2 0 0 - row2 1 1) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ (hmem_row2 0 0 h2) (hmem_row2 1 1 h2)
  · have h2 : 2 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, _⟩ | rfl <;> omega
    exact hmem_row2 0 1 h2
  · have h3 : 3 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;> omega
    change eval16 (row3 2 2 0 - (1 / 3 : ℝ) • row1 0) ∈ _
    rw [map_sub, map_smul]
    exact Submodule.sub_mem _ (hmem_row3 2 2 0 h3) (Submodule.smul_mem _ _ (hmem_row1 0 h1))
  · have h3 : 3 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;> omega
    change eval16 (row3 2 2 1 - (1 / 3 : ℝ) • row1 1) ∈ _
    rw [map_sub, map_smul]
    exact Submodule.sub_mem _ (hmem_row3 2 2 1 h3) (Submodule.smul_mem _ _ (hmem_row1 1 h1))
  · have h3 : 3 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;> omega
    change eval16 (row3 2 0 0 - row3 2 1 1) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ (hmem_row3 2 0 0 h3) (hmem_row3 2 1 1 h3)
  · have h3 : 3 ≤ r := by rcases ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;> omega
    exact hmem_row3 2 0 1 h3

private lemma sum_fin8 (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_eight]

private noncomputable def tVec : Fin 12 → T0
  | 0 => mkTan ![1, 1, 1, 1, 1, 1, 1, 1] 0
  | 1 => mkTan ![1, 1, 1, 1, -1, -1, -1, -1] 0
  | 2 => mkTan 0 ![0, -1, 0, 1, 0, 0, 0, 0]
  | 3 => mkTan 0 ![1, 0, -1, 0, 0, 0, 0, 0]
  | 4 => mkTan 0 ![0, 0, 0, 0, -1, -1, 1, 1]
  | 5 => mkTan 0 ![0, 0, 0, 0, 1, -1, -1, 1]
  | 6 => mkTan ![1, -1, 1, -1, 0, 0, 0, 0] 0
  | 7 => mkTan 0 ![0, 0, 0, 0, 1, -1, 1, -1]
  | 8 => mkTan ![1, 0, -1, 0, 0, 0, 0, 0] 0
  | 9 => mkTan ![0, 1, 0, -1, 0, 0, 0, 0] 0
  | 10 => mkTan ![0, 0, 0, 0, 1, -1, 1, -1] 0
  | 11 => mkTan 0 ![1, -1, 1, -1, 0, 0, 0, 0]

private lemma gVec_tVec_0 : ∀ a : Fin 12, gVec a (tVec 0) = if a = 0 then 8 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 0)).1 rfl, sum_fin8]; simp [tVec, mkTan, vHt, xyz]; norm_num
  · rw [(gVec_eq 1 (tVec 0)).2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 2 (tVec 0)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 0)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 0)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 5 (tVec 0)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 6 (tVec 0)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 0)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 8 (tVec 0)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 9 (tVec 0)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 10 (tVec 0)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 11 (tVec 0)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring

private lemma gVec_tVec_1 : ∀ a : Fin 12, gVec a (tVec 1) = if a = 1 then 16 * s0 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 1)).1 rfl, sum_fin8]; simp [tVec, mkTan, vHt, xyz]
  · rw [(gVec_eq 1 (tVec 1)).2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 2 (tVec 1)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 1)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 1)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 5 (tVec 1)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 6 (tVec 1)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 1)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 8 (tVec 1)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 9 (tVec 1)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 10 (tVec 1)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 11 (tVec 1)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring

private lemma gVec_tVec_2 : ∀ a : Fin 12,
    gVec a (tVec 2) = if a = 2 then 2 * r0 else if a = 4 then 2 * s0 * r0 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 2)).1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 1 (tVec 2)).2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 2 (tVec 2)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 3 (tVec 2)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 2)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 5 (tVec 2)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 6 (tVec 2)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 2)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 8 (tVec 2)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 9 (tVec 2)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 10 (tVec 2)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 11 (tVec 2)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_3 : ∀ a : Fin 12,
    gVec a (tVec 3) = if a = 3 then 2 * r0 else if a = 5 then 2 * s0 * r0 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 3)).1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 1 (tVec 3)).2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 2 (tVec 3)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 3)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 4 (tVec 3)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 5 (tVec 3)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 6 (tVec 3)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 3)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 8 (tVec 3)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 9 (tVec 3)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 10 (tVec 3)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 11 (tVec 3)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_4 : ∀ a : Fin 12,
    gVec a (tVec 4) = if a = 2 then 4 * s0 else if a = 4 then -4 * s0 ^ 2 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 4)).1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 1 (tVec 4)).2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 2 (tVec 4)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 3 (tVec 4)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 4)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 5 (tVec 4)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 6 (tVec 4)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 4)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 8 (tVec 4)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 9 (tVec 4)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 10 (tVec 4)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 11 (tVec 4)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_5 : ∀ a : Fin 12,
    gVec a (tVec 5) = if a = 3 then 4 * s0 else if a = 5 then -4 * s0 ^ 2 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 5)).1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 1 (tVec 5)).2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 2 (tVec 5)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 5)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 4 (tVec 5)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 5 (tVec 5)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 6 (tVec 5)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 7 (tVec 5)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 8 (tVec 5)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 9 (tVec 5)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 10 (tVec 5)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 11 (tVec 5)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_6 : ∀ a : Fin 12,
    gVec a (tVec 6) = if a = 6 then -12 * s0 * r0 ^ 2 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 6)).1 rfl, sum_fin8]; simp [tVec, mkTan, vHt, xyz]
  · rw [(gVec_eq 1 (tVec 6)).2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 2 (tVec 6)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 6)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 6)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 5 (tVec 6)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 6 (tVec 6)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 7 (tVec 6)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 8 (tVec 6)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 9 (tVec 6)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 10 (tVec 6)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    ring_nf
    simp [s0_sq, r0_sq]
    norm_num
  · rw [(gVec_eq 11 (tVec 6)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_7 : ∀ a : Fin 12,
    gVec a (tVec 7) = if a = 6 then -16 * s0 ^ 2 else if a = 10 then 16 * s0 ^ 3 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 7)).1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 1 (tVec 7)).2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 2 (tVec 7)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 7)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 7)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 5 (tVec 7)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 6 (tVec 7)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 7 (tVec 7)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 8 (tVec 7)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 9 (tVec 7)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 10 (tVec 7)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 11 (tVec 7)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_8 :
    gVec 8 (tVec 8) = 4 * s0 * r0 ∧
    ∀ a : Fin 12, a ≠ 2 → a ≠ 4 → a ≠ 8 → gVec a (tVec 8) = 0 := by
  refine ⟨?_, fun a h2 h4 h8 => ?_⟩
  · rw [(gVec_eq 8 (tVec 8)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(gVec_eq 0 (tVec 8)).1 rfl, sum_fin8]; simp [tVec, mkTan, vHt, xyz]
    · rw [(gVec_eq 1 (tVec 8)).2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · exact absurd rfl h2
    · rw [(gVec_eq 3 (tVec 8)).2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · exact absurd rfl h4
    · rw [(gVec_eq 5 (tVec 8)).2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · rw [(gVec_eq 6 (tVec 8)).2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · rw [(gVec_eq 7 (tVec 8)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · exact absurd rfl h8
    · rw [(gVec_eq 9 (tVec 8)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · rw [(gVec_eq 10 (tVec 8)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
      ring_nf
    · rw [(gVec_eq 11 (tVec 8)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_9 :
    gVec 9 (tVec 9) = 4 * s0 * r0 ∧
    ∀ a : Fin 12, a ≠ 3 → a ≠ 5 → a ≠ 9 → gVec a (tVec 9) = 0 := by
  refine ⟨?_, fun a h3 h5 h9 => ?_⟩
  · rw [(gVec_eq 9 (tVec 9)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(gVec_eq 0 (tVec 9)).1 rfl, sum_fin8]; simp [tVec, mkTan, vHt, xyz]
    · rw [(gVec_eq 1 (tVec 9)).2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · rw [(gVec_eq 2 (tVec 9)).2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · exact absurd rfl h3
    · rw [(gVec_eq 4 (tVec 9)).2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · exact absurd rfl h5
    · rw [(gVec_eq 6 (tVec 9)).2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · rw [(gVec_eq 7 (tVec 9)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · rw [(gVec_eq 8 (tVec 9)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    · exact absurd rfl h9
    · rw [(gVec_eq 10 (tVec 9)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
      ring_nf
    · rw [(gVec_eq 11 (tVec 9)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
      simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]

private lemma gVec_tVec_10 : ∀ a : Fin 12,
    gVec a (tVec 10) = if a = 7 then 12 * s0 ^ 3 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 10)).1 rfl, sum_fin8]; simp [tVec, mkTan, vHt, xyz]
  · rw [(gVec_eq 1 (tVec 10)).2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 2 (tVec 10)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 10)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 10)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 5 (tVec 10)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 6 (tVec 10)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 10)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 8 (tVec 10)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 9 (tVec 10)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 10 (tVec 10)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 11 (tVec 10)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vHt, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
    ring_nf
    simp [s0_sq, s0_pow4]
    norm_num

private lemma gVec_tVec_11 : ∀ a : Fin 12,
    gVec a (tVec 11) = if a = 7 then 4 * r0 ^ 2 else if a = 11 then 4 * s0 * r0 ^ 2 else 0 := by
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(gVec_eq 0 (tVec 11)).1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 1 (tVec 11)).2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 2 (tVec 11)).2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 3 (tVec 11)).2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 4 (tVec 11)).2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 5 (tVec 11)).2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 6 (tVec 11)).2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 7 (tVec 11)).2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring
  · rw [(gVec_eq 8 (tVec 11)).2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 9 (tVec 11)).2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]; simp [tVec, mkTan, vAz, xyz]
  · rw [(gVec_eq 10 (tVec 11)).2.2.2.2.2.2.2.2.2.2.1 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]
  · rw [(gVec_eq 11 (tVec 11)).2.2.2.2.2.2.2.2.2.2.2 rfl, sum_fin8]
    simp [tVec, mkTan, vAz, xyz, X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7]; ring

private noncomputable def tanToE16 (w : T0) : E16 :=
  WithLp.toLp 2 (fun m => tanCoeff w m)

private lemma inner_eval16_tanToE16 (L : Points 8 →ₗ[ℝ] ℝ) (w : T0) :
    ⟪eval16 (fun t : T0 => L t.1), tanToE16 w⟫ = L w.1 := by
  rw [PiLp.inner_apply]
  conv_rhs => rw [tan_eq_sum_basisTan w, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RCLike.inner_apply, conj_trivial, eval16_apply, map_smul, smul_eq_mul]
  rfl

private lemma eval16_gVec_linIndep : LinearIndependent ℝ (fun a : Fin 12 => eval16 (gVec a)) := by
  have hs0 := s0_pos
  have hr0 := r0_pos
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have heval (t : T0) : ∑ a : Fin 12, c a * gVec a t = 0 := by
    have hdot : ⟪∑ a : Fin 12, c a • eval16 (gVec a), tanToE16 t⟫ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hdot
    have hsum_pair (a : Fin 12) : ⟪c a • eval16 (gVec a), tanToE16 t⟫ = c a * gVec a t := by
      have hfun : eval16 (gVec a) = eval16 (fun x : T0 => gVecLM a x.1) := rfl
      rw [real_inner_smul_left, hfun, inner_eval16_tanToE16 (gVecLM a) t]
      rfl
    simpa [hsum_pair] using hdot
  have eq0 := heval (tVec 0)
  have eq1 := heval (tVec 1)
  have eq2 := heval (tVec 2)
  have eq3 := heval (tVec 3)
  have eq4 := heval (tVec 4)
  have eq5 := heval (tVec 5)
  have eq6 := heval (tVec 6)
  have eq7 := heval (tVec 7)
  have eq8 := heval (tVec 8)
  have eq9 := heval (tVec 9)
  have eq10 := heval (tVec 10)
  have eq11 := heval (tVec 11)
  simp_rw [gVec_tVec_0] at eq0
  simp_rw [gVec_tVec_1] at eq1
  simp_rw [gVec_tVec_2] at eq2
  simp_rw [gVec_tVec_3] at eq3
  simp_rw [gVec_tVec_4] at eq4
  simp_rw [gVec_tVec_5] at eq5
  simp_rw [gVec_tVec_6] at eq6
  simp_rw [gVec_tVec_7] at eq7
  simp_rw [gVec_tVec_10] at eq10
  simp_rw [gVec_tVec_11] at eq11
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at eq0 eq1 eq6 eq10
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * (16 * s0) = 0 := by simpa using eq1
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)
  have hc6 : c 6 = 0 := by
    have hmul : c 6 * (-12 * s0 * r0 ^ 2) = 0 := by simpa using eq6
    have hne : -12 * s0 * r0 ^ 2 ≠ 0 := by
      rw [r0_sq]
      nlinarith [s0_pos]
    exact (mul_eq_zero.mp hmul).resolve_right hne
  have hc7 : c 7 = 0 := by
    have hmul : c 7 * (12 * s0 ^ 3) = 0 := by simpa using eq10
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)
  have hc24 : 2 * r0 * c 2 + 2 * s0 * r0 * c 4 = 0 := by
    have h' : (∑ x : Fin 12, if x = 2 then c x * (2 * r0) else 0) +
        (∑ x : Fin 12, if x = 4 then c x * (2 * s0 * r0) else 0) =
        ∑ x : Fin 12, c x * (if x = 2 then 2 * r0 else if x = 4 then 2 * s0 * r0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases fin12_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    rw [eq2] at h'
    simp at h'
    linarith
  have hc24' : 4 * s0 * c 2 - 4 * s0 ^ 2 * c 4 = 0 := by
    have h' : (∑ x : Fin 12, if x = 2 then c x * (4 * s0) else 0) +
        (∑ x : Fin 12, if x = 4 then c x * (-4 * s0 ^ 2) else 0) =
        ∑ x : Fin 12, c x * (if x = 2 then 4 * s0 else if x = 4 then -4 * s0 ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases fin12_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    rw [eq4] at h'
    simp at h'
    linarith
  have hc2 : c 2 = 0 := by
    have hdet : s0 * (2 * r0 * c 2 + 2 * s0 * r0 * c 4) +
        (r0 / 2) * (4 * s0 * c 2 - 4 * s0 ^ 2 * c 4) = 4 * s0 * r0 * c 2 := by ring
    have hz : 4 * s0 * r0 * c 2 = 0 := by rw [← hdet, hc24, hc24']; ring
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hc4 : c 4 = 0 := by
    rw [hc2, mul_zero, zero_add] at hc24
    exact (mul_eq_zero.mp hc24).resolve_left (by positivity)
  have hc35 : 2 * r0 * c 3 + 2 * s0 * r0 * c 5 = 0 := by
    have h' : (∑ x : Fin 12, if x = 3 then c x * (2 * r0) else 0) +
        (∑ x : Fin 12, if x = 5 then c x * (2 * s0 * r0) else 0) =
        ∑ x : Fin 12, c x * (if x = 3 then 2 * r0 else if x = 5 then 2 * s0 * r0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases fin12_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    rw [eq3] at h'
    simp at h'
    linarith
  have hc35' : 4 * s0 * c 3 - 4 * s0 ^ 2 * c 5 = 0 := by
    have h' : (∑ x : Fin 12, if x = 3 then c x * (4 * s0) else 0) +
        (∑ x : Fin 12, if x = 5 then c x * (-4 * s0 ^ 2) else 0) =
        ∑ x : Fin 12, c x * (if x = 3 then 4 * s0 else if x = 5 then -4 * s0 ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases fin12_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    rw [eq5] at h'
    simp at h'
    linarith
  have hc3 : c 3 = 0 := by
    have hdet : s0 * (2 * r0 * c 3 + 2 * s0 * r0 * c 5) +
        (r0 / 2) * (4 * s0 * c 3 - 4 * s0 ^ 2 * c 5) = 4 * s0 * r0 * c 3 := by ring
    have hz : 4 * s0 * r0 * c 3 = 0 := by rw [← hdet, hc35, hc35']; ring
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hc5 : c 5 = 0 := by
    rw [hc3, mul_zero, zero_add] at hc35
    exact (mul_eq_zero.mp hc35).resolve_left (by positivity)
  have hc8 : c 8 = 0 := by
    have hterm (a : Fin 12) : c a * gVec a (tVec 8) = if a = 8 then c 8 * (4 * s0 * r0) else 0 := by
      by_cases ha8 : a = 8
      · subst ha8; simp [gVec_tVec_8.1]
      · by_cases ha2 : a = 2
        · subst ha2; simp [hc2]
        · by_cases ha4 : a = 4
          · subst ha4; simp [hc4]
          · simp [ha8, gVec_tVec_8.2 a ha2 ha4 ha8]
    simp_rw [hterm] at eq8
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at eq8
    exact (mul_eq_zero.mp eq8).resolve_right (by positivity)
  have hc9 : c 9 = 0 := by
    have hterm (a : Fin 12) : c a * gVec a (tVec 9) = if a = 9 then c 9 * (4 * s0 * r0) else 0 := by
      by_cases ha9 : a = 9
      · subst ha9; simp [gVec_tVec_9.1]
      · by_cases ha3 : a = 3
        · subst ha3; simp [hc3]
        · by_cases ha5 : a = 5
          · subst ha5; simp [hc5]
          · simp [ha9, gVec_tVec_9.2 a ha3 ha5 ha9]
    simp_rw [hterm] at eq9
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at eq9
    exact (mul_eq_zero.mp eq9).resolve_right (by positivity)
  have hc10 : c 10 = 0 := by
    have h' : (∑ x : Fin 12, if x = 6 then c x * (-16 * s0 ^ 2) else 0) +
        (∑ x : Fin 12, if x = 10 then c x * (16 * s0 ^ 3) else 0) =
        ∑ x : Fin 12, c x * (if x = 6 then -16 * s0 ^ 2 else if x = 10 then 16 * s0 ^ 3 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases fin12_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    rw [eq7] at h'
    simp [hc6] at h'
    exact h'.resolve_right s0_pos.ne'
  have hc11 : c 11 = 0 := by
    have h' : (∑ x : Fin 12, if x = 7 then c x * (4 * r0 ^ 2) else 0) +
        (∑ x : Fin 12, if x = 11 then c x * (4 * s0 * r0 ^ 2) else 0) =
        ∑ x : Fin 12, c x * (if x = 7 then 4 * r0 ^ 2 else if x = 11 then 4 * s0 * r0 ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases fin12_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    rw [eq11] at h'
    simp [hc7] at h'
    rcases h' with h | h | h
    · exact h
    · exact absurd h s0_pos.ne'
    · exact absurd h r0_pos.ne'
  intro a
  rcases fin12_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

private lemma rank_1 : prismMomentRank 1 = 3 := by
  dsimp [prismMomentRank]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (genRow (r := 1)))) = 3
  rw [span_finrank_eq_eval16 (by decide)]
  let W := Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := 1) h))
  let idx3 : Fin 3 → Fin 12 := ![0, 2, 3]
  have hidx3_inj : Function.Injective idx3 := by
    intro a b hab
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      simp_all [idx3]
  have hli3 : LinearIndependent ℝ (fun a : Fin 3 => eval16 (gVec (idx3 a))) :=
    eval16_gVec_linIndep.comp idx3 hidx3_inj
  have hsub1 : Submodule.span ℝ (Set.range fun a : Fin 3 => eval16 (gVec (idx3 a))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    apply gVec_mem_span (by decide) (idx3 a)
    left
    rcases fin3_cases a with rfl | rfl | rfl <;> simp [idx3]
  have hsub2 : W ≤ Submodule.span ℝ (Set.range fun a : Fin 3 => eval16 (gVec (idx3 a))) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨j, hj⟩, α⟩, rfl⟩
    dsimp only
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · rw [genRow_eq_zero ⟨0, hj⟩ rfl α, map_zero]
      exact Submodule.zero_mem _
    · rw [genRow_eq_row1 ⟨1, hj⟩ rfl α]
      apply Submodule.subset_span
      rcases fin3_cases (α ⟨0, by change 0 < 1; decide⟩) with h0 | h0 | h0
      · exact ⟨1, by rw [h0]; rfl⟩
      · exact ⟨2, by rw [h0]; rfl⟩
      · exact ⟨0, by rw [h0]; rfl⟩
  have heq : W = Submodule.span ℝ (Set.range fun a : Fin 3 => eval16 (gVec (idx3 a))) :=
    le_antisymm hsub2 hsub1
  change Module.finrank ℝ W = 3
  rw [heq, finrank_span_eq_card hli3, Fintype.card_fin]

private lemma rank_2 : prismMomentRank 2 = 8 := by
  dsimp [prismMomentRank]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (genRow (r := 2)))) = 8
  rw [span_finrank_eq_eval16 (by decide)]
  let W := Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := 2) h))
  let idx8 : Fin 8 → Fin 12 := fun a => ⟨a.val, by omega⟩
  have hidx8_inj : Function.Injective idx8 := by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp [idx8] at hv
    exact Fin.ext hv
  have hli8 : LinearIndependent ℝ (fun a : Fin 8 => eval16 (gVec (idx8 a))) :=
    eval16_gVec_linIndep.comp idx8 hidx8_inj
  have hsub1 : Submodule.span ℝ (Set.range fun a : Fin 8 => eval16 (gVec (idx8 a))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact gVec_mem_span (by decide) (idx8 a) (Or.inr (Or.inl ⟨rfl, a.isLt⟩))
  have hsub2 : W ≤ Submodule.span ℝ (Set.range fun a : Fin 8 => eval16 (gVec (idx8 a))) := by
    let S8 := Submodule.span ℝ (Set.range fun a : Fin 8 => eval16 (gVec (idx8 a)))
    have hg (a : Fin 8) : eval16 (gVec (idx8 a)) ∈ S8 :=
      Submodule.subset_span ⟨a, rfl⟩
    have hr200 : eval16 (row2 0 0) ∈ S8 := by
      have hsum : eval16 (row2 0 0) + eval16 (row2 1 1) + eval16 (row2 2 2) = 0 := by
        rw [← map_add, ← map_add]
        have hz : row2 0 0 + row2 1 1 + row2 2 2 = 0 := by ext w; exact row2_trace w
        rw [hz, map_zero]
      have hdiff : eval16 (row2 0 0) - eval16 (row2 1 1) ∈ S8 := by
        rw [← map_sub]
        exact hg 6
      have h22 : eval16 (row2 2 2) ∈ S8 := hg 1
      have h2x : (2 : ℝ) • eval16 (row2 0 0) =
          (eval16 (row2 0 0) - eval16 (row2 1 1)) +
            (eval16 (row2 0 0) + eval16 (row2 1 1) + eval16 (row2 2 2)) -
            eval16 (row2 2 2) := by
        ext k; simp; ring
      have h2mem : (2 : ℝ) • eval16 (row2 0 0) ∈ S8 := by
        rw [h2x, hsum, add_zero]
        exact S8.sub_mem hdiff h22
      have hinv := S8.smul_mem (1 / 2 : ℝ) h2mem
      simpa [smul_smul] using hinv
    have hr211 : eval16 (row2 1 1) ∈ S8 := by
      have hdiff : eval16 (row2 0 0) - eval16 (row2 1 1) ∈ S8 := by
        rw [← map_sub]; exact hg 6
      have heq : eval16 (row2 1 1) = eval16 (row2 0 0) - (eval16 (row2 0 0) - eval16 (row2 1 1)) := by
        abel
      rw [heq]
      exact S8.sub_mem hr200 hdiff
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨j, hj⟩, α⟩, rfl⟩
    dsimp only
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · rw [genRow_eq_zero ⟨0, hj⟩ rfl α, map_zero]
      exact S8.zero_mem
    · rw [genRow_eq_row1 ⟨1, hj⟩ rfl α]
      rcases fin3_cases (α ⟨0, by change 0 < 1; decide⟩) with h0 | h0 | h0
      · rw [h0]; exact hg 2
      · rw [h0]; exact hg 3
      · rw [h0]; exact hg 0
    · rw [genRow_eq_row2 ⟨2, hj⟩ rfl α]
      rcases fin3_cases (α ⟨0, by change 0 < 2; decide⟩) with h0 | h0 | h0 <;>
        rcases fin3_cases (α ⟨1, by change 1 < 2; decide⟩) with h1 | h1 | h1
      · rw [h0, h1]; exact hr200
      · rw [h0, h1]; exact hg 7
      · rw [h0, h1, row2_symm]; exact hg 4
      · rw [h0, h1, row2_symm]; exact hg 7
      · rw [h0, h1]; exact hr211
      · rw [h0, h1, row2_symm]; exact hg 5
      · rw [h0, h1]; exact hg 4
      · rw [h0, h1]; exact hg 5
      · rw [h0, h1]; exact hg 1
  have heq : W = Submodule.span ℝ (Set.range fun a : Fin 8 => eval16 (gVec (idx8 a))) :=
    le_antisymm hsub2 hsub1
  change Module.finrank ℝ W = 8
  rw [heq, finrank_span_eq_card hli8, Fintype.card_fin]

private lemma X0_sum1 (a : Fin 3) : ∑ i : Fin 8, X0 i a = 0 := by
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7, xyz]

private lemma X0_sum2 (a b : Fin 3) :
    ∑ i : Fin 8, X0 i a * X0 i b = if a = b then 8 / 3 else 0 := by
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7, xyz] <;>
    linarith [r0_sq, s0_sq]

private lemma X0_sum3 (a b c : Fin 3) : ∑ i : Fin 8, X0 i a * X0 i b * X0 i c = 0 := by
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    simp [X0_0, X0_1, X0_2, X0_3, X0_4, X0_5, X0_6, X0_7, xyz] <;>
    ring_nf <;>
    simp [r0_sq, s0_cube] <;>
    ring

private noncomputable def kerTan : Fin 4 → T0
  | 0 => mkTan 0 ![1, 1, 1, 1, 0, 0, 0, 0]
  | 1 => mkTan 0 ![0, 0, 0, 0, 1, 1, 1, 1]
  | 2 => ⟨fun i => xyz 0 (-X0 i 2) (X0 i 1), fun i => by
      have hx : X0 i = xyz (X0 i 0) (X0 i 1) (X0 i 2) := by ext k; fin_cases k <;> rfl
      conv_lhs => rw [hx]; rw [inner_xyz]
      ring⟩
  | 3 => ⟨fun i => xyz (X0 i 2) 0 (-X0 i 0), fun i => by
      have hx : X0 i = xyz (X0 i 0) (X0 i 1) (X0 i 2) := by ext k; fin_cases k <;> rfl
      conv_lhs => rw [hx]; rw [inner_xyz]
      ring⟩

private lemma kerTan_linIndep : LinearIndependent ℝ (fun m : Fin 4 => tanToE16 (kerTan m)) := by
  have hr0 := r0_pos
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have hsum_apply (k : Fin 16) (f : Fin 4 → E16) :
      (∑ m : Fin 4, f m) k = ∑ m : Fin 4, f m k := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp [PiLp.add_apply]
  have hcoord (k : Fin 16) : ∑ m : Fin 4, c m * tanToE16 (kerTan m) k = 0 := by
    have := congrArg (fun v : E16 => v k) hc
    rw [hsum_apply] at this
    simpa [PiLp.smul_apply, smul_eq_mul] using this
  have hk00 : tanToE16 (kerTan 0) 0 = 0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, mkTan, vAz, xyz]
  have hk10 : tanToE16 (kerTan 1) 0 = 0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, mkTan, vAz, xyz]
  have hk20 : tanToE16 (kerTan 2) 0 = 0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, X0_0, xyz]
  have hk30 : tanToE16 (kerTan 3) 0 = -r0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, X0_0, xyz]
  have hk01 : tanToE16 (kerTan 0) 1 = 0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, mkTan, vAz, xyz]
  have hk11 : tanToE16 (kerTan 1) 1 = 0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, mkTan, vAz, xyz]
  have hk21 : tanToE16 (kerTan 2) 1 = r0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, X0_1, xyz]
  have hk31 : tanToE16 (kerTan 3) 1 = 0 := by
    dsimp [tanToE16, tanCoeff]; simp [kerTan, X0_1, xyz]
  have hk08 : tanToE16 (kerTan 0) 8 = 1 := by
    dsimp [tanToE16, tanCoeff]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [kerTan, mkTan, vAz, X0_0, xyz]
    linarith [r0_sq]
  have hk18 : tanToE16 (kerTan 1) 8 = 0 := by
    dsimp [tanToE16, tanCoeff]
    simp [kerTan, mkTan, vAz, xyz]
  have hk012 : tanToE16 (kerTan 0) 12 = 0 := by
    dsimp [tanToE16, tanCoeff]
    simp [kerTan, mkTan, vAz, xyz]
  have hk112 : tanToE16 (kerTan 1) 12 = 1 := by
    dsimp [tanToE16, tanCoeff]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [kerTan, mkTan, vAz, X0_4, xyz]
    linarith [s0_sq]
  have h0 := hcoord 0
  rw [Fin.sum_univ_four, hk00, hk10, hk20, hk30] at h0
  have hc3 : c 3 = 0 := by
    have hmul : c 3 * (-r0) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith [r0_pos])
  have h1 := hcoord 1
  rw [Fin.sum_univ_four, hk01, hk11, hk21, hk31] at h1
  have hc2 : c 2 = 0 := by
    have hmul : c 2 * r0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right r0_pos.ne'
  have h8 := hcoord 8
  rw [Fin.sum_univ_four, hk08, hk18, hc2, hc3] at h8
  have hc0 : c 0 = 0 := by linarith
  have h12 := hcoord 12
  rw [Fin.sum_univ_four, hk012, hk112, hc2, hc3] at h12
  have hc1 : c 1 = 0 := by linarith
  intro m
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> assumption

private lemma xyz_0 (x y z : ℝ) : xyz x y z 0 = x := by simp [xyz]
private lemma xyz_1 (x y z : ℝ) : xyz x y z 1 = y := by simp [xyz]
private lemma xyz_2 (x y z : ℝ) : xyz x y z 2 = z := by simp [xyz]

private lemma kerTan_2_apply (i : Fin 8) :
    (kerTan 2).1 i 0 = 0 ∧ (kerTan 2).1 i 1 = -X0 i 2 ∧ (kerTan 2).1 i 2 = X0 i 1 :=
  ⟨xyz_0 _ _ _, xyz_1 _ _ _, xyz_2 _ _ _⟩

private lemma kerTan_3_apply (i : Fin 8) :
    (kerTan 3).1 i 0 = X0 i 2 ∧ (kerTan 3).1 i 1 = 0 ∧ (kerTan 3).1 i 2 = -X0 i 0 :=
  ⟨xyz_0 _ _ _, xyz_1 _ _ _, xyz_2 _ _ _⟩

private lemma kerTan_0_row1 (a : Fin 3) : row1 a (kerTan 0) = 0 := by
  simp only [row1, row1LM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [kerTan, mkTan, vAz, X0_0, X0_1, X0_2, X0_3, xyz]

private lemma kerTan_1_row1 (a : Fin 3) : row1 a (kerTan 1) = 0 := by
  simp only [row1, row1LM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [kerTan, mkTan, vAz, X0_4, X0_5, X0_6, X0_7, xyz]

private lemma kerTan_2_row1 (a : Fin 3) : row1 a (kerTan 2) = 0 := by
  simp only [row1, row1LM, LinearMap.coe_mk, AddHom.coe_mk]
  rcases fin3_cases a with rfl | rfl | rfl
  · simp [(kerTan_2_apply _).1]
  · simp only [(kerTan_2_apply _).2.1, Finset.sum_neg_distrib, neg_eq_zero]
    exact X0_sum1 2
  · simp_rw [(kerTan_2_apply _).2.2]
    exact X0_sum1 1

private lemma kerTan_3_row1 (a : Fin 3) : row1 a (kerTan 3) = 0 := by
  simp only [row1, row1LM, LinearMap.coe_mk, AddHom.coe_mk]
  rcases fin3_cases a with rfl | rfl | rfl
  · simp_rw [(kerTan_3_apply _).1]
    exact X0_sum1 2
  · simp [(kerTan_3_apply _).2.1]
  · simp only [(kerTan_3_apply _).2.2, Finset.sum_neg_distrib, neg_eq_zero]
    exact X0_sum1 0

private lemma kerTan_0_row2 (a b : Fin 3) : row2 a b (kerTan 0) = 0 := by
  simp only [row2, row2LM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [kerTan, mkTan, vAz, X0_0, X0_1, X0_2, X0_3, xyz]

private lemma kerTan_1_row2 (a b : Fin 3) : row2 a b (kerTan 1) = 0 := by
  simp only [row2, row2LM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [kerTan, mkTan, vAz, X0_4, X0_5, X0_6, X0_7, xyz]

private lemma kerTan_2_row2 (a b : Fin 3) : row2 a b (kerTan 2) = 0 := by
  simp only [row2, row2LM, LinearMap.coe_mk, AddHom.coe_mk]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · simp [(kerTan_2_apply _).1]
  · have h := X0_sum2 0 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 0 * X0 i 1 + X0 i 0 * (kerTan 2).1 i 1) =
        -∑ i : Fin 8, X0 i 0 * X0 i 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_2_apply i).1, (kerTan_2_apply i).2.1]; ring
    rw [h', h, neg_zero]
  · have h := X0_sum2 0 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 0 * X0 i 2 + X0 i 0 * (kerTan 2).1 i 2) =
        ∑ i : Fin 8, X0 i 0 * X0 i 1 :=
      Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_2_apply i).1, (kerTan_2_apply i).2.2]; ring
    rw [h', h]
  · have h := X0_sum2 2 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 1 * X0 i 0 + X0 i 1 * (kerTan 2).1 i 0) =
        -∑ i : Fin 8, X0 i 2 * X0 i 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_2_apply i).2.1, (kerTan_2_apply i).1]; ring
    rw [h', h, neg_zero]
  · have h := X0_sum2 2 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 1 * X0 i 1 + X0 i 1 * (kerTan 2).1 i 1) =
        (-2) * ∑ i : Fin 8, X0 i 2 * X0 i 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [(kerTan_2_apply i).2.1]; ring
    rw [h', h, mul_zero]
  · have h1 := X0_sum2 1 1
    have h2 := X0_sum2 2 2
    simp only [↓reduceIte] at h1 h2
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 1 * X0 i 2 + X0 i 1 * (kerTan 2).1 i 2) =
        (∑ i : Fin 8, X0 i 1 * X0 i 1) - ∑ i : Fin 8, X0 i 2 * X0 i 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_2_apply i).2.1, (kerTan_2_apply i).2.2]; ring
    rw [h', h1, h2, sub_self]
  · have h := X0_sum2 1 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 2 * X0 i 0 + X0 i 2 * (kerTan 2).1 i 0) =
        ∑ i : Fin 8, X0 i 1 * X0 i 0 :=
      Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_2_apply i).2.2, (kerTan_2_apply i).1]; ring
    rw [h', h]
  · have h1 := X0_sum2 1 1
    have h2 := X0_sum2 2 2
    simp only [↓reduceIte] at h1 h2
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 2 * X0 i 1 + X0 i 2 * (kerTan 2).1 i 1) =
        (∑ i : Fin 8, X0 i 1 * X0 i 1) - ∑ i : Fin 8, X0 i 2 * X0 i 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_2_apply i).2.2, (kerTan_2_apply i).2.1]; ring
    rw [h', h1, h2, sub_self]
  · have h := X0_sum2 1 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 2).1 i 2 * X0 i 2 + X0 i 2 * (kerTan 2).1 i 2) =
        2 * ∑ i : Fin 8, X0 i 1 * X0 i 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [(kerTan_2_apply i).2.2]; ring
    rw [h', h, mul_zero]

private lemma kerTan_3_row2 (a b : Fin 3) : row2 a b (kerTan 3) = 0 := by
  simp only [row2, row2LM, LinearMap.coe_mk, AddHom.coe_mk]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · have h := X0_sum2 2 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 0 * X0 i 0 + X0 i 0 * (kerTan 3).1 i 0) =
        2 * ∑ i : Fin 8, X0 i 2 * X0 i 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [(kerTan_3_apply i).1]; ring
    rw [h', h, mul_zero]
  · have h := X0_sum2 2 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 0 * X0 i 1 + X0 i 0 * (kerTan 3).1 i 1) =
        ∑ i : Fin 8, X0 i 2 * X0 i 1 :=
      Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_3_apply i).1, (kerTan_3_apply i).2.1]; ring
    rw [h', h]
  · have h0 := X0_sum2 0 0
    have h2 := X0_sum2 2 2
    simp only [↓reduceIte] at h0 h2
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 0 * X0 i 2 + X0 i 0 * (kerTan 3).1 i 2) =
        (∑ i : Fin 8, X0 i 2 * X0 i 2) - ∑ i : Fin 8, X0 i 0 * X0 i 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_3_apply i).1, (kerTan_3_apply i).2.2]; ring
    rw [h', h2, h0, sub_self]
  · have h := X0_sum2 1 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 1 * X0 i 0 + X0 i 1 * (kerTan 3).1 i 0) =
        ∑ i : Fin 8, X0 i 1 * X0 i 2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_3_apply i).2.1, (kerTan_3_apply i).1]; ring
    rw [h', h]
  · simp [(kerTan_3_apply _).2.1]
  · have h := X0_sum2 1 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 1 * X0 i 2 + X0 i 1 * (kerTan 3).1 i 2) =
        -∑ i : Fin 8, X0 i 1 * X0 i 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_3_apply i).2.1, (kerTan_3_apply i).2.2]; ring
    rw [h', h, neg_zero]
  · have h0 := X0_sum2 0 0
    have h2 := X0_sum2 2 2
    simp only [↓reduceIte] at h0 h2
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 2 * X0 i 0 + X0 i 2 * (kerTan 3).1 i 0) =
        (∑ i : Fin 8, X0 i 2 * X0 i 2) - ∑ i : Fin 8, X0 i 0 * X0 i 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_3_apply i).2.2, (kerTan_3_apply i).1]; ring
    rw [h', h2, h0, sub_self]
  · have h := X0_sum2 0 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 2 * X0 i 1 + X0 i 2 * (kerTan 3).1 i 1) =
        -∑ i : Fin 8, X0 i 0 * X0 i 1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [(kerTan_3_apply i).2.2, (kerTan_3_apply i).2.1]; ring
    rw [h', h, neg_zero]
  · have h := X0_sum2 0 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    have h' : ∑ i : Fin 8, ((kerTan 3).1 i 2 * X0 i 2 + X0 i 2 * (kerTan 3).1 i 2) =
        (-2) * ∑ i : Fin 8, X0 i 0 * X0 i 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [(kerTan_3_apply i).2.2]; ring
    rw [h', h, mul_zero]

private lemma kerTan_0_row3 (a b d : Fin 3) : row3 a b d (kerTan 0) = 0 := by
  simp only [row3, row3LM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases d with rfl | rfl | rfl <;>
    simp [kerTan, mkTan, vAz, X0_0, X0_1, X0_2, X0_3, xyz]

private lemma kerTan_1_row3 (a b d : Fin 3) : row3 a b d (kerTan 1) = 0 := by
  simp only [row3, row3LM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin8]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases d with rfl | rfl | rfl <;>
    simp [kerTan, mkTan, vAz, X0_4, X0_5, X0_6, X0_7, xyz] <;>
    ring

private lemma kerTan_2_row3 (a b d : Fin 3) : row3 a b d (kerTan 2) = 0 := by
  have hterm (c p q : Fin 3) : ∑ i : Fin 8, (kerTan 2).1 i c * X0 i p * X0 i q = 0 := by
    rcases fin3_cases c with rfl | rfl | rfl
    · simp [(kerTan_2_apply _).1]
    · have hneg : ∑ i : Fin 8, (kerTan 2).1 i 1 * X0 i p * X0 i q =
          -∑ i : Fin 8, X0 i 2 * X0 i p * X0 i q := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [(kerTan_2_apply i).2.1]; ring
      rw [hneg, X0_sum3, neg_zero]
    · have hpos : ∑ i : Fin 8, (kerTan 2).1 i 2 * X0 i p * X0 i q =
          ∑ i : Fin 8, X0 i 1 * X0 i p * X0 i q :=
        Finset.sum_congr rfl fun i _ => by rw [(kerTan_2_apply i).2.2]
      rw [hpos, X0_sum3]
  simp only [row3, row3LM, LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit :
      (∑ i : Fin 8, ((kerTan 2).1 i a * X0 i b * X0 i d +
        X0 i a * (kerTan 2).1 i b * X0 i d + X0 i a * X0 i b * (kerTan 2).1 i d)) =
      (∑ i : Fin 8, (kerTan 2).1 i a * X0 i b * X0 i d) +
      (∑ i : Fin 8, (kerTan 2).1 i b * X0 i a * X0 i d) +
      (∑ i : Fin 8, (kerTan 2).1 i d * X0 i a * X0 i b) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hterm a b d, hterm b a d, hterm d a b]
  ring

private lemma kerTan_3_row3 (a b d : Fin 3) : row3 a b d (kerTan 3) = 0 := by
  have hterm (c p q : Fin 3) : ∑ i : Fin 8, (kerTan 3).1 i c * X0 i p * X0 i q = 0 := by
    rcases fin3_cases c with rfl | rfl | rfl
    · have hpos : ∑ i : Fin 8, (kerTan 3).1 i 0 * X0 i p * X0 i q =
          ∑ i : Fin 8, X0 i 2 * X0 i p * X0 i q :=
        Finset.sum_congr rfl fun i _ => by rw [(kerTan_3_apply i).1]
      rw [hpos, X0_sum3]
    · simp [(kerTan_3_apply _).2.1]
    · have hneg : ∑ i : Fin 8, (kerTan 3).1 i 2 * X0 i p * X0 i q =
          -∑ i : Fin 8, X0 i 0 * X0 i p * X0 i q := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [(kerTan_3_apply i).2.2]; ring
      rw [hneg, X0_sum3, neg_zero]
  simp only [row3, row3LM, LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit :
      (∑ i : Fin 8, ((kerTan 3).1 i a * X0 i b * X0 i d +
        X0 i a * (kerTan 3).1 i b * X0 i d + X0 i a * X0 i b * (kerTan 3).1 i d)) =
      (∑ i : Fin 8, (kerTan 3).1 i a * X0 i b * X0 i d) +
      (∑ i : Fin 8, (kerTan 3).1 i b * X0 i a * X0 i d) +
      (∑ i : Fin 8, (kerTan 3).1 i d * X0 i a * X0 i b) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hterm a b d, hterm b a d, hterm d a b]
  ring

private lemma kerTan_annihilates (h : (j : Fin 4) × (Fin j.val → Fin 3)) (m : Fin 4) :
    genRow (r := 3) h (kerTan m) = 0 := by
  rcases h with ⟨⟨j, hj⟩, α⟩
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl
  · rw [genRow_eq_zero ⟨0, hj⟩ rfl α]; rfl
  · rw [genRow_eq_row1 ⟨1, hj⟩ rfl α]
    rcases fin4_cases m with rfl | rfl | rfl | rfl
    · exact kerTan_0_row1 (α ⟨0, by change 0 < 1; decide⟩)
    · exact kerTan_1_row1 (α ⟨0, by change 0 < 1; decide⟩)
    · exact kerTan_2_row1 (α ⟨0, by change 0 < 1; decide⟩)
    · exact kerTan_3_row1 (α ⟨0, by change 0 < 1; decide⟩)
  · rw [genRow_eq_row2 ⟨2, hj⟩ rfl α]
    rcases fin4_cases m with rfl | rfl | rfl | rfl
    · exact kerTan_0_row2 (α ⟨0, by change 0 < 2; decide⟩) (α ⟨1, by change 1 < 2; decide⟩)
    · exact kerTan_1_row2 (α ⟨0, by change 0 < 2; decide⟩) (α ⟨1, by change 1 < 2; decide⟩)
    · exact kerTan_2_row2 (α ⟨0, by change 0 < 2; decide⟩) (α ⟨1, by change 1 < 2; decide⟩)
    · exact kerTan_3_row2 (α ⟨0, by change 0 < 2; decide⟩) (α ⟨1, by change 1 < 2; decide⟩)
  · rw [genRow_eq_row3 ⟨3, hj⟩ rfl α]
    rcases fin4_cases m with rfl | rfl | rfl | rfl
    · exact kerTan_0_row3 (α ⟨0, by change 0 < 3; decide⟩) (α ⟨1, by change 1 < 3; decide⟩) (α ⟨2, by change 2 < 3; decide⟩)
    · exact kerTan_1_row3 (α ⟨0, by change 0 < 3; decide⟩) (α ⟨1, by change 1 < 3; decide⟩) (α ⟨2, by change 2 < 3; decide⟩)
    · exact kerTan_2_row3 (α ⟨0, by change 0 < 3; decide⟩) (α ⟨1, by change 1 < 3; decide⟩) (α ⟨2, by change 2 < 3; decide⟩)
    · exact kerTan_3_row3 (α ⟨0, by change 0 < 3; decide⟩) (α ⟨1, by change 1 < 3; decide⟩) (α ⟨2, by change 2 < 3; decide⟩)

private lemma rank_3 : prismMomentRank 3 = 12 := by
  dsimp [prismMomentRank]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (genRow (r := 3)))) = 12
  rw [span_finrank_eq_eval16 (le_refl 3)]
  let W := Submodule.span ℝ (Set.range fun h => eval16 (genRow (r := 3) h))
  let S12 := Submodule.span ℝ (Set.range fun a : Fin 12 => eval16 (gVec a))
  have hsub1 : S12 ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact gVec_mem_span (le_refl 3) a (Or.inr (Or.inr rfl))
  have hlow : 12 ≤ Module.finrank ℝ W := by
    have hfin12 : Module.finrank ℝ S12 = 12 := by
      rw [finrank_span_eq_card eval16_gVec_linIndep, Fintype.card_fin]
    rw [← hfin12]
    exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hsub1)
  let K := Submodule.span ℝ (Set.range fun m : Fin 4 => tanToE16 (kerTan m))
  have hsub2 : W ≤ Kᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    dsimp only
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨m, rfl⟩
      dsimp only
      rw [real_inner_comm, show eval16 (genRow (r := 3) h) =
          eval16 (fun t : T0 => genRowLM (le_refl 3) h t.1) from by
            congr 1; ext t; exact genRow_eq_genRowLM (le_refl 3) h t,
        inner_eval16_tanToE16 (genRowLM (le_refl 3) h) (kerTan m),
        ← genRow_eq_genRowLM (le_refl 3) h (kerTan m)]
      exact kerTan_annihilates h m
    | zero => rw [inner_zero_left]
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul a u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  have hhigh : Module.finrank ℝ W ≤ 12 := by
    have hle := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hsub2)
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    have hK : Module.finrank ℝ K = 4 := by
      rw [finrank_span_eq_card kerTan_linIndep, Fintype.card_fin]
    rw [hK, finrank_euclideanSpace_fin] at hadd
    omega
  change Module.finrank ℝ W = 12
  omega

end M562Aux

theorem verifiedM562 (_hM125 : M125) : M562 :=
  ⟨M562Aux.rank_1, M562Aux.rank_2, M562Aux.rank_3⟩

end Sphere.Proofs
