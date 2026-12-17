import SphereTasks.Part8AB

/- Finite shell bookkeeping adapted from this repository's M812 Core and proof
   (CC BY-NC 4.0); the shell formula is independent of the M812 theorem. -/
noncomputable section
namespace Sphere.Work.M814
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
noncomputable def pCoords (v : ℝ) (j : ℕ) : ℝ × ℝ :=
  let a := Real.pi + 2 * Real.arctan v + (j : ℝ) * (2 * Real.pi / 3)
  ((-1 + Real.sqrt 14 * Real.cos a) / 6, Real.sqrt 7 * Real.sin a / 3)

noncomputable def zCoord (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - p.1 * p.1 - p.2 * p.2)

noncomputable def shellsR (v : ℝ) : List (ℝ × ℤ) :=
  let (x0, y0) := pCoords v 0
  let (x1, y1) := pCoords v 1
  let (x2, y2) := pCoords v 2
  let z0 := zCoord (x0, y0)
  let z1 := zCoord (x1, y1)
  let z2 := zCoord (x2, y2)
  let d0 := 2 * (x0 * x0 + y0 * y0) - 1
  let d1 := 2 * (x1 * x1 + y1 * y1) - 1
  let d2 := 2 * (x2 * x2 + y2 * y2) - 1
  let a10 := x1 * x0 + y1 * y0; let b10 := z1 * z0
  let a20 := x2 * x0 + y2 * y0; let b20 := z2 * z0
  let a21 := x2 * x1 + y2 * y1; let b21 := z2 * z1
  [(x0, 2), (d0, 1), (x1, 2), (d1, 1), (x2, 2), (d2, 1),
   (a10 + b10, 2), (a10 - b10, 2),
   (a20 + b20, 2), (a20 - b20, 2),
   (a21 + b21, 2), (a21 - b21, 2)]

private lemma inner_xyz (x1 y1 z1 x2 y2 z2 : ℝ) :
    ⟪xyz x1 y1 z1, xyz x2 y2 z2⟫ = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp only [xyz, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change x2 * x1 + y2 * y1 + z2 * z1 = x1 * x2 + y1 * y2 + z1 * z2
  ring

private lemma refl_mirrorNormal (x y z : ℝ) :
    reflection mirrorNormal (xyz x y z) = xyz x y (-z) := by
  ext i
  have him : ⟪xyz x y z, mirrorNormal⟫ = z := by
    rw [mirrorNormal, inner_xyz]; ring
  simp only [reflection, him, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mirrorNormal]
  fin_cases i
  · simp [xyz]
  · simp [xyz]
  · simp [xyz]; ring

lemma zCoord_sq_of_unit {x y : ℝ} (h : ‖pairPoint x y‖ = 1) :
    zCoord (x, y) ^ 2 = 1 - x * x - y * y := by
  have h1 : ⟪pairPoint x y, pairPoint x y⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, h, one_pow]
  rw [pairPoint, inner_xyz] at h1
  have hnn : 0 ≤ 1 - x ^ 2 - y ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hz : Real.sqrt (1 - x ^ 2 - y ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
    rw [hz] at h1
    linarith
  have heq : zCoord (x, y) = Real.sqrt (1 - x ^ 2 - y ^ 2) := by
    unfold zCoord; congr 1; ring
  rw [heq, Real.sq_sqrt hnn]; ring

noncomputable def shellEval (F : ℝ → ℝ) : List (ℝ × ℤ) → ℝ
  | [] => 0
  | (d, w) :: xs => (w : ℝ) * F d + shellEval F xs

lemma sum_pairs_7 (f : Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 +
      f 2 3 + f 2 4 + f 2 5 + f 2 6 +
      f 3 4 + f 3 5 + f 3 6 +
      f 4 5 + f 4 6 + f 5 6 := by
  simp only [Fin.sum_univ_seven, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl]
  norm_num; ring

lemma designArc_energy_eq (F : ℝ → ℝ) {v : ℝ} (hcfg : Configuration (designArc v)) :
    Energy (dot F) (designArc v) = shellEval F (shellsR v) := by
  have hu := hcfg.2
  have h01 : ‖pairPoint (pCoords v 0).1 (pCoords v 0).2‖ = 1 := by simpa [designArc, pCoords] using hu 1
  have h02 : ‖pairPoint (pCoords v 1).1 (pCoords v 1).2‖ = 1 := by simpa [designArc, pCoords] using hu 3
  have h03 : ‖pairPoint (pCoords v 2).1 (pCoords v 2).2‖ = 1 := by simpa [designArc, pCoords] using hu 5
  have hz0 := zCoord_sq_of_unit h01
  have hz1 := zCoord_sq_of_unit h02
  have hz2 := zCoord_sq_of_unit h03
  set x0 := (pCoords v 0).1; set y0 := (pCoords v 0).2; set z0 := zCoord (x0, y0)
  set x1 := (pCoords v 1).1; set y1 := (pCoords v 1).2; set z1 := zCoord (x1, y1)
  set x2 := (pCoords v 2).1; set y2 := (pCoords v 2).2; set z2 := zCoord (x2, y2)
  have hp0 : designArc v 1 = xyz x0 y0 z0 := by simp [designArc, pairPoint, z0, x0, y0, zCoord, pCoords, sq]
  have hb0 : designArc v 2 = xyz x0 y0 (-z0) := by change reflection mirrorNormal (designArc v 1) = _; rw [hp0, refl_mirrorNormal]
  have hp1 : designArc v 3 = xyz x1 y1 z1 := by simp [designArc, pairPoint, z1, x1, y1, zCoord, pCoords, sq]
  have hb1 : designArc v 4 = xyz x1 y1 (-z1) := by change reflection mirrorNormal (designArc v 3) = _; rw [hp1, refl_mirrorNormal]
  have hp2 : designArc v 5 = xyz x2 y2 z2 := by simp [designArc, pairPoint, z2, x2, y2, zCoord, pCoords, sq]
  have hb2 : designArc v 6 = xyz x2 y2 (-z2) := by change reflection mirrorNormal (designArc v 5) = _; rw [hp2, refl_mirrorNormal]
  have ha0 : designArc v 0 = xyz 1 0 0 := by simp [designArc]
  have hsr : shellsR v =
      [(x0, 2), (2 * (x0 * x0 + y0 * y0) - 1, 1),
       (x1, 2), (2 * (x1 * x1 + y1 * y1) - 1, 1),
       (x2, 2), (2 * (x2 * x2 + y2 * y2) - 1, 1),
       (x1 * x0 + y1 * y0 + z1 * z0, 2), (x1 * x0 + y1 * y0 - z1 * z0, 2),
       (x2 * x0 + y2 * y0 + z2 * z0, 2), (x2 * x0 + y2 * y0 - z2 * z0, 2),
       (x2 * x1 + y2 * y1 + z2 * z1, 2), (x2 * x1 + y2 * y1 - z2 * z1, 2)] := rfl
  rw [hsr]
  simp only [shellEval]
  unfold Energy dot
  rw [sum_pairs_7]
  rw [ha0, hp0, hb0, hp1, hb1, hp2, hb2]
  simp only [inner_xyz]
  have e0 : 1 * x0 + 0 * y0 + 0 * z0 = x0 := by ring
  have e0b : 1 * x0 + 0 * y0 + 0 * (-z0) = x0 := by ring
  have e1 : 1 * x1 + 0 * y1 + 0 * z1 = x1 := by ring
  have e1b : 1 * x1 + 0 * y1 + 0 * (-z1) = x1 := by ring
  have e2 : 1 * x2 + 0 * y2 + 0 * z2 = x2 := by ring
  have e2b : 1 * x2 + 0 * y2 + 0 * (-z2) = x2 := by ring
  have ed0 : x0 * x0 + y0 * y0 + z0 * (-z0) = 2 * (x0 * x0 + y0 * y0) - 1 := by nlinarith [hz0]
  have ed1 : x1 * x1 + y1 * y1 + z1 * (-z1) = 2 * (x1 * x1 + y1 * y1) - 1 := by nlinarith [hz1]
  have ed2 : x2 * x2 + y2 * y2 + z2 * (-z2) = 2 * (x2 * x2 + y2 * y2) - 1 := by nlinarith [hz2]
  have e10a : x0 * x1 + y0 * y1 + z0 * z1 = x1 * x0 + y1 * y0 + z1 * z0 := by ring
  have e10b : x0 * x1 + y0 * y1 + z0 * (-z1) = x1 * x0 + y1 * y0 - z1 * z0 := by ring
  have e10c : x0 * x1 + y0 * y1 + (-z0) * z1 = x1 * x0 + y1 * y0 - z1 * z0 := by ring
  have e10d : x0 * x1 + y0 * y1 + (-z0) * (-z1) = x1 * x0 + y1 * y0 + z1 * z0 := by ring
  have e20a : x0 * x2 + y0 * y2 + z0 * z2 = x2 * x0 + y2 * y0 + z2 * z0 := by ring
  have e20b : x0 * x2 + y0 * y2 + z0 * (-z2) = x2 * x0 + y2 * y0 - z2 * z0 := by ring
  have e20c : x0 * x2 + y0 * y2 + (-z0) * z2 = x2 * x0 + y2 * y0 - z2 * z0 := by ring
  have e20d : x0 * x2 + y0 * y2 + (-z0) * (-z2) = x2 * x0 + y2 * y0 + z2 * z0 := by ring
  have e21a : x1 * x2 + y1 * y2 + z1 * z2 = x2 * x1 + y2 * y1 + z2 * z1 := by ring
  have e21b : x1 * x2 + y1 * y2 + z1 * (-z2) = x2 * x1 + y2 * y1 - z2 * z1 := by ring
  have e21c : x1 * x2 + y1 * y2 + (-z1) * z2 = x2 * x1 + y2 * y1 - z2 * z1 := by ring
  have e21d : x1 * x2 + y1 * y2 + (-z1) * (-z2) = x2 * x1 + y2 * y1 + z2 * z1 := by ring
  rw [e0, e0b, e1, e1b, e2, e2b, ed0, ed1, ed2, e10a, e10b, e10c, e10d, e20a, e20b, e20c, e20d, e21a, e21b, e21c, e21d]
  ring


end Sphere.Work.M814
