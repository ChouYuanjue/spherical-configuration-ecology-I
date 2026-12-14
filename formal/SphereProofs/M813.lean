import SphereTasks.Part8AB
import SphereWork.M813.Tree

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Work.M813
open scoped RealInnerProductSpace BigOperators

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

private lemma zCoord_sq_of_unit {x y : ℝ} (h : ‖pairPoint x y‖ = 1) :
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

private noncomputable def shellEval (F : ℝ → ℝ) : List (ℝ × ℤ) → ℝ
  | [] => 0
  | (d, w) :: xs => (w : ℝ) * F d + shellEval F xs

private lemma sum_pairs_7 (f : Fin 7 → Fin 7 → ℝ) :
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

private lemma designArc_energy_eq (F : ℝ → ℝ) {v : ℝ} (hcfg : Configuration (designArc v)) :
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

private lemma shellEval_trunc (rs : List (ℝ × ℤ)) (U : ℝ) :
    shellEval (fun t => (max 0 (t - U)) ^ 2) rs = truncSumR rs U := by
  induction rs with
  | nil => simp [shellEval, truncSumR]
  | cons p xs ih =>
    rcases p with ⟨v, w⟩
    simp only [shellEval, truncSumR, ih]

private noncomputable def lowerSumR : List (ℝ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | (v, w) :: xs, U => (w : ℝ) * (max 0 (U - v)) ^ 2 + lowerSumR xs U

private lemma trunc_add_lower (v U : ℝ) :
    (max 0 (v - U)) ^ 2 + (max 0 (U - v)) ^ 2 = (v - U) ^ 2 := by
  rcases le_or_gt v U with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h.le), max_eq_left (sub_nonpos.mpr h.le)]; ring

private lemma truncSumR_add_lowerSumR (rs : List (ℝ × ℤ)) (U : ℝ) :
    truncSumR rs U + lowerSumR rs U = shellEval (fun t => (t - U) ^ 2) rs := by
  induction rs with
  | nil => simp only [truncSumR, lowerSumR, shellEval, zero_add]
  | cons p xs ih =>
    rcases p with ⟨v, w⟩
    simp only [truncSumR, lowerSumR, shellEval]
    calc (w : ℝ) * max 0 (v - U) ^ 2 + truncSumR xs U + ((w : ℝ) * max 0 (U - v) ^ 2 + lowerSumR xs U)
        = (w : ℝ) * (max 0 (v - U) ^ 2 + max 0 (U - v) ^ 2) + (truncSumR xs U + lowerSumR xs U) := by ring
      _ = (w : ℝ) * (v - U) ^ 2 + shellEval (fun t => (t - U) ^ 2) xs := by rw [trunc_add_lower, ih]

private lemma pair_sum_symm (X : Points 7) (hu : UnitPoints X) (F : ℝ → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, F ⟪X i, X j⟫) =
      7 * F 1 + 2 * ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F ⟪X i, X j⟫ := by
  have hs : ∀ i j : Fin 7, F ⟪X i, X j⟫ = F ⟪X j, X i⟫ := fun i j => by rw [real_inner_comm]
  have hd : ∀ i : Fin 7, F ⟪X i, X i⟫ = F 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hu i, one_pow]
  have hsp : ∀ i : Fin 7, (∑ j : Fin 7, F ⟪X i, X j⟫) =
      F 1 + (∑ j ∈ Finset.univ.filter (fun j => i < j), F ⟪X i, X j⟫) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X j, X i⟫) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => F ⟪X i, X j⟫) (Finset.mem_univ i), hd i]
    have hsplit : (Finset.univ.erase i : Finset (Fin 7)) =
        Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => by rcases h with h | h; exact h.ne'; exact h.ne⟩
    have hdisj2 : Disjoint (Finset.univ.filter (fun j => i < j)) (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj2]
    have hswap : ∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X i, X j⟫ =
        ∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X j, X i⟫ :=
      Finset.sum_congr rfl fun j _ => hs i j
    rw [hswap]; ring
  simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr : ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X j, X i⟫ =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F ⟪X i, X j⟫ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [htr]; norm_num; ring

private lemma design2_sqDiff_energy {X : Points 7} (hu : UnitPoints X) (hd : IsDesign2 X) (u : ℝ) :
    Energy (dot (fun t => (t - u) ^ 2)) X = 14 / 3 + 7 * u + 21 * u ^ 2 := by
  have hc : ∑ i : Fin 7, X i = 0 := hd.1
  have h1sum : ∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫ = 0 := by
    calc ∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫
        = ∑ i : Fin 7, ⟪X i, ∑ j : Fin 7, X j⟫ := by simp only [inner_sum]
      _ = ∑ i : Fin 7, ⟪X i, 0⟫ := by rw [hc]
      _ = 0 := by simp
  have h1 := pair_sum_symm X hu id
  simp only [id_eq] at h1
  rw [h1sum] at h1
  have hm1 : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), ⟪X i, X j⟫) = -7 / 2 := by linarith
  have h2sum : ∑ i : Fin 7, ∑ j : Fin 7, ⟪X i, X j⟫ ^ 2 = 49 / 3 := by
    have hin : ∀ i j : Fin 7, ⟪X i, X j⟫ ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b) := by
      intro i j
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hin]
    calc ∑ i : Fin 7, ∑ j : Fin 7, ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b)
        = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 7, X i a * X i b) * (∑ j : Fin 7, X j a * X j b) := by
          simp_rw [Fin.sum_univ_three, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (7 : ℝ) / 3 else 0) * (if a = b then (7 : ℝ) / 3 else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hab := hd.2 a b
          push_cast at hab
          rw [hab]
      _ = 49 / 3 := by simp; norm_num
  have h2 := pair_sum_symm X hu (fun t => t ^ 2)
  rw [h2sum] at h2
  have hm2 : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), ⟪X i, X j⟫ ^ 2) = 14 / 3 := by linarith
  have hcnt21 : (∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card) = 21 := by decide
  have hcnt : (∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j => i < j), u ^ 2) = 21 * u ^ 2 := by
    simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.sum_mul, ← Nat.cast_sum, hcnt21]; norm_num
  unfold Energy dot
  have hsp : ∀ i j : Fin 7, (⟪X i, X j⟫ - u) ^ 2 = ⟪X i, X j⟫ ^ 2 - 2 * u * ⟪X i, X j⟫ + u ^ 2 := fun i j => by ring
  simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hm1, hm2, hcnt]; ring

private def checkRefTail : List (IV × ℤ) → Bool
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] =>
    decide (cutExact ≤ a0.1.l ∧ cutExact ≤ a1.1.l ∧ cutExact ≤ a2.1.l ∧
            cutExact ≤ a3.1.l ∧ cutExact ≤ a4.1.l ∧ cutExact ≤ a5.1.l ∧
            cutExact ≤ a6.1.l ∧ cutExact ≤ a7.1.l ∧ cutExact ≤ a8.1.l ∧
            cutExact ≤ a9.1.l ∧ cutExact ≤ a10.1.l ∧ a11.1.h ≤ refMinZ)
  | _ => false

private lemma checkRefTail_ok : checkRefTail (shellsIV (ivC 0)) = true := by decide +kernel

private noncomputable def nthR : List (ℝ × ℤ) → ℕ → ℝ
  | [], _ => 0
  | (x, _) :: _, 0 => x
  | _ :: xs, n + 1 => nthR xs n

private lemma nthR_eq (l : List (ℝ × ℤ)) (n : ℕ) : (l[n]!).1 = nthR l n := by
  induction l generalizing n with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨x, w⟩
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma ref_tail_bounds_of_forall {as : List (IV × ℤ)} {rs : List (ℝ × ℤ)}
    (href : List.Forall₂ (fun p q => InIV p.1 q.1 ∧ p.2 = q.2) as rs)
    (htail : checkRefTail as = true) :
    ((S_val : ℝ) * (rs[11]!).1 ≤ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (rs[i]!).1) := by
  simp_rw [nthR_eq]
  rcases href with _ | ⟨h0, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h1, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h2, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h3, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h4, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h5, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h6, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h7, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h8, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h9, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h10, h⟩; · simp [checkRefTail] at htail
  rcases h with _ | ⟨h11, h⟩; · simp [checkRefTail] at htail
  cases h
  · simp only [checkRefTail, decide_eq_true_eq] at htail
    rcases htail with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    refine ⟨?_, ?_⟩
    · simp only [nthR]
      exact le_trans h11.1.2 (by exact_mod_cast c11)
    · intro i hi hne
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
      · simp only [nthR]; exact le_trans (by exact_mod_cast c0) h0.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c1) h1.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c2) h2.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c3) h3.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c4) h4.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c5) h5.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c6) h6.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c7) h7.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c8) h8.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c9) h9.1.1
      · simp only [nthR]; exact le_trans (by exact_mod_cast c10) h10.1.1
      · omega
  · simp [checkRefTail] at htail

private lemma ref_tail_bounds :
    ((S_val : ℝ) * ((shellsR 0)[11]!).1 ≤ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * ((shellsR 0)[i]!).1) :=
  ref_tail_bounds_of_forall (inIV_shells inIV_zero ref_args_ok) checkRefTail_ok

private lemma lowerSumR_of_shells (v u : ℝ)
    (hcuts : ∀ i : ℕ, i < 12 → i ≠ 11 → u ≤ ((shellsR v)[i]!).1) :
    lowerSumR (shellsR v) u = 2 * (max (0 : ℝ) (u - ((shellsR v)[11]!).1)) ^ 2 := by
  have h0 : u - ((shellsR v)[0]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 0 (by decide) (by decide))
  have h1 : u - ((shellsR v)[1]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 1 (by decide) (by decide))
  have h2 : u - ((shellsR v)[2]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 2 (by decide) (by decide))
  have h3 : u - ((shellsR v)[3]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 3 (by decide) (by decide))
  have h4 : u - ((shellsR v)[4]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 4 (by decide) (by decide))
  have h5 : u - ((shellsR v)[5]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 5 (by decide) (by decide))
  have h6 : u - ((shellsR v)[6]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 6 (by decide) (by decide))
  have h7 : u - ((shellsR v)[7]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 7 (by decide) (by decide))
  have h8 : u - ((shellsR v)[8]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 8 (by decide) (by decide))
  have h9 : u - ((shellsR v)[9]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 9 (by decide) (by decide))
  have h10 : u - ((shellsR v)[10]!).1 ≤ 0 := sub_nonpos.mpr (hcuts 10 (by decide) (by decide))
  simp_rw [nthR_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  dsimp only [shellsR, nthR] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  simp only [lowerSumR, max_eq_left h0, max_eq_left h1, max_eq_left h2, max_eq_left h3,
    max_eq_left h4, max_eq_left h5, max_eq_left h6, max_eq_left h7, max_eq_left h8,
    max_eq_left h9, max_eq_left h10]
  ring

theorem verifiedM813 : M811 → M813 := by
  intro hM811 v hv u
  have harc0 : arcRange 0 := ⟨le_rfl, div_nonneg zero_le_one (Real.sqrt_nonneg 3)⟩
  have harcv : arcRange v := ⟨le_trans (by norm_num) hv.1, hv.2⟩
  have h0cfg := (hM811.2.1 0 harc0).1
  have h0des := (hM811.2.1 0 harc0).2
  have hvcfg := (hM811.2.1 v harcv).1
  have hvdes := (hM811.2.1 v harcv).2
  have heq0 : truncSq (designArc 0) u = truncSumR (shellsR 0) u := by
    unfold truncSq
    rw [designArc_energy_eq (fun t => (max 0 (t - u)) ^ 2) h0cfg, shellEval_trunc]
  have heqv : truncSq (designArc v) u = truncSumR (shellsR v) u := by
    unfold truncSq
    rw [designArc_energy_eq (fun t => (max 0 (t - u)) ^ 2) hvcfg, shellEval_trunc]
  rw [heq0, heqv]
  have hm := m813_tree_sound hv
  rcases le_or_gt (cutExact : ℝ) ((S_val : ℝ) * u) with hu | hu
  · exact hm.2.2 u hu
  · have hS := S_posR
    have hs0 : shellEval (fun t => (t - u) ^ 2) (shellsR 0) = 14 / 3 + 7 * u + 21 * u ^ 2 := by
      rw [← designArc_energy_eq _ h0cfg]; exact design2_sqDiff_energy h0cfg.2 h0des u
    have hsv : shellEval (fun t => (t - u) ^ 2) (shellsR v) = 14 / 3 + 7 * u + 21 * u ^ 2 := by
      rw [← designArc_energy_eq _ hvcfg]; exact design2_sqDiff_energy hvcfg.2 hvdes u
    have hsum0 := truncSumR_add_lowerSumR (shellsR 0) u
    have hsumv := truncSumR_add_lowerSumR (shellsR v) u
    rw [hs0] at hsum0
    rw [hsv] at hsumv
    have hcuts0 : ∀ i : ℕ, i < 12 → i ≠ 11 → u ≤ ((shellsR 0)[i]!).1 := fun i hi hne => by
      have hi' := ref_tail_bounds.2 i hi hne
      nlinarith
    have hcutsv : ∀ i : ℕ, i < 12 → i ≠ 11 → u ≤ ((shellsR v)[i]!).1 := fun i hi hne => by
      have hi' := hm.2.1 i hi hne
      nlinarith
    have hlow0 := lowerSumR_of_shells 0 u hcuts0
    have hlowv := lowerSumR_of_shells v u hcutsv
    have hd11 : ((shellsR 0)[11]!).1 ≤ ((shellsR v)[11]!).1 := by
      have h0le := ref_tail_bounds.1
      have hvge := hm.1
      nlinarith
    have hmx : max (0 : ℝ) (u - ((shellsR v)[11]!).1) ≤ max (0 : ℝ) (u - ((shellsR 0)[11]!).1) :=
      max_le_max le_rfl (by linarith)
    have hsq : max (0 : ℝ) (u - ((shellsR v)[11]!).1) ^ 2 ≤ max (0 : ℝ) (u - ((shellsR 0)[11]!).1) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmx 2
    norm_num at hlow0 hlowv
    rw [show (shellsR 0)[11]! = (shellsR 0)[11]?.getD default from rfl,
        show (shellsR v)[11]! = (shellsR v)[11]?.getD default from rfl] at hsq
    linarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)]

end Sphere.Proofs
