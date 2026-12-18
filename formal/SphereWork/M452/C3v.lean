import SphereTasks.Part4
import SphereWork.M452.Geometry

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M452Aux

open Sphere.Tasks

/-- The standard two-ring seven point configuration with the lower ring at height `-B`
and phase `π/3`. -/
def triS (a B : ℝ) : Points 7 := triangles7 a (-B) (Real.pi / 3)

noncomputable def upVal (a : ℝ) : ℝ := (3 * a ^ 2 - 1) / 2
noncomputable def downVal (B : ℝ) : ℝ := (3 * B ^ 2 - 1) / 2
noncomputable def crossC0 (a B : ℝ) : ℝ :=
  -a * B + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - B ^ 2) / 2
noncomputable def crossC1 (a B : ℝ) : ℝ :=
  -a * B - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - B ^ 2)

lemma north_inner_polar (z c : ℝ) : ⟪xyz 0 0 1, polar z c⟫ = z := by
  simp [polar, inner_xyz]

lemma triS_0 (a B : ℝ) : triS a B 0 = xyz 0 0 1 := by
  simp [triS, triangles7]

lemma triS_1 (a B : ℝ) : triS a B 1 = polar a 0 := by
  simp [triS, triangles7]

lemma triS_2 (a B : ℝ) : triS a B 2 = polar a (2 * Real.pi / 3) := by
  simp [triS, triangles7]
  ring_nf

lemma triS_3 (a B : ℝ) : triS a B 3 = polar a (4 * Real.pi / 3) := by
  simp [triS, triangles7]
  ring_nf

lemma triS_4 (a B : ℝ) : triS a B 4 = polar (-B) (Real.pi / 3) := by
  simp [triS, triangles7]

lemma triS_5 (a B : ℝ) : triS a B 5 = polar (-B) Real.pi := by
  simp [triS, triangles7]
  ring_nf

lemma triS_6 (a B : ℝ) : triS a B 6 = polar (-B) (5 * Real.pi / 3) := by
  simp [triS, triangles7]
  ring_nf

/-- The rectangle of parameters used in the M452 conclusion. -/
def rectAB (a B : ℝ) : Prop :=
  0.21 < a ∧ a < 0.31 ∧ 0.58 < B ∧ B < 0.69

lemma rectAB_abs {a B : ℝ} (h : rectAB a B) : |a| < 1 ∧ |B| < 1 := by
  rcases h with ⟨ha0,ha1,hB0,hB1⟩
  constructor
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

lemma rectAB_a_pos {a B : ℝ} (h : rectAB a B) : 0 < a := by linarith [h.1]
lemma rectAB_B_pos {a B : ℝ} (h : rectAB a B) : 0 < B := by linarith [h.2.2.1]
lemma rectAB_a_le {a B : ℝ} (h : rectAB a B) : a ^ 2 ≤ 1 := by
  have := h.1; have := h.2.1; nlinarith
lemma rectAB_B_le {a B : ℝ} (h : rectAB a B) : B ^ 2 ≤ 1 := by
  have := h.2.2.1; have := h.2.2.2; nlinarith

lemma crossC1_lt_negB {a B : ℝ} (h : rectAB a B) : crossC1 a B < -B := by
  rcases h with ⟨ha0,ha1,hB0,hB1⟩
  dsimp [crossC1]
  have hr : (0.9 : ℝ) < Real.sqrt (1 - a ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hs : (0.7 : ℝ) < Real.sqrt (1 - B ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hprod : (0.63 : ℝ) <
      Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - B ^ 2) := by
    nlinarith [mul_pos (by linarith : 0 < Real.sqrt (1 - a ^ 2) - 0.9)
      (by linarith : 0 < Real.sqrt (1 - B ^ 2) - 0.7)]
  nlinarith

lemma crossC1_lt_a {a B : ℝ} (h : rectAB a B) : crossC1 a B < a := by
  have h1 := crossC1_lt_negB h
  have h2 : -B < 0 := by linarith [h.2.2.1]
  have h3 : 0 < a := rectAB_a_pos h
  linarith

lemma crossC1_ne_one {a B : ℝ} (h : rectAB a B) : crossC1 a B ≠ 1 := by
  have := crossC1_lt_negB h
  have : -B < 1 := by linarith [h.2.2.1]
  linarith

lemma triS_norm {a B : ℝ} (h : rectAB a B) (i : Fin 7) : ‖triS a B i‖ = 1 := by
  obtain ⟨ha, hB⟩ := rectAB_abs h
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_lt.mp ha]
  have hB2 : B ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hB]
  have hnegB2 : (-B) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hB]
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triS_0]; exact xyz_north_norm
  · rw [triS_1]; exact polar_norm ha2
  · rw [triS_2]; exact polar_norm ha2
  · rw [triS_3]; exact polar_norm ha2
  · rw [triS_4]; exact polar_norm hnegB2
  · rw [triS_5]; exact polar_norm hnegB2
  · rw [triS_6]; exact polar_norm hnegB2

/-- Pole inner products: positive height `a` on the upper ring, `-B` on the lower ring. -/
lemma triS_inner_pole {a B : ℝ} (i : Fin 7) :
    ⟪triS a B 0, triS a B i⟫ =
      if i = 0 then 1 else if i = 1 ∨ i = 2 ∨ i = 3 then a else -B := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [triS_0, triS_1, triS_2, triS_3, triS_4, triS_5, triS_6,
      north_inner_polar, xyz_north_norm]

/-- The special minimal cross inner product never occurs from the pole. -/
lemma triS_pole_tF {a B : ℝ} (h : rectAB a B) (k : Fin 7) :
    ⟪triS a B 0, triS a B k⟫ ≠ crossC1 a B := by
  rw [triS_inner_pole]
  split_ifs with h0 hup
  · exact (crossC1_ne_one h).symm
  · exact (crossC1_lt_a h).ne.symm
  · exact (crossC1_lt_negB h).ne.symm

/-- Every non-pole point has a partner with the special inner product `crossC1`. -/
lemma inner_cross_tF_15 (a B : ℝ) :
    ⟪triS a B 1, triS a B 5⟫ = crossC1 a B := by
  rw [triS_1, triS_5, polar_inner]
  simp only [crossC1, neg_sq]
  have h : Real.cos (0 - Real.pi) = -1 := by simp
  rw [h]
  ring

lemma inner_cross_tF_26 (a B : ℝ) :
    ⟪triS a B 2, triS a B 6⟫ = crossC1 a B := by
  rw [triS_2, triS_6, polar_inner]
  simp only [crossC1, neg_sq]
  have h : Real.cos (2 * Real.pi / 3 - 5 * Real.pi / 3) = -1 := by
    have he : 2 * Real.pi / 3 - 5 * Real.pi / 3 = -Real.pi := by ring
    rw [he, Real.cos_neg, Real.cos_pi]
  rw [h]
  ring

lemma inner_cross_tF_34 (a B : ℝ) :
    ⟪triS a B 3, triS a B 4⟫ = crossC1 a B := by
  rw [triS_3, triS_4, polar_inner]
  simp only [crossC1, neg_sq]
  have h : Real.cos (4 * Real.pi / 3 - Real.pi / 3) = -1 := by
    have he : 4 * Real.pi / 3 - Real.pi / 3 = Real.pi := by ring
    rw [he, Real.cos_pi]
  rw [h]
  ring

/-- Every non-pole point has a partner with the special inner product `crossC1`. -/
lemma triS_nonpole_tF {a B : ℝ} (i : Fin 7) (hi : i ≠ 0) :
    ∃ j : Fin 7, ⟪triS a B i, triS a B j⟫ = crossC1 a B := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · exact ⟨5, inner_cross_tF_15 a B⟩
  · exact ⟨6, inner_cross_tF_26 a B⟩
  · exact ⟨4, inner_cross_tF_34 a B⟩
  · exact ⟨3, by rw [real_inner_comm]; exact inner_cross_tF_34 a B⟩
  · exact ⟨1, by rw [real_inner_comm]; exact inner_cross_tF_15 a B⟩
  · exact ⟨2, by rw [real_inner_comm]; exact inner_cross_tF_26 a B⟩



private def rotPerm : Fin 7 → Fin 7 := ![0, 2, 3, 1, 5, 6, 4]
private def refPerm : Fin 7 → Fin 7 := ![0, 1, 3, 2, 6, 5, 4]

private lemma triS_rot (a B : ℝ) (i : Fin 7) :
    turn (2 * Real.pi / 3) 1 1 (triS a B i) = triS a B (rotPerm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triS_0, turn_xyz_north, ← triS_0]; refine congrArg (triS a B) ?_; decide
  · rw [triS_1, turn_polar_pos, zero_add, ← triS_2]; refine congrArg (triS a B) ?_; decide
  · rw [triS_2, turn_polar_pos, show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring,
      ← triS_3]; refine congrArg (triS a B) ?_; decide
  · rw [triS_3, turn_polar_pos, show 4 * Real.pi / 3 + 2 * Real.pi / 3 = 0 + 2 * Real.pi by ring,
      polar_add_two_pi, ← triS_1]; refine congrArg (triS a B) ?_; decide
  · rw [triS_4, turn_polar_pos, show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      ← triS_5]; refine congrArg (triS a B) ?_; decide
  · rw [triS_5, turn_polar_pos, show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring,
      ← triS_6]; refine congrArg (triS a B) ?_; decide
  · rw [triS_6, turn_polar_pos,
      show 5 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + 2 * Real.pi by ring,
      polar_add_two_pi, ← triS_4]; refine congrArg (triS a B) ?_; decide

private lemma triS_ref (a B : ℝ) (i : Fin 7) :
    turn 0 (-1) 1 (triS a B i) = triS a B (refPerm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triS_0, turn_xyz_north, ← triS_0]; refine congrArg (triS a B) ?_; decide
  · rw [triS_1, turn_polar_neg, sub_zero, ← triS_1]; refine congrArg (triS a B) ?_; decide
  · rw [triS_2, turn_polar_neg, show 0 - 2 * Real.pi / 3 = 4 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← triS_3]; refine congrArg (triS a B) ?_; decide
  · rw [triS_3, turn_polar_neg, show 0 - 4 * Real.pi / 3 = 2 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← triS_2]; refine congrArg (triS a B) ?_; decide
  · rw [triS_4, turn_polar_neg, show 0 - Real.pi / 3 = 5 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← triS_6]; refine congrArg (triS a B) ?_; decide
  · rw [triS_5, turn_polar_neg, show 0 - Real.pi = Real.pi - 2 * Real.pi by ring,
      polar_sub_two_pi, ← triS_5]; refine congrArg (triS a B) ?_; decide
  · rw [triS_6, turn_polar_neg, show 0 - 5 * Real.pi / 3 = Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← triS_4]; refine congrArg (triS a B) ?_; decide

private def c3vPerm (j : Fin 3) (pos : Bool) : Fin 7 → Fin 7 :=
  let r := match j with
    | 0 => id
    | 1 => rotPerm
    | 2 => rotPerm ∘ rotPerm
  if pos then r else r ∘ refPerm

private lemma turn_C3v_pos (a B : ℝ) (j : Fin 3) (i : Fin 7) :
    turn ((j.val : ℝ) * (2 * Real.pi / 3)) 1 1 (triS a B i) = triS a B (c3vPerm j true i) := by
  rcases fin3_cases j with rfl | rfl | rfl
  · simp [c3vPerm, turn_zero_pos]
  · rw [show ((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by norm_num,
      triS_rot]
    rfl
  · rw [show ((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3) =
        2 * Real.pi / 3 + 2 * Real.pi / 3 by norm_num; ring,
      turn_add_pos, triS_rot, triS_rot]
    rfl

private lemma turn_C3v_neg (a B : ℝ) (j : Fin 3) (i : Fin 7) :
    turn ((j.val : ℝ) * (2 * Real.pi / 3)) (-1) 1 (triS a B i) =
      triS a B (c3vPerm j false i) := by
  rw [turn_neg_comp, triS_ref]
  rcases fin3_cases j with rfl | rfl | rfl
  · simp [c3vPerm, turn_zero_pos]
  · rw [show ((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by norm_num,
      triS_rot]
    rfl
  · rw [show ((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3) =
        2 * Real.pi / 3 + 2 * Real.pi / 3 by norm_num; ring,
      turn_add_pos, triS_rot, triS_rot]
    rfl

private lemma C3v_preserves (a B : ℝ) (j : Fin 3) (s : ℝ) (hs : Sign s) :
    Preserves (triS a B) (turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1) := by
  let U := turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs
  have hU : (U : E → E) = turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 := rfl
  rw [← hU]
  have hsub : (U : E → E) '' Set.range (triS a B) ⊆ Set.range (triS a B) := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hU]
    rcases hs with rfl | rfl
    · rw [turn_C3v_pos]; exact ⟨_, rfl⟩
    · rw [turn_C3v_neg]; exact ⟨_, rfl⟩
  have hge : (Set.range (triS a B)).ncard ≤
      ((U : E → E) '' Set.range (triS a B)).ncard := by
    rw [Set.ncard_image_of_injective _ U.injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range _)


lemma fullGroup_triS {a B : ℝ} (h : rectAB a B) (hconf : Configuration (triS a B)) :
    FullGroup (triS a B) = C3v := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    have hU0 : U (triS a B 0) = triS a B 0 := by
      have hmem : U (triS a B 0) ∈ Set.range (triS a B) := by
        rw [← hpres]; exact ⟨triS a B 0, ⟨0, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      by_contra hne0
      have hi0 : i ≠ 0 := fun h0 => hne0 (hi.symm.trans (congrArg (triS a B) h0))
      obtain ⟨j, hj⟩ := triS_nonpole_tF i hi0
      have hj_mem : triS a B j ∈ U '' Set.range (triS a B) := by
        rw [hpres]; exact ⟨j, rfl⟩
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hj_mem
      have heq : ⟪triS a B 0, triS a B k⟫ = crossC1 a B := by
        calc
          ⟪triS a B 0, triS a B k⟫ = ⟪U (triS a B 0), U (triS a B k)⟫ :=
            (U.inner_map_map _ _).symm
          _ = ⟪triS a B i, triS a B j⟫ := by rw [hi, hk]
          _ = crossC1 a B := hj
      exact triS_pole_tF h k heq
    have hupper (k : Fin 7) (hk : k = 1 ∨ k = 2) :
        U (triS a B k) = triS a B 1 ∨ U (triS a B k) = triS a B 2 ∨
          U (triS a B k) = triS a B 3 := by
      have hmem : U (triS a B k) ∈ Set.range (triS a B) := by
        rw [← hpres]; exact ⟨triS a B k, ⟨k, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      have h0i : ⟪triS a B 0, triS a B i⟫ = a := by
        calc
          ⟪triS a B 0, triS a B i⟫ = ⟪U (triS a B 0), U (triS a B k)⟫ := by
            rw [hU0, hi]
          _ = ⟪triS a B 0, triS a B k⟫ := U.inner_map_map _ _
          _ = a := by
            rcases hk with rfl | rfl
            · rw [triS_inner_pole]; simp
            · rw [triS_inner_pole]; simp
      have hi_upper : i = 1 ∨ i = 2 ∨ i = 3 := by
        rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [triS_inner_pole] at h0i
          simp at h0i
          linarith [h.2.1]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exfalso
          rw [triS_inner_pole] at h0i
          simp at h0i
          linarith [rectAB_a_pos h, rectAB_B_pos h]
        · exfalso
          rw [triS_inner_pole] at h0i
          simp at h0i
          linarith [rectAB_a_pos h, rectAB_B_pos h]
        · exfalso
          rw [triS_inner_pole] at h0i
          simp at h0i
          linarith [rectAB_a_pos h, rectAB_B_pos h]
      rcases hi_upper with rfl | rfl | rfl
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)
    have hU1 := hupper 1 (Or.inl rfl)
    have hU2 := hupper 2 (Or.inr rfl)
    have hU12 : U (triS a B 1) ≠ U (triS a B 2) := fun he =>
      absurd (hconf.1 (U.injective he)) (by decide : (1 : Fin 7) ≠ 2)
    have hmatch (j : Fin 3) (s : ℝ) (hs : Sign s)
        (h1 : turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 (triS a B 1) =
          U (triS a B 1))
        (h2 : turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 (triS a B 2) =
          U (triS a B 2)) :
        (U : E → E) ∈ C3v := by
      let V := turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs
      have hV0 : V (triS a B 0) = U (triS a B 0) := by
        change turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 (triS a B 0) =
          U (triS a B 0)
        rw [triS_0, turn_xyz_north, ← triS_0, hU0]
      have hV1 : V (triS a B 1) = U (triS a B 1) := h1
      have hV2 : V (triS a B 2) = U (triS a B 2) := h2
      let r := Real.sqrt (1 - a ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [h.1, h.2.1])
      let s3 := Real.sin (2 * Real.pi / 3)
      have hs3_sq : s3 ^ 2 = 3 / 4 := by
        have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 3)
        rw [cos_two_pi_div_three] at hcs
        dsimp [s3]
        linarith
      have hs3_ne : s3 ≠ 0 := by intro hh; rw [hh] at hs3_sq; norm_num at hs3_sq
      have he001 : xyz 0 0 1 = triS a B 0 := (triS_0 a B).symm
      have he100 : xyz 1 0 0 = r⁻¹ • (triS a B 1 - a • triS a B 0) := by
        rw [triS_1, triS_0]
        ext k
        fin_cases k <;> simp [polar, xyz, r, hr_pos.ne']
      have he010 :
          xyz 0 1 0 = (r * s3)⁻¹ •
            (triS a B 2 - a • triS a B 0 + (1 / 2 : ℝ) • (triS a B 1 - a • triS a B 0)) := by
        rw [triS_2, triS_1, triS_0]
        ext k
        rcases fin3_cases k with rfl | rfl | rfl
        · simp [polar, xyz, cos_two_pi_div_three]; ring
        · simp [polar, xyz]
          dsimp [r, s3]
          field_simp [show Real.sqrt (1 - a ^ 2) ≠ 0 from hr_pos.ne',
            show Real.sin (2 * Real.pi / 3) ≠ 0 from hs3_ne]
        · simp [polar, xyz]
      have hVe001 : V (xyz 0 0 1) = U (xyz 0 0 1) := by rw [he001, hV0]
      have hVe100 : V (xyz 1 0 0) = U (xyz 1 0 0) := by
        rw [he100, map_smul, map_sub, map_smul, map_smul, map_sub, map_smul,
          hV1, hV0]
      have hVe010 : V (xyz 0 1 0) = U (xyz 0 1 0) := by
        rw [he010, map_smul, map_add, map_sub, map_smul, map_smul, map_sub, map_smul,
          map_smul, map_add, map_sub, map_smul, map_smul, map_sub, map_smul,
          hV2, hV0, hV1]
      have hUV : (U : E → E) = (V : E → E) := by
        ext p k
        have hp : p = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
          ext m
          fin_cases m <;> simp [xyz]
        have hVp : V p = U p := by
          conv_lhs => rw [hp]
          conv_rhs => rw [hp]
          simp only [map_add, map_smul, hVe100, hVe010, hVe001]
        rw [hVp]
      rw [hUV]
      exact ⟨j, s, hs, rfl⟩
    rcases hU1 with h1 | h1 | h1 <;> rcases hU2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hU12
    · exact hmatch 0 1 (Or.inl rfl)
        (by rw [turn_C3v_pos, show c3vPerm 0 true 1 = 1 by decide]; exact h1.symm)
        (by rw [turn_C3v_pos, show c3vPerm 0 true 2 = 2 by decide]; exact h2.symm)
    · exact hmatch 0 (-1) (Or.inr rfl)
        (by rw [turn_C3v_neg, show c3vPerm 0 false 1 = 1 by decide]; exact h1.symm)
        (by rw [turn_C3v_neg, show c3vPerm 0 false 2 = 3 by decide]; exact h2.symm)
    · exact hmatch 1 (-1) (Or.inr rfl)
        (by rw [turn_C3v_neg, show c3vPerm 1 false 1 = 2 by decide]; exact h1.symm)
        (by rw [turn_C3v_neg, show c3vPerm 1 false 2 = 1 by decide]; exact h2.symm)
    · exact absurd (h1.trans h2.symm) hU12
    · exact hmatch 1 1 (Or.inl rfl)
        (by rw [turn_C3v_pos, show c3vPerm 1 true 1 = 2 by decide]; exact h1.symm)
        (by rw [turn_C3v_pos, show c3vPerm 1 true 2 = 3 by decide]; exact h2.symm)
    · exact hmatch 2 1 (Or.inl rfl)
        (by rw [turn_C3v_pos, show c3vPerm 2 true 1 = 3 by decide]; exact h1.symm)
        (by rw [turn_C3v_pos, show c3vPerm 2 true 2 = 1 by decide]; exact h2.symm)
    · exact hmatch 2 (-1) (Or.inr rfl)
        (by rw [turn_C3v_neg, show c3vPerm 2 false 1 = 3 by decide]; exact h1.symm)
        (by rw [turn_C3v_neg, show c3vPerm 2 false 2 = 2 by decide]; exact h2.symm)
    · exact absurd (h1.trans h2.symm) hU12
  · rintro ⟨j, s, hs, rfl⟩
    exact ⟨⟨turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs, rfl⟩,
      C3v_preserves a B j s hs⟩

private lemma orbit_triS_0 (a B : ℝ) :
    orbit C3v (triS a B 0) = {triS a B 0} := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rw [triS_0, turn_xyz_north]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
      by simp [turn_zero_pos]⟩

private lemma orbit_triS_1 (a B : ℝ) :
    orbit C3v (triS a B 1) = {triS a B 1, triS a B 2, triS a B 3} := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · rw [turn_C3v_pos]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm]
    · rw [turn_C3v_neg]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm, refPerm]
  · rintro (rfl | rfl | rfl)
    · exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos, show c3vPerm 0 true 1 = 1 by decide]⟩
    · exact ⟨turn ((1 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨1, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos, show c3vPerm 1 true 1 = 2 by decide]⟩
    · exact ⟨turn ((2 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨2, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos, show c3vPerm 2 true 1 = 3 by decide]⟩

private lemma orbit_triS_4 (a B : ℝ) :
    orbit C3v (triS a B 4) = {triS a B 4, triS a B 5, triS a B 6} := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · rw [turn_C3v_pos]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm]
    · rw [turn_C3v_neg]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm, refPerm]
  · rintro (rfl | rfl | rfl)
    · exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos, show c3vPerm 0 true 4 = 4 by decide]⟩
    · exact ⟨turn ((1 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨1, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos, show c3vPerm 1 true 4 = 5 by decide]⟩
    · exact ⟨turn ((2 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨2, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos, show c3vPerm 2 true 4 = 6 by decide]⟩

set_option maxHeartbeats 1000000 in
/-- The canonical south-ring configuration has exact type `C3v` with orbit sizes `[1,3,3]`. -/
lemma hasType_triS {a B : ℝ} (h : rectAB a B) (hconf : Configuration (triS a B)) :
    HasType (triS a B) C3v [1, 3, 3] := by
  constructor
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simpa using fullGroup_triS h hconf⟩
  · rw [fullGroup_triS h hconf]
    let p : Fin 3 → E := ![triS a B 0, triS a B 1, triS a B 4]
    refine ⟨p, ?_, ?_⟩
    · intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · refine ⟨⟨0, rfl⟩, ?_⟩
        dsimp [p]
        rw [orbit_triS_0, Set.ncard_singleton]
      · refine ⟨⟨1, rfl⟩, ?_⟩
        dsimp [p]
        rw [orbit_triS_1]
        have hset : ({triS a B 1, triS a B 2, triS a B 3} : Set E) =
            ↑(({1, 2, 3} : Finset (Fin 7)).image (triS a B)) := by
          ext x; simp
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hconf.1]
        decide
      · refine ⟨⟨4, rfl⟩, ?_⟩
        dsimp [p]
        rw [orbit_triS_4]
        have hset : ({triS a B 4, triS a B 5, triS a B 6} : Set E) =
            ↑(({4, 5, 6} : Finset (Fin 7)).image (triS a B)) := by
          ext x; simp
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hconf.1]
        decide
    · rintro x ⟨k, rfl⟩
      have horb_mem (k : Fin 7) (i : Fin 3) : triS a B k ∈ orbit C3v (p i) ↔
          (i = 0 ∧ k = 0) ∨ (i = 1 ∧ (k = 1 ∨ k = 2 ∨ k = 3)) ∨
          (i = 2 ∧ (k = 4 ∨ k = 5 ∨ k = 6)) := by
        rcases fin3_cases i with rfl | rfl | rfl
        · dsimp [p]
          rw [orbit_triS_0, Set.mem_singleton_iff]
          constructor
          · intro hk; exact Or.inl ⟨rfl, hconf.1 hk⟩
          · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · rfl
            · exact absurd h (by decide)
            · exact absurd h (by decide)
        · dsimp [p]
          rw [orbit_triS_1]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inl ⟨trivial, Or.inl (hconf.1 h)⟩)
            · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inl (hconf.1 h))⟩)
            · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inr (hconf.1 h))⟩)
          · rintro (⟨h, _⟩ | ⟨_, h | h | h⟩ | ⟨h, _⟩)
            · exact absurd h (by decide)
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Or.inr (Or.inl rfl)
            · rw [h]; exact Or.inr (Or.inr rfl)
            · exact absurd h (by decide)
        · dsimp [p]
          rw [orbit_triS_4]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inr ⟨trivial, Or.inl (hconf.1 h)⟩)
            · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inl (hconf.1 h))⟩)
            · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inr (hconf.1 h))⟩)
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h | h⟩)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Or.inr (Or.inl rfl)
            · rw [h]; exact Or.inr (Or.inr rfl)
      have huniq (k : Fin 7) (i₀ : Fin 3)
          (h₀ : triS a B k ∈ orbit C3v (p i₀))
          (hdec : ∀ j : Fin 3, ((j = 0 ∧ k = 0) ∨
            (j = 1 ∧ (k = 1 ∨ k = 2 ∨ k = 3)) ∨
            (j = 2 ∧ (k = 4 ∨ k = 5 ∨ k = 6))) → j = i₀) :
          ∃! i : Fin 3, triS a B k ∈ orbit C3v (p i) :=
        ⟨i₀, h₀, fun j hj => hdec j ((horb_mem k j).mp hj)⟩
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact huniq 0 0 ((horb_mem 0 0).mpr (by decide)) (by decide)
      · exact huniq 1 1 ((horb_mem 1 1).mpr (by decide)) (by decide)
      · exact huniq 2 1 ((horb_mem 2 1).mpr (by decide)) (by decide)
      · exact huniq 3 1 ((horb_mem 3 1).mpr (by decide)) (by decide)
      · exact huniq 4 2 ((horb_mem 4 2).mpr (by decide)) (by decide)
      · exact huniq 5 2 ((horb_mem 5 2).mpr (by decide)) (by decide)
      · exact huniq 6 2 ((horb_mem 6 2).mpr (by decide)) (by decide)

end M452Aux
end Sphere.Proofs
