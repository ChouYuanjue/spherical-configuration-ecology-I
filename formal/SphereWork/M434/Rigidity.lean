-- Standalone bipyramid rigidity lemmas adapted from SphereProofs/M606.lean (same repository).
import SphereTasks.Part6

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks
namespace Sphere.M434Geometry

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

private lemma sqrt5_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)

private lemma pentCos_sub_pentFar : pentCos - pentFar = Real.sqrt 5 / 2 := by
  unfold pentCos pentFar; ring

private lemma pentCos_ne_pentFar : pentCos ≠ pentFar := by
  intro h
  have h1 : pentCos - pentFar = 0 := by rw [h, sub_self]
  rw [pentCos_sub_pentFar] at h1
  have : Real.sqrt 5 = 0 := by linarith
  have h2 : (Real.sqrt 5)^2 = 0 := by rw [this]; norm_num
  rw [sqrt5_sq] at h2; norm_num at h2

lemma cos_two_pi_div_five : Real.cos (2*Real.pi/5) = pentCos := by
  have h : 2*Real.pi/5 = 2*(Real.pi/5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold pentCos
  have hs := sqrt5_sq
  nlinarith

lemma cos_four_pi_div_five : Real.cos (4*Real.pi/5) = pentFar := by
  have h : 4*Real.pi/5 = Real.pi - Real.pi/5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  unfold pentFar; ring

private lemma cos_six_pi_div_five : Real.cos (6*Real.pi/5) = pentFar := by
  have h : 6*Real.pi/5 = 2*Real.pi - 4*Real.pi/5 := by ring
  rw [h, Real.cos_two_pi_sub, cos_four_pi_div_five]

private lemma cos_eight_pi_div_five : Real.cos (8*Real.pi/5) = pentCos := by
  have h : 8*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 := by ring
  rw [h, Real.cos_two_pi_sub, cos_two_pi_div_five]

private lemma sin_two_pi_div_five_pos : 0 < Real.sin (2*Real.pi/5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have := Real.pi_pos; nlinarith

private lemma sin_four_pi_div_five_pos : 0 < Real.sin (4*Real.pi/5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have := Real.pi_pos; nlinarith

private lemma sin_six_pi_div_five : Real.sin (6*Real.pi/5) = - Real.sin (4*Real.pi/5) := by
  have h : 6*Real.pi/5 = 2*Real.pi - 4*Real.pi/5 := by ring
  rw [h, Real.sin_two_pi_sub]

private lemma sin_eight_pi_div_five : Real.sin (8*Real.pi/5) = - Real.sin (2*Real.pi/5) := by
  have h : 8*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 := by ring
  rw [h, Real.sin_two_pi_sub]

private lemma one_sub_pentCos_sq : 1 - pentCos^2 = (Real.sin (2*Real.pi/5))^2 := by
  have h := Real.sin_sq_add_cos_sq (2*Real.pi/5)
  rw [cos_two_pi_div_five] at h
  linarith

private lemma one_sub_pentFar_sq : 1 - pentFar^2 = (Real.sin (4*Real.pi/5))^2 := by
  have h := Real.sin_sq_add_cos_sq (4*Real.pi/5)
  rw [cos_four_pi_div_five] at h
  linarith

private lemma pair_A : pentCos * pentFar + Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) = pentCos := by
  have h := Real.cos_sub (4*Real.pi/5) (2*Real.pi/5)
  have hsub : (4*Real.pi/5) - (2*Real.pi/5) = 2*Real.pi/5 := by ring
  rw [hsub, cos_four_pi_div_five, cos_two_pi_div_five] at h
  linarith [h]

private lemma pair_B : pentCos * pentFar - Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) = pentFar := by
  have h := Real.cos_add (4*Real.pi/5) (2*Real.pi/5)
  have hsum : (4*Real.pi/5) + (2*Real.pi/5) = 6*Real.pi/5 := by ring
  rw [hsum, cos_six_pi_div_five, cos_four_pi_div_five, cos_two_pi_div_five] at h
  linarith [h]

private lemma pair_C : pentCos * pentCos - Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5) = pentFar := by
  have h := Real.cos_two_mul' (2*Real.pi/5)
  have hd : 2 * (2*Real.pi/5) = 4*Real.pi/5 := by ring
  rw [hd, cos_two_pi_div_five, cos_four_pi_div_five] at h
  linarith [h]

private lemma pair_D : pentFar * pentFar - Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5) = pentCos := by
  have h := Real.cos_two_mul' (4*Real.pi/5)
  have hd : 2 * (4*Real.pi/5) = 8*Real.pi/5 := by ring
  rw [hd, cos_four_pi_div_five, cos_eight_pi_div_five] at h
  linarith [h]


private lemma pair_A' : pentFar * pentCos + - -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) = pentCos := by
  have h : pentFar * pentCos + - -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) =
      pentCos * pentFar + Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_A]

private lemma pair_B' : pentCos * pentFar + -(Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5)) = pentFar := by
  have h : pentCos * pentFar + -(Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5)) =
      pentCos * pentFar - Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_B]

private lemma pair_B'' : pentFar * pentCos + -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) = pentFar := by
  have h : pentFar * pentCos + -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) =
      pentCos * pentFar - Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_B]

private lemma pair_C' : pentCos * pentCos + -(Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5)) = pentFar := by
  have h : pentCos * pentCos + -(Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5)) =
      pentCos * pentCos - Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5) := by ring
  rw [h, pair_C]

private lemma pair_D' : pentFar * pentFar + -(Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5)) = pentCos := by
  have h : pentFar * pentFar + -(Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5)) =
      pentFar * pentFar - Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_D]


private lemma pair_A_comm : pentFar * pentCos + Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5) = pentCos := by
  have h : pentFar * pentCos + Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5) =
      pentCos * pentFar + Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_A]

private lemma hc1 : 1 / (2 - 2 * pentCos) = (5 + Real.sqrt 5) / 10 := by
  have hden : 2 - 2 * pentCos = (5 - Real.sqrt 5)/2 := by unfold pentCos; ring
  rw [hden]
  have hne : (5 - Real.sqrt 5) ≠ 0 := by
    intro h
    have h1 : Real.sqrt 5 = 5 := by linarith
    have h2 : (Real.sqrt 5)^2 = 25 := by rw [h1]; norm_num
    rw [sqrt5_sq] at h2; norm_num at h2
  field_simp [hne]
  nlinarith [sqrt5_sq]

private lemma hc2 : 1 / (2 - 2 * pentFar) = (5 - Real.sqrt 5) / 10 := by
  have hden : 2 - 2 * pentFar = (5 + Real.sqrt 5)/2 := by unfold pentFar; ring
  rw [hden]
  have hne : (5 + Real.sqrt 5) ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [sqrt5_sq]

private def bipExplicit : Points 7 :=
  ![xyz 0 0 1, xyz 0 0 (-1), xyz 1 0 0,
    xyz pentCos (Real.sin (2*Real.pi/5)) 0,
    xyz pentFar (Real.sin (4*Real.pi/5)) 0,
    xyz pentFar (- Real.sin (4*Real.pi/5)) 0,
    xyz pentCos (- Real.sin (2*Real.pi/5)) 0]


private lemma bip_eq_explicit : bipyramid = bipExplicit := by
  funext i
  fin_cases i
  · simp [bipyramid, bipExplicit]
  · simp [bipyramid, bipExplicit]
  · simp [bipyramid, polar, bipExplicit]
  · have h : (1 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_two_pi_div_five]
  · have h : (2 : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_four_pi_div_five]
  · have h : (3 : ℝ) * (2 * Real.pi / 5) = 6 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_six_pi_div_five, sin_six_pi_div_five]
  · have h : (4 : ℝ) * (2 * Real.pi / 5) = 8 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_eight_pi_div_five, sin_eight_pi_div_five]

private lemma norm_xyz_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x^2 + y^2 + z^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]
  ring

private lemma bipExplicit_unit (i : Fin 7) : ‖bipExplicit i‖ = 1 := by
  have hsq : ‖bipExplicit i‖ ^ 2 = 1 := by
    fin_cases i <;>
      simp [bipExplicit, norm_xyz_sq, cos_two_pi_div_five, cos_four_pi_div_five]
    all_goals
      have h1 := Real.sin_sq_add_cos_sq (2*Real.pi/5)
      have h2 := Real.sin_sq_add_cos_sq (4*Real.pi/5)
      rw [cos_two_pi_div_five] at h1
      rw [cos_four_pi_div_five] at h2
      nlinarith
  nlinarith [norm_nonneg (bipExplicit i)]

private lemma pentCos_lt_one : pentCos < 1 := by
  unfold pentCos
  have h5 : Real.sqrt 5 < 3 := by
    have hs := sqrt5_sq
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  linarith

private lemma pentFar_lt_one : pentFar < 1 := by
  unfold pentFar
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma zero_le_pentCos : 0 ≤ pentCos := by
  unfold pentCos
  have h1 : 1 ≤ Real.sqrt 5 := by
    have hs := sqrt5_sq
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  linarith

end Sphere.M434Geometry

namespace Sphere.M434Geometry

private lemma bipExplicit_inner_lt_one {i j : Fin 7} (hij : i ≠ j) :
    ⟪bipExplicit i, bipExplicit j⟫ < 1 := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals
    simp only [bipExplicit, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, inner_xyz, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, neg_mul, mul_neg, neg_zero, neg_neg]
    try simp only [pair_A, pair_A_comm, pair_A', pair_B', pair_B'', pair_C', pair_D']
    first
      | exact pentCos_lt_one
      | exact pentFar_lt_one
      | norm_num

end Sphere.M434Geometry

namespace Sphere.M434Geometry

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma ext_fin3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext ⟨d, hd⟩
  match d with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 :=
  inner_eq_sum_fin3 x y

def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma cross_inner_left (a b : E) : ⟪a, cross a b⟫ = 0 := by
  simp only [inner_fin3, cross, xyz]
  change a 0 * (a 1 * b 2 - a 2 * b 1) + a 1 * (a 2 * b 0 - a 0 * b 2) +
      a 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma cross_inner_right (a b : E) : ⟪b, cross a b⟫ = 0 := by
  simp only [inner_fin3, cross, xyz]
  change b 0 * (a 1 * b 2 - a 2 * b 1) + b 1 * (a 2 * b 0 - a 0 * b 2) +
      b 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma cross_norm_sq (a b : E) :
    ⟪cross a b, cross a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner_fin3, cross, xyz]
  change (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
      (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
      (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) =
    (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2
  ring

private lemma lagrange_vec (a b v : E) :
    (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) • v =
      (⟪b, b⟫ * ⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) • a +
      (⟪a, a⟫ * ⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) • b +
      ⟪cross a b, v⟫ • cross a b := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin3, cross, xyz0, xyz1, xyz2]; ring)

structure OrthoFrame (a₀ a₁ a₂ : E) : Prop where
  n0 : ⟪a₀, a₀⟫ = 1
  n1 : ⟪a₁, a₁⟫ = 1
  n2 : ⟪a₂, a₂⟫ = 1
  o01 : ⟪a₀, a₁⟫ = 0
  o02 : ⟪a₀, a₂⟫ = 0
  o12 : ⟪a₁, a₂⟫ = 0
  parseval : ∀ x y : E,
    ⟪a₀, x⟫ * ⟪a₀, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪a₂, x⟫ * ⟪a₂, y⟫ = ⟪x, y⟫

private lemma frame_decomp {a₀ a₁ a₂ : E} (hf : OrthoFrame a₀ a₁ a₂) (x : E) :
    x = ⟪a₀, x⟫ • a₀ + ⟪a₁, x⟫ • a₁ + ⟪a₂, x⟫ • a₂ := by
  have hsq : ⟪x - (⟪a₀, x⟫ • a₀ + ⟪a₁, x⟫ • a₁ + ⟪a₂, x⟫ • a₂),
      x - (⟪a₀, x⟫ • a₀ + ⟪a₁, x⟫ • a₁ + ⟪a₂, x⟫ • a₂)⟫ = 0 := by
    have ho10 : ⟪a₁, a₀⟫ = 0 := by rw [real_inner_comm, hf.o01]
    have ho20 : ⟪a₂, a₀⟫ = 0 := by rw [real_inner_comm, hf.o02]
    have ho21 : ⟪a₂, a₁⟫ = 0 := by rw [real_inner_comm, hf.o12]
    have hx0 : ⟪x, a₀⟫ = ⟪a₀, x⟫ := (real_inner_comm x a₀).symm
    have hx1 : ⟪x, a₁⟫ = ⟪a₁, x⟫ := (real_inner_comm x a₁).symm
    have hx2 : ⟪x, a₂⟫ = ⟪a₂, x⟫ := (real_inner_comm x a₂).symm
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      hf.n0, hf.n1, hf.n2, hf.o01, hf.o02, hf.o12, ho10, ho20, ho21, hx0, hx1, hx2]
    have hp := hf.parseval x x
    linarith
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
  exact hsq

lemma complete_from_two (a₀ a₁ : E) (h0 : ⟪a₀, a₀⟫ = 1) (h1 : ⟪a₁, a₁⟫ = 1)
    (h01 : ⟪a₀, a₁⟫ = 0) :
    OrthoFrame a₀ a₁ (cross a₀ a₁) ∧ OrthoFrame a₀ a₁ (-cross a₀ a₁) := by
  have hnorm : ⟪cross a₀ a₁, cross a₀ a₁⟫ = 1 := by
    rw [cross_norm_sq, h0, h1, h01]; norm_num
  have hp : ∀ x y : E,
      ⟪a₀, x⟫ * ⟪a₀, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪cross a₀ a₁, x⟫ * ⟪cross a₀ a₁, y⟫ = ⟪x, y⟫ := by
    intro x y
    have hlag := lagrange_vec a₀ a₁ x
    rw [h0, h1, h01] at hlag
    simp only [mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      one_smul, zero_mul] at hlag
    have hinner := congrArg (fun z => ⟪z, y⟫) hlag
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left] at hinner
    simp only [conj_trivial, one_mul] at hinner
    linarith [hinner]
  refine ⟨⟨h0, h1, hnorm, h01, cross_inner_left a₀ a₁, cross_inner_right a₀ a₁, hp⟩,
    ⟨h0, h1, by rw [inner_neg_left, inner_neg_right, neg_neg, hnorm],
      h01, by rw [inner_neg_right, cross_inner_left, neg_zero],
      by rw [inner_neg_right, cross_inner_right, neg_zero],
      fun x y => by simp only [inner_neg_left, neg_mul, mul_neg, neg_neg, hp]⟩⟩

private noncomputable def iso_of_frames {a₀ a₁ a₂ b₀ b₁ b₂ : E}
    (ha : OrthoFrame a₀ a₁ a₂) (hb : OrthoFrame b₀ b₁ b₂) : O :=
  let L : E →ₗᵢ[ℝ] E :=
    { toLinearMap :=
        { toFun := fun x => ⟪a₀, x⟫ • b₀ + ⟪a₁, x⟫ • b₁ + ⟪a₂, x⟫ • b₂
          map_add' := fun x y => by
            simp only [inner_add_right, add_smul]
            abel
          map_smul' := fun c x => by
            simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul] }
      norm_map' := fun x => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have hb10 : ⟪b₁, b₀⟫ = 0 := by rw [real_inner_comm, hb.o01]
        have hb20 : ⟪b₂, b₀⟫ = 0 := by rw [real_inner_comm, hb.o02]
        have hb21 : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm, hb.o12]
        simp only [← real_inner_self_eq_norm_sq, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
          hb.n0, hb.n1, hb.n2, hb.o01, hb.o02, hb.o12, hb10, hb20, hb21]
        have hp := ha.parseval x x
        linarith }
  L.toLinearIsometryEquiv rfl

private lemma stdFrame : OrthoFrame (xyz 0 0 1) (xyz 1 0 0) (xyz 0 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inner_fin3, xyz0, xyz1, xyz2]; norm_num
  · simp only [inner_fin3, xyz0, xyz1, xyz2]; norm_num
  · simp only [inner_fin3, xyz0, xyz1, xyz2]; norm_num
  · simp only [inner_fin3, xyz0, xyz1, xyz2]; norm_num
  · simp only [inner_fin3, xyz0, xyz1, xyz2]; norm_num
  · simp only [inner_fin3, xyz0, xyz1, xyz2]; norm_num
  · intro x y
    simp only [inner_fin3, xyz0, xyz1, xyz2]
    ring

private lemma iso_of_frames_apply {a₀ a₁ a₂ b₀ b₁ b₂ : E}
    (ha : OrthoFrame a₀ a₁ a₂) (hb : OrthoFrame b₀ b₁ b₂) (x : E) :
    iso_of_frames ha hb x = ⟪a₀, x⟫ • b₀ + ⟪a₁, x⟫ • b₁ + ⟪a₂, x⟫ • b₂ := rfl

private lemma iso_of_frames_basis {a₀ a₁ a₂ b₀ b₁ b₂ : E}
    (ha : OrthoFrame a₀ a₁ a₂) (hb : OrthoFrame b₀ b₁ b₂) :
    iso_of_frames ha hb a₀ = b₀ ∧ iso_of_frames ha hb a₁ = b₁ ∧
      iso_of_frames ha hb a₂ = b₂ := by
  have ha10 : ⟪a₁, a₀⟫ = 0 := by rw [real_inner_comm, ha.o01]
  have ha20 : ⟪a₂, a₀⟫ = 0 := by rw [real_inner_comm, ha.o02]
  have ha21 : ⟪a₂, a₁⟫ = 0 := by rw [real_inner_comm, ha.o12]
  refine ⟨?_, ?_, ?_⟩
  · rw [iso_of_frames_apply, ha.n0, ha10, ha20]
    simp
  · rw [iso_of_frames_apply, ha.o01, ha.n1, ha21]
    simp
  · rw [iso_of_frames_apply, ha.o02, ha.o12, ha.n2]
    simp

end Sphere.M434Geometry

namespace Sphere.M434Geometry

private noncomputable def frameQ (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) : O :=
  iso_of_frames (complete_from_two p u hp hu hpu).1 stdFrame

private lemma frameQ_p (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1) (hpu : ⟪p, u⟫ = 0) :
    frameQ p u hp hu hpu p = xyz 0 0 1 := by
  unfold frameQ
  exact (iso_of_frames_basis (complete_from_two p u hp hu hpu).1 stdFrame).1

private lemma frameQ_u (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1) (hpu : ⟪p, u⟫ = 0) :
    frameQ p u hp hu hpu u = xyz 1 0 0 := by
  unfold frameQ
  exact (iso_of_frames_basis (complete_from_two p u hp hu hpu).1 stdFrame).2.1

private lemma frameQ_w (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1) (hpu : ⟪p, u⟫ = 0) :
    frameQ p u hp hu hpu (cross p u) = xyz 0 1 0 := by
  unfold frameQ
  exact (iso_of_frames_basis (complete_from_two p u hp hu hpu).1 stdFrame).2.2

private lemma frameQ_apply (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1) (hpu : ⟪p, u⟫ = 0)
    (x : E) :
    frameQ p u hp hu hpu x =
      ⟪p, x⟫ • xyz 0 0 1 + ⟪u, x⟫ • xyz 1 0 0 + ⟪cross p u, x⟫ • xyz 0 1 0 := by
  unfold frameQ
  rw [iso_of_frames_apply]

private lemma frameQ_apply_eq_xyz (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) {x : E} (hx : ⟪p, x⟫ = 0) :
    frameQ p u hp hu hpu x = xyz ⟪u, x⟫ ⟪cross p u, x⟫ 0 := by
  rw [frameQ_apply, hx]
  simp only [zero_smul, zero_add]
  refine ext_fin3 ?_ ?_ ?_ <;> simp [xyz, PiLp.add_apply, PiLp.smul_apply]

private lemma frame_parseval {p u w x : E} (hf : OrthoFrame p u w) :
    ⟪p, x⟫ ^ 2 + ⟪u, x⟫ ^ 2 + ⟪w, x⟫ ^ 2 = ⟪x, x⟫ := by
  have h := hf.parseval x x
  have h' : ⟪p, x⟫ * ⟪p, x⟫ + ⟪u, x⟫ * ⟪u, x⟫ + ⟪w, x⟫ * ⟪w, x⟫ = ⟪x, x⟫ := h
  nlinarith [h']

private lemma inner_cross_frame (p u : E) :
    ⟪cross p u, p⟫ = 0 ∧ ⟪cross p u, u⟫ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm]; exact cross_inner_left p u
  · rw [real_inner_comm]; exact cross_inner_right p u

end Sphere.M434Geometry

namespace Sphere.M434Geometry

private def cPplus : E := xyz pentCos (Real.sin (2*Real.pi/5)) 0
private def cPminus : E := xyz pentCos (- Real.sin (2*Real.pi/5)) 0
private def cFplus : E := xyz pentFar (Real.sin (4*Real.pi/5)) 0
private def cFminus : E := xyz pentFar (- Real.sin (4*Real.pi/5)) 0
private def candFinset : Finset E := {cPplus, cPminus, cFplus, cFminus}

private lemma bipExplicit_three : bipExplicit 3 = cPplus := by
  simp [bipExplicit, cPplus]
private lemma bipExplicit_four : bipExplicit 4 = cFplus := by
  simp [bipExplicit, cFplus]
private lemma bipExplicit_five : bipExplicit 5 = cFminus := by
  simp [bipExplicit, cFminus]
private lemma bipExplicit_six : bipExplicit 6 = cPminus := by
  simp [bipExplicit, cPminus]
private lemma bipExplicit_zero : bipExplicit 0 = xyz 0 0 1 := by simp [bipExplicit]
private lemma bipExplicit_one : bipExplicit 1 = xyz 0 0 (-1) := by simp [bipExplicit]
private lemma bipExplicit_two : bipExplicit 2 = xyz 1 0 0 := by simp [bipExplicit]

private lemma cPplus_ne_cPminus : cPplus ≠ cPminus := by
  intro h
  have h1 := congrArg (fun v : E => v 1) h
  simp [cPplus, cPminus, xyz] at h1
  have hs := sin_two_pi_div_five_pos
  linarith

private lemma cFplus_ne_cFminus : cFplus ≠ cFminus := by
  intro h
  have h1 := congrArg (fun v : E => v 1) h
  simp [cFplus, cFminus, xyz] at h1
  have hs := sin_four_pi_div_five_pos
  linarith

private lemma cPplus_ne_cFplus : cPplus ≠ cFplus := by
  intro h
  have h0 := congrArg (fun v : E => v 0) h
  simp [cPplus, cFplus, xyz] at h0
  exact pentCos_ne_pentFar h0

private lemma cPplus_ne_cFminus : cPplus ≠ cFminus := by
  intro h
  have h0 := congrArg (fun v : E => v 0) h
  simp [cPplus, cFminus, xyz] at h0
  exact pentCos_ne_pentFar h0

private lemma cPminus_ne_cFplus : cPminus ≠ cFplus := by
  intro h
  have h0 := congrArg (fun v : E => v 0) h
  simp [cPminus, cFplus, xyz] at h0
  exact pentCos_ne_pentFar h0

private lemma cPminus_ne_cFminus : cPminus ≠ cFminus := by
  intro h
  have h0 := congrArg (fun v : E => v 0) h
  simp [cPminus, cFminus, xyz] at h0
  exact pentCos_ne_pentFar h0

private lemma candFinset_card : candFinset.card = 4 := by
  have h1 : cFplus ∉ ({cFminus} : Finset E) := by simp [cFplus_ne_cFminus]
  have h2 : cPminus ∉ ({cFplus, cFminus} : Finset E) := by
    simp [cPminus_ne_cFplus, cPminus_ne_cFminus]
  have h3 : cPplus ∉ ({cPminus, cFplus, cFminus} : Finset E) := by
    simp [cPplus_ne_cPminus, cPplus_ne_cFplus, cPplus_ne_cFminus]
  simp only [candFinset]
  rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, Finset.card_singleton]

private lemma frameQ_mem_candidates (p u : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) {x : E} (hpx : ⟪p, x⟫ = 0) (hn : ‖x‖ = 1)
    (ha : ⟪u, x⟫ = pentCos ∨ ⟪u, x⟫ = pentFar) :
    frameQ p u hp hu hpu x ∈ candFinset := by
  have hf := (complete_from_two p u hp hu hpu).1
  have hparse := frame_parseval (p := p) (u := u) (w := cross p u) (x := x) hf
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hb2 : (⟪cross p u, x⟫) ^ 2 = 1 - (⟪u, x⟫) ^ 2 := by
    rw [hpx] at hparse
    rw [hxx] at hparse
    nlinarith [hparse]
  rw [frameQ_apply_eq_xyz p u hp hu hpu hpx]
  rcases ha with ha | ha
  · have hbsq : (⟪cross p u, x⟫) ^ 2 = (Real.sin (2*Real.pi/5)) ^ 2 := by
      rw [hb2, ha, one_sub_pentCos_sq]
    have hb := sq_eq_sq_iff_eq_or_eq_neg.mp hbsq
    rcases hb with hb | hb
    · rw [ha, hb]
      simp [candFinset, cPplus]
    · rw [ha, hb]
      simp [candFinset, cPminus]
  · have hbsq : (⟪cross p u, x⟫) ^ 2 = (Real.sin (4*Real.pi/5)) ^ 2 := by
      rw [hb2, ha, one_sub_pentFar_sq]
    have hb := sq_eq_sq_iff_eq_or_eq_neg.mp hbsq
    rcases hb with hb | hb
    · rw [ha, hb]
      simp [candFinset, cFplus]
    · rw [ha, hb]
      simp [candFinset, cFminus]

end Sphere.M434Geometry

namespace Sphere.M434Geometry

def pairPerm (p q : Fin 7) : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 p * Equiv.swap 1 ((Equiv.swap 0 p).symm q)

lemma pairPerm_zero {p q : Fin 7} (hpq : p ≠ q) : pairPerm p q 0 = p := by
  unfold pairPerm
  simp only [Equiv.Perm.mul_apply]
  have h1 : (Equiv.swap (0 : Fin 7) p).symm q ≠ 0 := by
    intro h
    have hq : q = Equiv.swap (0 : Fin 7) p 0 := (Equiv.symm_apply_eq _).mp h
    simp at hq
    exact hpq hq.symm
  have h2 : Equiv.swap (1 : Fin 7) ((Equiv.swap (0 : Fin 7) p).symm q) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm
  rw [h2, Equiv.swap_apply_left]

lemma pairPerm_one {p q : Fin 7} (_hpq : p ≠ q) : pairPerm p q 1 = q := by
  unfold pairPerm
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

lemma pairPerm_ne_of_ne {p q k : Fin 7} (hpq : p ≠ q) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    pairPerm p q k ≠ p ∧ pairPerm p q k ≠ q := by
  constructor
  · intro h
    have h0 := pairPerm_zero hpq
    have : pairPerm p q k = pairPerm p q 0 := by rw [h, h0]
    exact hk0 ((pairPerm p q).injective this)
  · intro h
    have h1 := pairPerm_one hpq
    have : pairPerm p q k = pairPerm p q 1 := by rw [h, h1]
    exact hk1 ((pairPerm p q).injective this)

def PentData01 (Y : Points 7) : Prop :=
  ⟪Y 0, Y 1⟫ = -1 ∧
  (∀ k : Fin 7, k ≠ 0 → k ≠ 1 → ⟪Y 0, Y k⟫ = 0 ∧ ⟪Y 1, Y k⟫ = 0) ∧
  (∀ k l : Fin 7, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 → k < l →
      ⟪Y k, Y l⟫ = pentCos ∨ ⟪Y k, Y l⟫ = pentFar)

private lemma pentData01_of_pentEqualities {X : Points 7} (hX : pentEqualities X) :
    ∃ σ : Equiv.Perm (Fin 7), PentData01 (X ∘ σ) := by
  obtain ⟨i, j, hij, hneg, hzero, hval⟩ := hX
  have hpq : i ≠ j := hij.ne
  refine ⟨pairPerm i j, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [pairPerm_zero hpq, pairPerm_one hpq]
    exact hneg
  · intro k hk0 hk1
    obtain ⟨hne_i, hne_j⟩ := pairPerm_ne_of_ne (p := i) (q := j) hpq hk0 hk1
    simp only [Function.comp_apply]
    rw [pairPerm_zero hpq, pairPerm_one hpq]
    exact hzero (pairPerm i j k) hne_i hne_j
  · intro k l hk0 hk1 hl0 hl1 hkl
    obtain ⟨hki, hkj⟩ := pairPerm_ne_of_ne (p := i) (q := j) hpq hk0 hk1
    obtain ⟨hli, hlj⟩ := pairPerm_ne_of_ne (p := i) (q := j) hpq hl0 hl1
    have hne : pairPerm i j k ≠ pairPerm i j l := (pairPerm i j).injective.ne hkl.ne
    simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hval _ _ hki hkj hli hlj hlt
    · rw [real_inner_comm]
      exact hval _ _ hli hlj hki hkj hgt

lemma shape_comp_perm (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    shape (X ∘ σ) = shape X := by
  rw [shape_eq_iff]
  exact ⟨LinearIsometryEquiv.refl ℝ E, σ, fun i => rfl⟩

private lemma exists_perm_of_range_eq {β : Type*} (f g : Fin 7 → β)
    (hf : Function.Injective f) (h : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, f i = g (σ i) := by
  have hex : ∀ i, ∃ j, g j = f i := by
    intro i
    have : f i ∈ Set.range g := by rw [← h]; exact ⟨i, rfl⟩
    exact this
  let σfun : Fin 7 → Fin 7 := fun i => Classical.choose (hex i)
  have hσ : ∀ i, g (σfun i) = f i := fun i => Classical.choose_spec (hex i)
  have hinj : Function.Injective σfun := by
    intro a b hab
    apply hf
    rw [← hσ a, ← hσ b, hab]
  have hbij : Function.Bijective σfun := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective σfun hbij, fun i => ?_⟩
  exact (hσ i).symm

end Sphere.M434Geometry

namespace Sphere.M434Geometry

lemma shape_eq_bipyramid_of_pentData01 {Y : Points 7}
    (hcfg : Configuration Y) (hY : PentData01 Y) :
    shape Y = shape bipyramid := by
  obtain ⟨hneg01, hzero, hval⟩ := hY
  have hY1 : Y 1 = - Y 0 := by
    have h := (inner_eq_neg_one_iff_of_norm_eq_one (hcfg.2 0) (hcfg.2 1)).mp hneg01
    rw [h]
    simp
  set p : E := Y 0
  set u : E := Y 2
  have hp : ⟪p, p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hcfg.2 0, one_pow]
  have hu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hcfg.2 2, one_pow]
  have hpu : ⟪p, u⟫ = 0 := by
    dsimp [p, u]
    exact (hzero 2 (by decide) (by decide)).1
  let Q : O := frameQ p u hp hu hpu
  have hQp : Q p = xyz 0 0 1 := by
    dsimp [Q]
    exact frameQ_p p u hp hu hpu
  have hQu : Q u = xyz 1 0 0 := by
    dsimp [Q]
    exact frameQ_u p u hp hu hpu
  have hQ0 : Q (Y 0) = xyz 0 0 1 := by
    simpa [p] using hQp
  have hQ2 : Q (Y 2) = xyz 1 0 0 := by
    simpa [u] using hQu
  have hQ1 : Q (Y 1) = xyz 0 0 (-1) := by
    rw [hY1]
    have hneg : Q (- Y 0) = - Q (Y 0) := map_neg Q (Y 0)
    rw [hneg, hQ0]
    refine ext_fin3 ?_ ?_ ?_ <;> simp [xyz]
  have hmem : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → k ≠ 2 → Q (Y k) ∈ candFinset := by
    intro k hk0 hk1 hk2
    dsimp [Q]
    apply frameQ_mem_candidates p u hp hu hpu
    · dsimp [p]
      exact (hzero k hk0 hk1).1
    · exact hcfg.2 k
    · have hkval : (2 : Fin 7) < k := by
        fin_cases k <;> simp_all
      dsimp [u]
      exact hval 2 k (by decide) (by decide) hk0 hk1 hkval
  let S : Finset (Fin 7) := {3, 4, 5, 6}
  have hS_card : S.card = 4 := by decide
  have hQY_inj : Function.Injective (fun k : Fin 7 => Q (Y k)) := by
    intro a b hab
    exact hcfg.1 (Q.injective hab)
  have hsub : S.image (fun k : Fin 7 => Q (Y k)) ⊆ candFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    have hk' : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      simpa [S] using hk
    rcases hk' with rfl | rfl | rfl | rfl
    · exact hmem 3 (by decide) (by decide) (by decide)
    · exact hmem 4 (by decide) (by decide) (by decide)
    · exact hmem 5 (by decide) (by decide) (by decide)
    · exact hmem 6 (by decide) (by decide) (by decide)
  have himg : S.image (fun k : Fin 7 => Q (Y k)) = candFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective S hQY_inj, hS_card, candFinset_card]
  have hcand_f : ∀ z ∈ candFinset, z ∈ Set.range (fun k : Fin 7 => Q (Y k)) := by
    intro z hz
    have hz' : z ∈ S.image (fun k : Fin 7 => Q (Y k)) := by rw [himg]; exact hz
    rw [Finset.mem_image] at hz'
    obtain ⟨k, _, hkz⟩ := hz'
    exact ⟨k, hkz⟩
  have hcand_range : ∀ z ∈ candFinset, z ∈ Set.range bipyramid := by
    intro z hz
    simp only [candFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨3, by rw [bip_eq_explicit, bipExplicit_three]⟩
    · exact ⟨6, by rw [bip_eq_explicit, bipExplicit_six]⟩
    · exact ⟨4, by rw [bip_eq_explicit, bipExplicit_four]⟩
    · exact ⟨5, by rw [bip_eq_explicit, bipExplicit_five]⟩
  have hrange : Set.range (fun k : Fin 7 => Q (Y k)) = Set.range bipyramid := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp only [Fin.reduceFinMk]
      · exact ⟨0, by rw [bip_eq_explicit, bipExplicit_zero, hQ0]⟩
      · exact ⟨1, by rw [bip_eq_explicit, bipExplicit_one, hQ1]⟩
      · exact ⟨2, by rw [bip_eq_explicit, bipExplicit_two, hQ2]⟩
      · exact hcand_range _ (hmem 3 (by decide) (by decide) (by decide))
      · exact hcand_range _ (hmem 4 (by decide) (by decide) (by decide))
      · exact hcand_range _ (hmem 5 (by decide) (by decide) (by decide))
      · exact hcand_range _ (hmem 6 (by decide) (by decide) (by decide))
    · rintro ⟨m, rfl⟩
      fin_cases m <;> simp only [Fin.reduceFinMk]
      · refine ⟨0, ?_⟩
        change Q (Y 0) = bipyramid 0
        rw [bip_eq_explicit, bipExplicit_zero]
        exact hQ0
      · refine ⟨1, ?_⟩
        change Q (Y 1) = bipyramid 1
        rw [bip_eq_explicit, bipExplicit_one]
        exact hQ1
      · refine ⟨2, ?_⟩
        change Q (Y 2) = bipyramid 2
        rw [bip_eq_explicit, bipExplicit_two]
        exact hQ2
      · have hz : cPplus ∈ candFinset := by simp [candFinset]
        have := hcand_f _ hz
        rw [bip_eq_explicit, bipExplicit_three]
        exact this
      · have hz : cFplus ∈ candFinset := by simp [candFinset]
        have := hcand_f _ hz
        rw [bip_eq_explicit, bipExplicit_four]
        exact this
      · have hz : cFminus ∈ candFinset := by simp [candFinset]
        have := hcand_f _ hz
        rw [bip_eq_explicit, bipExplicit_five]
        exact this
      · have hz : cPminus ∈ candFinset := by simp [candFinset]
        have := hcand_f _ hz
        rw [bip_eq_explicit, bipExplicit_six]
        exact this
  obtain ⟨σ, hσ⟩ := exists_perm_of_range_eq (fun k : Fin 7 => Q (Y k)) bipyramid hQY_inj hrange
  rw [shape_eq_iff]
  refine ⟨Q.symm, σ, fun i => ?_⟩
  calc Y i = Q.symm (Q (Y i)) := (Q.symm_apply_apply (Y i)).symm
    _ = Q.symm (bipyramid (σ i)) := by rw [hσ i]

end Sphere.M434Geometry

namespace Sphere.M434Geometry


lemma energy_eq_half_ordered (f : ℝ → ℝ) (X : Points 7) :
    2 * Energy (dot f) X = ∑ i : Fin 7, ∑ j : Fin 7, if i = j then 0 else f ⟪X i, X j⟫ := by
  have h1 : Energy (dot f) X = ∑ i : Fin 7, ∑ j : Fin 7, if i < j then f ⟪X i, X j⟫ else 0 := by
    unfold Energy dot; simp only [Finset.sum_filter]
  have h2 : Energy (dot f) X = ∑ i : Fin 7, ∑ j : Fin 7, if j < i then f ⟪X i, X j⟫ else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (X i) (X j)]
  rw [two_mul]
  trans (∑ i : Fin 7, ∑ j : Fin 7, if i < j then f ⟪X i, X j⟫ else 0) +
      ∑ i : Fin 7, ∑ j : Fin 7, if j < i then f ⟪X i, X j⟫ else 0
  · exact congrArg₂ (· + ·) h1 h2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [hij, hne, hnot]
  · simp
  · have hne : j ≠ i := hji.ne
    have hnot : ¬ i < j := not_lt.mpr hji.le
    simp [hji, hne.symm, hnot]

lemma energy_perm {f : ℝ → ℝ} (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Energy (dot f) (X ∘ σ) = Energy (dot f) X := by
  have h2 := energy_eq_half_ordered (f := f) (X ∘ σ)
  have h1 := energy_eq_half_ordered (f := f) X
  have heq : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else f ⟪X (σ i), X (σ j)⟫) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else f ⟪X i, X j⟫ := by
    have h1' : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else f ⟪X (σ i), X (σ j)⟫) =
        ∑ i : Fin 7, ∑ j : Fin 7, if σ i = σ j then (0 : ℝ) else f ⟪X (σ i), X (σ j)⟫ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij]
    rw [h1', Equiv.sum_comp σ (fun i => ∑ j : Fin 7, if i = σ j then (0 : ℝ) else f ⟪X i, X (σ j)⟫)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => if i = j then (0 : ℝ) else f ⟪X i, X j⟫)
  simp only [Function.comp_apply] at h2
  linarith

private lemma energy_iso (f : ℝ → ℝ) (Q : O) (X : Points 7) :
    Energy (dot f) (fun i => Q (X i)) = Energy (dot f) X := by
  unfold Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Q.inner_map_map]

lemma energy_of_shape_eq (f : ℝ → ℝ) (X Y : Points 7) (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  rw [shape_eq_iff] at h
  obtain ⟨Q, σ, hQ⟩ := h
  calc Energy (dot f) X = Energy (dot f) (fun i => Q (Y (σ i))) := by
        rw [show X = fun i => Q (Y (σ i)) from funext hQ]
    _ = Energy (dot f) (fun i => Y (σ i)) := energy_iso f Q (Y ∘ σ)
    _ = Energy (dot f) (Y ∘ σ) := rfl
    _ = Energy (dot f) Y := energy_perm Y σ

lemma shape_eq_bipyramid_of_pentEqualities {X : Points 7}
    (hcfg : Configuration X) (hX : pentEqualities X) : shape X = shape bipyramid := by
  obtain ⟨σ, hdata⟩ := pentData01_of_pentEqualities hX
  have hcfg' : Configuration (X ∘ σ) := ⟨hcfg.1.comp σ.injective, fun i => hcfg.2 (σ i)⟩
  have h1 := shape_eq_bipyramid_of_pentData01 hcfg' hdata
  rw [shape_comp_perm] at h1
  exact h1

lemma bipyramid_configuration : Configuration bipyramid := by
  rw [bip_eq_explicit]
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hlt := bipExplicit_inner_lt_one hne
    rw [hij, real_inner_self_eq_norm_sq, bipExplicit_unit j, one_pow] at hlt
    exact lt_irrefl 1 hlt
  · exact bipExplicit_unit
end Sphere.M434Geometry
