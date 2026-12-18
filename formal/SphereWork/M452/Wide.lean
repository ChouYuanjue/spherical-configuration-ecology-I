import SphereWork.M452.Stationary
import SphereAudit

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Proofs.M452Rect
open Sphere.Tasks Sphere

lemma energy_const_seven (c : ℝ) (Z : Points 7) :
    Energy (fun _ _ => c) Z = 21 * c := by
  unfold Energy
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  norm_num
  ring

lemma inner_lt_one_of_ne {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  have hle : ⟪x, y⟫ ≤ 1 := by
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ = 1 := by rw [hx, hy, one_mul]
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hne
  have hsq : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx, hy]
    nlinarith
  have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma chord_eq_dot_sub {V : ℝ → ℝ} {c : ℝ} {f : ℝ → ℝ}
    (hfc : ∀ t : ℝ, t < 1 → f t = V (2 - 2 * t) + c)
    {Z : Points 7} (hZ : Configuration Z) :
    Energy (chord V) Z = Energy (dot f) Z - 21 * c := by
  unfold Energy chord dot
  have hpair : ∀ i : Fin 7, ∀ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      V (‖Z i - Z j‖ ^ 2) = f ⟪Z i, Z j⟫ - c := by
    intro i j hij
    have hijlt : i < j := (Finset.mem_filter.mp hij).2
    have hne : Z i ≠ Z j := fun h => (ne_of_lt hijlt) (hZ.1 h)
    have ht : ⟪Z i, Z j⟫ < 1 := inner_lt_one_of_ne (hZ.2 i) (hZ.2 j) hne
    rw [hfc _ ht]
    have hnorm : ‖Z i - Z j‖ ^ 2 = 2 - 2 * ⟪Z i, Z j⟫ := by
      rw [norm_sub_sq_real, hZ.2 i, hZ.2 j]; ring
    rw [hnorm]
    ring
  calc
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        V (‖Z i - Z j‖ ^ 2)
        = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            (f ⟪Z i, Z j⟫ - c) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          exact hpair i j hj
    _ = (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            f ⟪Z i, Z j⟫) - 21 * c := by
          -- distribute the constant c over the 21 pairs
          have hconst : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), c) = 21 * c := by
            have := energy_const_seven c (fun _ : Fin 7 => (0 : E))
            unfold Energy at this
            simpa only [Finset.sum_const, nsmul_eq_mul] using this
          rw [← hconst]
          simp only [Finset.sum_sub_distrib]

lemma realizable_of_spectrum_minimum {f : ℝ → ℝ} (hf : Spectrum f) {X : Points 7}
    (hmin : Minimum (dot f) X) : Realizable X := by
  rcases hf with ⟨V, hV, c, hfc⟩
  refine ⟨V, hV, hmin.1, ?_⟩
  intro Y hY
  have hX := chord_eq_dot_sub (V := V) (c := c) (f := f) hfc hmin.1
  have hYeq := chord_eq_dot_sub (V := V) (c := c) (f := f) hfc hY
  rw [hX, hYeq]
  linarith [hmin.2 Y hY]

lemma ring7_configuration : Configuration ring7 := by
  unfold ring7
  apply triangles7_configuration
  · have h7 : (2 : ℝ) < Real.sqrt 7 := by
      have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 7]
    have h7' : Real.sqrt 7 < 3 := by
      have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 7]
    rw [abs_lt]; constructor <;> linarith
  · have h7 : (2 : ℝ) < Real.sqrt 7 := by
      have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 7]
    have h7' : Real.sqrt 7 < 3 := by
      have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 7]
    rw [abs_lt]; constructor <;> linarith

lemma wideRingBox_of_minimum (hM402 : M402) (hM448 : M448)
    {f : ℝ → ℝ} (hf : Spectrum f) {X : Points 7} {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) (hmin : Minimum (dot f) X)
    (hshape : shape X = shape (triangles7 a b (Real.pi / 3))) :
    wideRingBox a (-b) ∨ wideRingBox b (-a) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hwin := hM448 a b ha hb h1 h2
  have htri_conf : Configuration (triangles7 a b (Real.pi / 3)) :=
    configuration_of_shape_eq hmin.1 hshape
  have htri_real : Realizable (triangles7 a b (Real.pi / 3)) :=
    realizable_of_shape_eq htri_conf hshape.symm (realizable_of_spectrum_minimum hf hmin)
  have hnotreal : ¬ Realizable (triangles7 a b (Real.pi / 3)) := by
    refine hM402 7 1 (triangles7 a b (Real.pi / 3)) (fun _ => 0) (fun _ => ring7) (fun _ => 1)
      htri_conf ?_ ?_ ?_ ?_
    · intro i
      simp [Tangent]
    · intro i
      exact ⟨ring7_configuration, by norm_num⟩
    · intro k
      have hle := hwin.1 (k + 1)
      have hsimp : combinedTest (triangles7 a b (Real.pi / 3)) (fun _ => 0)
          (fun _ : Fin 1 => ring7) (fun _ : Fin 1 => 1) k =
          (shiftSum (triangles7 a b (Real.pi / 3)) (k + 1) - shiftSum ring7 (k + 1)) / ((k : ℝ) + 1) := by
        simp [combinedTest, edgePowerD, edgeD]
      rw [hsimp]
      exact div_nonneg (sub_nonneg.mpr hle) (by positivity)
    · obtain ⟨k0, hk0pos, hk0lt⟩ := hwin.2
      refine ⟨k0 - 1, ?_⟩
      have hsimp : combinedTest (triangles7 a b (Real.pi / 3)) (fun _ => 0)
          (fun _ : Fin 1 => ring7) (fun _ : Fin 1 => 1) (k0 - 1) =
          (shiftSum (triangles7 a b (Real.pi / 3)) k0 - shiftSum ring7 k0) / (k0 : ℝ) := by
        have hk : k0 - 1 + 1 = k0 := Nat.sub_add_cancel hk0pos
        have hkR : ((k0 - 1 : ℕ) : ℝ) + 1 = (k0 : ℝ) := by exact_mod_cast hk
        simp [combinedTest, edgePowerD, edgeD, hk, hkR]
      rw [hsimp]
      apply div_pos (sub_pos.mpr hk0lt) (by exact_mod_cast hk0pos)
  exact hnotreal htri_real

end Sphere.Proofs.M452Rect
