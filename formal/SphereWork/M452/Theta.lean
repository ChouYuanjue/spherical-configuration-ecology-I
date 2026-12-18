import SphereWork.M452.Wide
import SphereAudit

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Proofs.M452Rect
open Sphere.Tasks Sphere

def lo3 (i : Fin 3) : Fin 7 := ⟨i.val + 1, by omega⟩
def hi3 (i : Fin 3) : Fin 7 := ⟨i.val + 4, by omega⟩

lemma sum7_split (g : Fin 7 → ℝ) :
    ∑ i : Fin 7, g i = g 0 + ∑ i : Fin 3, g (lo3 i) + ∑ i : Fin 3, g (hi3 i) := by
  simp only [Fin.sum_univ_seven, Fin.sum_univ_three, lo3, hi3]
  norm_num
  ring

lemma ordered {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2 * Energy (dot f) X = ∑ i, ((∑ j, f ⟪X i, X j⟫) - f ⟪X i, X i⟫) := by
  let g := fun i j : Fin n => if i < j then f ⟪X i, X j⟫ else 0
  have e : Energy (dot f) X = ∑ i, ∑ j, g i j := by
    simp only [Energy, dot, Finset.sum_filter, g]
  have rev : Energy (dot f) X = ∑ i, ∑ j, g j i := by rw [e, Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs; rw [e]
  conv_lhs => rhs; rw [rev]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have eq : f ⟪X i, X i⟫ = ∑ j, if i = j then f ⟪X i, X j⟫ else 0 := by simp
  conv_rhs => rhs; rw [eq]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [g, h, h.not_gt, h.ne]
  · simp [g]
  · simp [g, h, h.not_gt, h.ne', real_inner_comm (X i) (X j)]

lemma polar_dot' (a b α β : ℝ) :
    ⟪polar a α, polar b β⟫ =
      a * b + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) * Real.cos (β - α) := by
  rw [polar_inner, Real.cos_sub, Real.cos_sub]
  ring

private def angle3 (i : Fin 3) : ℝ := i.val * (2 * Real.pi / 3)
private def ringPt (z θ : ℝ) (i : Fin 3) : E := polar z (θ + angle3 i)

private lemma cyclic3 (i j : Fin 3) (θ : ℝ) :
    Real.cos (θ + angle3 (i + j) - angle3 i) = Real.cos (θ + angle3 j) := by
  have e : (i + j).val = i.val + j.val ∨ (i + j).val + 3 = i.val + j.val := by
    rw [Fin.val_add]
    omega
  rcases e with h | h
  · unfold angle3
    rw [h, Nat.cast_add]
    congr 1
    ring
  · have he : ((i + j).val : ℝ) + 3 = i.val + j.val := by exact_mod_cast h
    rw [show θ + angle3 (i + j) - angle3 i = θ + angle3 j - 2 * Real.pi by
      unfold angle3
      linear_combination (2 * Real.pi / 3) * he]
    exact Real.cos_sub_two_pi _

private lemma mixed3 (a b θ : ℝ) (i j : Fin 3) :
    ⟪ringPt a 0 i, ringPt b θ (i + j)⟫ = crossRing 3 a b θ j := by
  rw [ringPt, ringPt, polar_dot', zero_add]
  rw [cyclic3 i j θ]
  unfold crossRing angle3
  rw [Nat.cast_ofNat]
  congr 3
  ring

private lemma internal3 (ha : a ^ 2 ≤ 1) (θ : ℝ) (i j : Fin 3) :
    ⟪ringPt a θ i, ringPt a θ (i + j)⟫ = a ^ 2 + (1 - a ^ 2) * Real.cos (angle3 j) := by
  rw [ringPt, ringPt, polar_dot']
  have hcos : Real.cos (θ + angle3 (i + j) - (θ + angle3 i)) = Real.cos (angle3 j) := by
    rw [show θ + angle3 (i + j) - (θ + angle3 i) = angle3 (i + j) - angle3 i by ring]
    simpa using cyclic3 i j (0 : Fin 3)
  rw [hcos]
  have hs : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - a ^ 2) = 1 - a ^ 2 := by
    rw [← sq, Real.sq_sqrt (by linarith)]
  rw [hs]
  ring

private lemma row_ring (hz : z ^ 2 ≤ 1) (θ : ℝ) (i : Fin 3) (f : ℝ → ℝ) :
    ∑ j : Fin 3, f ⟪ringPt z θ i, ringPt z θ j⟫ = f 1 + 2 * f ((3 * z ^ 2 - 1) / 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt z θ i, ringPt z θ j⟫)]
  change (∑ j : Fin 3, f ⟪ringPt z θ i, ringPt z θ (i + j)⟫) = _
  simp only [internal3 hz θ i]
  have h0 : Real.cos (angle3 0) = 1 := by unfold angle3; simp
  have h1 : Real.cos (angle3 (1 : Fin 3)) = -1 / 2 := by
    unfold angle3
    simp only [Fin.val_one, Nat.cast_one]
    rw [show (1 : ℝ) * (2 * Real.pi / 3) = Real.pi * (2 / 3) by ring, cos_pi_two_third]
  have h2 : Real.cos (angle3 (2 : Fin 3)) = -1 / 2 := by
    unfold angle3
    simp only [Fin.val_two]
    norm_num
    rw [show (2 : ℝ) * (2 * Real.pi / 3) = Real.pi * (4 / 3) by ring, cos_pi_four_third]
    norm_num
  rw [Fin.sum_univ_three, h0, h1, h2]
  have e1 : z ^ 2 + (1 - z ^ 2) * 1 = 1 := by ring
  have e2 : z ^ 2 + (1 - z ^ 2) * (-1 / 2) = (3 * z ^ 2 - 1) / 2 := by ring
  rw [e1, e2]
  ring

private lemma across (a b θ : ℝ) (i : Fin 3) (f : ℝ → ℝ) :
    ∑ j : Fin 3, f ⟪ringPt a 0 i, ringPt b θ j⟫ = ∑ j : Fin 3, f (crossRing 3 a b θ j) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a 0 i, ringPt b θ j⟫)]
  change (∑ j : Fin 3, f ⟪ringPt a 0 i, ringPt b θ (i + j)⟫) = _
  simp only [mixed3]

private lemma across_rev (a b θ : ℝ) (i : Fin 3) (f : ℝ → ℝ) :
    ∑ p : Fin 3, f ⟪ringPt a 0 p, ringPt b θ i⟫ = ∑ j : Fin 3, f (crossRing 3 a b θ j) := by
  rw [← Equiv.sum_comp (Equiv.subLeft i) (fun p => f ⟪ringPt a 0 p, ringPt b θ i⟫)]
  change (∑ j : Fin 3, f ⟪ringPt a 0 (i - j), ringPt b θ i⟫) = _
  have h : ∀ j : Fin 3, ⟪ringPt a 0 (i - j), ringPt b θ i⟫ = crossRing 3 a b θ j := by
    intro j
    have hj := mixed3 a b θ (i - j) j
    rwa [sub_add_cancel] at hj
  simp only [h]


lemma inner_pole_polar (z t : ℝ) : ⟪xyz 0 0 1, polar z t⟫ = z := by
  unfold polar
  rw [inner_xyz]
  simp

lemma triangles7_norm_theta {a b θ : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i : Fin 7) :
    ‖triangles7 a b θ i‖ = 1 := by
  have ha2 : a ^ 2 ≤ 1 := by have := abs_le.mp ha; nlinarith
  have hb2 : b ^ 2 ≤ 1 := by have := abs_le.mp hb; nlinarith
  fin_cases i <;> simp [triangles7]
  all_goals first
  | exact xyz_north_norm
  | (exact polar_norm (by nlinarith [ha2]))
  | (exact polar_norm (by nlinarith [hb2]))

lemma W0_eq (a b θ : ℝ) : triangles7 a b θ 0 = xyz 0 0 1 := by
  simp [triangles7]

lemma Wlo_eq (a b θ : ℝ) (i : Fin 3) :
    triangles7 a b θ (lo3 i) = ringPt a 0 i := by
  unfold triangles7 ringPt angle3 lo3
  simp

lemma Whi_eq (a b θ : ℝ) (i : Fin 3) :
    triangles7 a b θ (hi3 i) = ringPt b θ i := by
  unfold triangles7 ringPt angle3 hi3
  simp
  congr 1
  ring

set_option maxHeartbeats 800000 in
lemma triangles7_energy_theta (f : ℝ → ℝ) {a b θ : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    Energy (dot f) (triangles7 a b θ) =
      3 * (f a + f b + f ((3 * a ^ 2 - 1) / 2) + f ((3 * b ^ 2 - 1) / 2) +
        ∑ j : Fin 3, f (crossRing 3 a b θ j)) := by
  let W := triangles7 a b θ
  have ha2 : a ^ 2 ≤ 1 := by have := abs_le.mp ha; nlinarith
  have hb2 : b ^ 2 ≤ 1 := by have := abs_le.mp hb; nlinarith
  have hdiag : ∀ i : Fin 7, f ⟪W i, W i⟫ = f 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, triangles7_norm_theta ha hb i]
    norm_num
  have hpole : ∑ j : Fin 7, f ⟪W 0, W j⟫ = f 1 + 3 * f a + 3 * f b := by
    rw [sum7_split]
    dsimp only [W]
    simp only [W0_eq, Wlo_eq, Whi_eq]
    have h0 : f ⟪xyz 0 0 1, xyz 0 0 1⟫ = f 1 := by
      congr 1
      rw [inner_xyz]; norm_num
    have h1 : ∀ i : Fin 3, f ⟪xyz 0 0 1, ringPt a 0 i⟫ = f a := by
      intro i; congr 1; unfold ringPt; rw [inner_pole_polar]
    have h2 : ∀ i : Fin 3, f ⟪xyz 0 0 1, ringPt b θ i⟫ = f b := by
      intro i; congr 1; unfold ringPt; rw [inner_pole_polar]
    simp only [h0, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hlo : ∀ i : Fin 3, ∑ j : Fin 7, f ⟪W (lo3 i), W j⟫ =
      f 1 + f a + 2 * f ((3 * a ^ 2 - 1) / 2) + ∑ j : Fin 3, f (crossRing 3 a b θ j) := by
    intro i
    rw [sum7_split]
    dsimp only [W]
    simp only [W0_eq, Wlo_eq, Whi_eq]
    have hp : f ⟪ringPt a 0 i, xyz 0 0 1⟫ = f a := by
      congr 1
      rw [real_inner_comm]
      unfold ringPt
      rw [inner_pole_polar]
    have hrow := row_ring ha2 0 i f
    have hac := across a b θ i f
    rw [hp]
    change f a + (∑ j : Fin 3, f ⟪ringPt a 0 i, ringPt a 0 j⟫) +
      (∑ j : Fin 3, f ⟪ringPt a 0 i, ringPt b θ j⟫) = _
    rw [hrow, hac]
    ring
  have hhi : ∀ i : Fin 3, ∑ j : Fin 7, f ⟪W (hi3 i), W j⟫ =
      f 1 + f b + 2 * f ((3 * b ^ 2 - 1) / 2) + ∑ j : Fin 3, f (crossRing 3 a b θ j) := by
    intro i
    rw [sum7_split]
    dsimp only [W]
    simp only [W0_eq, Wlo_eq, Whi_eq]
    have hp : f ⟪ringPt b θ i, xyz 0 0 1⟫ = f b := by
      congr 1
      rw [real_inner_comm]
      unfold ringPt
      rw [inner_pole_polar]
    have hrow := row_ring hb2 θ i f
    have hac := across_rev a b θ i f
    rw [hp]
    change f b + (∑ j : Fin 3, f ⟪ringPt b θ i, ringPt a 0 j⟫) +
      (∑ j : Fin 3, f ⟪ringPt b θ i, ringPt b θ j⟫) = _
    have hcomm : (∑ j : Fin 3, f ⟪ringPt b θ i, ringPt a 0 j⟫) =
        ∑ j : Fin 3, f ⟪ringPt a 0 j, ringPt b θ i⟫ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
    rw [hcomm, hac, hrow]
    ring
  have hord := ordered W f
  simp only [hdiag] at hord
  rw [sum7_split] at hord
  change 2 * Energy (dot f) W =
    ((∑ j : Fin 7, f ⟪W 0, W j⟫) - f 1) +
      (∑ i : Fin 3, ((∑ j : Fin 7, f ⟪W (lo3 i), W j⟫) - f 1)) +
      (∑ i : Fin 3, ((∑ j : Fin 7, f ⟪W (hi3 i), W j⟫) - f 1)) at hord
  rw [hpole] at hord
  have hslo : (∑ i : Fin 3, ((∑ j : Fin 7, f ⟪W (lo3 i), W j⟫) - f 1)) =
      3 * (f a + 2 * f ((3 * a ^ 2 - 1) / 2) + ∑ j : Fin 3, f (crossRing 3 a b θ j)) := by
    simp_rw [hlo]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hshi : (∑ i : Fin 3, ((∑ j : Fin 7, f ⟪W (hi3 i), W j⟫) - f 1)) =
      3 * (f b + 2 * f ((3 * b ^ 2 - 1) / 2) + ∑ j : Fin 3, f (crossRing 3 a b θ j)) := by
    simp_rw [hhi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [hslo, hshi] at hord
  have : 2 * Energy (dot f) W =
      6 * (f a + f b + f ((3 * a ^ 2 - 1) / 2) + f ((3 * b ^ 2 - 1) / 2) +
        ∑ j : Fin 3, f (crossRing 3 a b θ j)) := by
    rw [hord]
    ring
  change 2 * Energy (dot f) (triangles7 a b θ) =
      6 * (f a + f b + f ((3 * a ^ 2 - 1) / 2) + f ((3 * b ^ 2 - 1) / 2) +
        ∑ j : Fin 3, f (crossRing 3 a b θ j)) at this
  linarith [this]


lemma crossRing_eq_inner_triangles7 (a b θ : ℝ) (j : Fin 3) :
    crossRing 3 a b θ j =
      ⟪triangles7 a b θ 1, triangles7 a b θ ⟨j.val + 4, by omega⟩⟫ := by
  unfold crossRing triangles7
  simp
  rw [polar_dot']
  ring_nf

lemma crossRing_lt_one_of_configuration {a b θ : ℝ}
    (hconf : Configuration (triangles7 a b θ)) (j : Fin 3) :
    crossRing 3 a b θ j < 1 := by
  rw [crossRing_eq_inner_triangles7]
  apply inner_lt_one_of_ne (hconf.2 _) (hconf.2 _)
  intro h
  have hij := hconf.1 h
  have hv := congrArg Fin.val hij
  simp at hv

set_option maxHeartbeats 800000 in
lemma triangles7_phase_eq {f : ℝ → ℝ} (hM444 : M444) (hf : Spectrum f) {a b θ : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) (hθ : θ ∈ Set.Icc 0 (Real.pi / 3))
    (hmin : Minimum (dot f) (triangles7 a b θ)) :
    θ = Real.pi / 3 := by
  by_contra hne
  have hθlt : θ < Real.pi / 3 := lt_of_le_of_ne hθ.2 hne
  have hcross : ∀ j : Fin 3, crossRing 3 a b θ j < 1 :=
    fun j => crossRing_lt_one_of_configuration hmin.1 j
  have hstrict := (hM444 3 a b θ f (by norm_num) ha hb hθ.1 hθlt hcross hf).1
  have hle := hmin.2 (triangles7 a b (Real.pi / 3)) (triangles7_configuration ha hb)
  rw [triangles7_energy_theta f ha.le hb.le,
    triangles7_energy_theta (f := f) (a := a) (b := b) (θ := Real.pi / 3) ha.le hb.le] at hle
  linarith [hstrict]


private def orient (a s h : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s h
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn, xyz] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn, xyz] <;> ring

private lemma orient_iso (a s h : ℝ) (hs : Sign s) (hh : Sign h) :
    ∃ Q : O, ∀ x, Q x = turn a s h x := by
  have iso : ∀ x : E, ‖orient a s h x‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rcases hs with rfl | rfl <;> rcases hh with rfl | rfl <;>
      simp [orient, turn, xyz, Fin.sum_univ_succ] <;>
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * (Real.sin_sq_add_cos_sq a)
  let Q : E →ₗᵢ[ℝ] E := ⟨orient a s h, iso⟩
  exact ⟨Q.toLinearIsometryEquiv rfl, fun _ => rfl⟩

lemma turn_polar (α z β : ℝ) : turn α 1 1 (polar z β) = polar z (α + β) := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_add, Real.sin_add] <;> ring

lemma turn_pole (α : ℝ) : turn α 1 1 (xyz 0 0 1) = xyz 0 0 1 := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [turn, xyz]

lemma polar_eq_of_cos_sin_eq (z α β : ℝ) (hc : Real.cos α = Real.cos β)
    (hs : Real.sin α = Real.sin β) : polar z α = polar z β := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [polar, xyz, hc, hs]

lemma polar_add_two_pi (z θ : ℝ) : polar z (θ + 2 * Real.pi) = polar z θ := by
  unfold polar
  simp [xyz, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma polar_sub_two_pi (z θ : ℝ) : polar z (θ - 2 * Real.pi) = polar z θ := by
  unfold polar
  simp [xyz, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private def swapPerm : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (fun i : Fin 7 => ![0, 4, 5, 6, 2, 3, 1] i) (by decide)

lemma shape_triangles7_swap (a b : ℝ) :
    shape (triangles7 a b (Real.pi / 3)) = shape (triangles7 b a (Real.pi / 3)) := by
  obtain ⟨Q, hQ⟩ := orient_iso (-Real.pi / 3) 1 1 (Or.inl rfl) (Or.inl rfl)
  apply (shape_eq_iff _ _).mpr
  refine ⟨Q, swapPerm, ?_⟩
  intro i
  have hQi : Q (triangles7 b a (Real.pi / 3) (swapPerm i)) =
      turn (-Real.pi / 3) 1 1 (triangles7 b a (Real.pi / 3) (swapPerm i)) := hQ _
  rw [hQi]
  have hswap : ∀ j : Fin 7, swapPerm j = ![0, 4, 5, 6, 2, 3, 1] j := fun _ => rfl
  fin_cases i <;> simp [triangles7, swapPerm, hswap, turn_pole, turn_polar]
  all_goals norm_num
  all_goals
    apply polar_eq_of_cos_sin_eq
  all_goals
    ring_nf
  all_goals
    simp
  all_goals
    ring_nf


set_option maxHeartbeats 800000 in
lemma rectangle_of_minimum
    (hM443 : M443) (hM444 : M444) (hM448 : M448) (hM449 : M449) (hM450 : M450)
    (hM402 : M402) {f : ℝ → ℝ} (hf : Spectrum f) {X : Points 7}
    (hmin : Minimum (dot f) X) (hrot3 : rotOrder X 3) (hno5 : ¬ rotOrder X 5) :
    ∃ a b x, firstRingRoot x ∧ x < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69 ∧
      shape X = shape (triangles7 a (-b) (Real.pi / 3)) := by
  have hreal : Realizable X := realizable_of_spectrum_minimum hf hmin
  have hhigh : hasHigh X := ⟨3, by omega, hrot3⟩
  obtain ⟨_, a, b, θ, ha, hb, hθ, hsh⟩ := hM443.1 X hreal hhigh hno5
  have hminT : Minimum (dot f) (triangles7 a b θ) := minimum_of_shape_eq hmin hsh
  have hphase := triangles7_phase_eq hM444 hf ha hb hθ hminT
  subst hphase
  have hwide := wideRingBox_of_minimum hM402 hM448 hf ha hb hmin hsh
  rcases hwide with hwide | hwide
  · have hb' : |-b| < 1 := by simpa using hb
    have hsh' : shape X = shape (triangles7 a (-(-b)) (Real.pi / 3)) := by
      simpa using hsh
    obtain ⟨x, hxroot, hxlt, ha31, hb58, hb69⟩ :=
      strict_rectangle_root_of_shape hM449 hM450 hf ha hb' hwide hmin hsh'
    exact ⟨a, -b, x, hxroot, hxlt, ha31, hb58, hb69, hsh'⟩
  · have ha' : |-a| < 1 := by simpa using ha
    have hshswap : shape X = shape (triangles7 b a (Real.pi / 3)) := by
      rw [hsh, shape_triangles7_swap]
    have hsh' : shape X = shape (triangles7 b (-(-a)) (Real.pi / 3)) := by
      simpa using hshswap
    obtain ⟨x, hxroot, hxlt, hb31, ha58, ha69⟩ :=
      strict_rectangle_root_of_shape hM449 hM450 hf hb ha' hwide hmin hsh'
    exact ⟨b, -a, x, hxroot, hxlt, hb31, ha58, ha69, hsh'⟩

end Sphere.Proofs.M452Rect
