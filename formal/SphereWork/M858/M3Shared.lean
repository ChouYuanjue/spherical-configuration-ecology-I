import SphereWork.M858.M3Cut

/-! Shared-cut (cut vertex) geometry: orthogonal decomposition, rotation alignment,
    and the height differential equations. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-! ### Orthogonal decompositions in three-space -/

lemma eq_zero_of_orthogonal_three {a b c z : E}
    (ha : ⟪a, a⟫ ≠ 0) (hb : ⟪b, b⟫ ≠ 0) (hc : ⟪c, c⟫ ≠ 0)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (hza : ⟪z, a⟫ = 0) (hzb : ⟪z, b⟫ = 0) (hzc : ⟪z, c⟫ = 0) : z = 0 := by
  by_contra hz
  let v : Fin 4 → E := ![a, b, c, z]
  have hself (i : Fin 4) : ⟪v i, v i⟫ ≠ 0 := by
    fin_cases i
    · simpa [v] using ha
    · simpa [v] using hb
    · simpa [v] using hc
    · simp only [v, Matrix.cons_val_three]
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hv_ne (i : Fin 4) : v i ≠ 0 := fun h => hself i (by simp [h])
  have horth (i j : Fin 4) (hij : i ≠ j) : ⟪v i, v j⟫ = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [v, real_inner_comm]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    intro j
    have hsum := congrArg (fun x : E => ⟪x, v j⟫) hg
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hsum
    have hsingle : ∑ i : Fin 4, g i * ⟪v i, v j⟫ = g j * ⟪v j, v j⟫ := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij; rw [horth i j hij, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle] at hsum
    have hnorm : ⟪v j, v j⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv_ne j))
    exact (mul_eq_zero.mp hsum).resolve_right hnorm
  have hle := hli.fintype_card_le_finrank (R := ℝ) (M := E)
  have hcard : Fintype.card (Fin 4) = 4 := by simp
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  rw [hcard, hfin] at hle
  norm_num at hle


lemma decompose_orthogonal_triple {a b c : E}
    (ha : ⟪a, a⟫ ≠ 0) (hb : ⟪b, b⟫ ≠ 0) (hc : ⟪c, c⟫ ≠ 0)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) (z : E) :
    z = (⟪a, z⟫ / ⟪a, a⟫) • a + (⟪b, z⟫ / ⟪b, b⟫) • b +
      (⟪c, z⟫ / ⟪c, c⟫) • c := by
  let z0 : E := (⟪a, z⟫ / ⟪a, a⟫) • a + (⟪b, z⟫ / ⟪b, b⟫) • b +
      (⟪c, z⟫ / ⟪c, c⟫) • c
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hza : ⟪z - z0, a⟫ = 0 := by
    have hz0 : ⟪z0, a⟫ = ⟪a, z⟫ := by
      simp only [z0, inner_add_left, real_inner_smul_left, hba, hca, mul_zero,
        add_zero]
      exact div_mul_cancel₀ _ ha
    rw [inner_sub_left, hz0, real_inner_comm z a, sub_self]
  have hzb : ⟪z - z0, b⟫ = 0 := by
    have hz0 : ⟪z0, b⟫ = ⟪b, z⟫ := by
      simp only [z0, inner_add_left, real_inner_smul_left, hab, hcb, mul_zero,
        zero_add, add_zero]
      exact div_mul_cancel₀ _ hb
    rw [inner_sub_left, hz0, real_inner_comm z b, sub_self]
  have hzc : ⟪z - z0, c⟫ = 0 := by
    have hz0 : ⟪z0, c⟫ = ⟪c, z⟫ := by
      simp only [z0, inner_add_left, real_inner_smul_left, hac, hbc, mul_zero,
        zero_add, add_zero]
      exact div_mul_cancel₀ _ hc
    rw [inner_sub_left, hz0, real_inner_comm z c, sub_self]
  have hzero : z - z0 = 0 :=
    eq_zero_of_orthogonal_three ha hb hc hab hac hbc hza hzb hzc
  exact sub_eq_zero.mp hzero

lemma inner_spin_self_second (p x : E) : ⟪x, spin p x⟫ = 0 := by
  have h1 := skew_spin p x x
  have h2 : ⟪spin p x, x⟫ = ⟪x, spin p x⟫ := real_inner_comm _ _
  linarith

/-- Decomposition of a tangent velocity at a unit point `x` into the component in the
plane spanned by the pole `p` and `x`, and the azimuthal component along `spin p x`. -/
lemma velocity_decomp_axis {p x v : E} (hp : ⟪p, p⟫ = 1) (hx : ⟪x, x⟫ = 1)
    (habs : ⟪p, x⟫ ^ 2 < 1) (hvx : ⟪x, v⟫ = 0) :
    ∃ γ : ℝ, v = (⟪p, v⟫ / (1 - ⟪p, x⟫ ^ 2)) • (p - ⟪p, x⟫ • x) + γ • spin p x := by
  set h : ℝ := ⟪p, x⟫
  have hr2 : 0 < 1 - h ^ 2 := by linarith
  have hr2ne : 1 - h ^ 2 ≠ 0 := ne_of_gt hr2
  let xh : E := x - h • p
  have hpx : ⟪x, p⟫ = h := by rw [← real_inner_comm x p]
  have hxh_inner : ⟪xh, xh⟫ = 1 - h ^ 2 := by
    have h1 : ⟪xh, xh⟫ = ⟪x, x⟫ - h * ⟪p, x⟫ - h * ⟪x, p⟫ + h ^ 2 * ⟪p, p⟫ := by
      simp only [xh, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [h1, hx, hp, show ⟪p, x⟫ = h from rfl, hpx]
    ring
  have hpxh : ⟪p, xh⟫ = 0 := by
    simp only [xh, inner_sub_right, real_inner_smul_right, hp]
    rw [show ⟪p, x⟫ = h from rfl]
    ring
  have hxh_ne : ⟪xh, xh⟫ ≠ 0 := by rw [hxh_inner]; exact hr2ne
  have hpp : ⟪p, p⟫ ≠ 0 := by rw [hp]; norm_num
  have hspin_self : ⟪spin p xh, spin p xh⟫ = 1 - h ^ 2 := by
    rw [spin_dot_spin, hp, hxh_inner, hpxh]
    ring
  have hspin_ne : ⟪spin p xh, spin p xh⟫ ≠ 0 := by rw [hspin_self]; exact hr2ne
  have hp_spin : ⟪p, spin p xh⟫ = 0 := inner_spin_self_left p xh
  have hx_spin : ⟪xh, spin p xh⟫ = 0 := inner_spin_self_second p xh
  have hdecomp := decompose_orthogonal_triple hpp hxh_ne hspin_ne hpxh hp_spin hx_spin v
  have hxh_v : ⟪xh, v⟫ = -h * ⟪p, v⟫ := by
    simp only [xh, inner_sub_left, real_inner_smul_left, hvx]
    ring
  have hspin_v : ⟪spin p xh, v⟫ = ⟪spin p x, v⟫ := by
    have hspinxh : spin p xh = spin p x := by
      simp only [xh, map_sub, map_smul, spin_self, smul_zero, sub_zero]
    rw [hspinxh]
  have hdecomp' : v = (⟪p, v⟫ / 1) • p + (⟪xh, v⟫ / (1 - h ^ 2)) • xh +
      (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p xh := by
    simpa only [hp, hxh_inner, hspin_self, hspin_v, div_one] using hdecomp
  refine ⟨⟪spin p x, v⟫ / (1 - h ^ 2), ?_⟩
  have hmid : (⟪p, v⟫ / 1) • p + (⟪xh, v⟫ / (1 - h ^ 2)) • xh +
      (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p xh =
      (⟪p, v⟫ / 1) • p + (-h * ⟪p, v⟫ / (1 - h ^ 2)) • xh +
      (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p xh := by
    rw [hxh_v]
  have hpc : p - h • x = (1 - h ^ 2) • p + (-h) • xh := by
    simp only [xh]
    module
  have hspin_eq : spin p xh = spin p x := by
    simp only [xh, map_sub, map_smul, spin_self, smul_zero, sub_zero]
  have hcoef : (⟪p, v⟫ / 1) • p + (-h * ⟪p, v⟫ / (1 - h ^ 2)) • xh +
      (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p xh =
      (⟪p, v⟫ / (1 - h ^ 2)) • (p - h • x) +
        (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p x := by
    rw [hpc, hspin_eq, smul_add, smul_smul, smul_smul]
    have h1 : (⟪p, v⟫ / (1 - h ^ 2)) * (1 - h ^ 2) = ⟪p, v⟫ :=
      div_mul_cancel₀ _ hr2ne
    have h2 : (⟪p, v⟫ / (1 - h ^ 2)) * (-h) = -h * ⟪p, v⟫ / (1 - h ^ 2) := by ring
    rw [h1, h2]
    module
  calc
    v = (⟪p, v⟫ / 1) • p + (⟪xh, v⟫ / (1 - h ^ 2)) • xh +
        (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p xh := hdecomp'
    _ = (⟪p, v⟫ / 1) • p + (-h * ⟪p, v⟫ / (1 - h ^ 2)) • xh +
        (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p xh := hmid
    _ = (⟪p, v⟫ / (1 - h ^ 2)) • (p - h • x) +
        (⟪spin p x, v⟫ / (1 - h ^ 2)) • spin p x := hcoef

/-- Two unit vectors with the same inner product with a unit pole are related by an
axis rotation about the pole. -/
lemma exists_rotAxis_eq_of_same_height {p x y : E} (hp : ⟪p, p⟫ = 1)
    (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1)
    (hxy : ⟪p, x⟫ = ⟪p, y⟫) (habs : ⟪p, x⟫ ^ 2 < 1) :
    ∃ θ : ℝ, rotAxis p θ x = y := by
  set h : ℝ := ⟪p, x⟫
  have hr2pos : 0 < 1 - h ^ 2 := by linarith
  have hr2ne : 1 - h ^ 2 ≠ 0 := ne_of_gt hr2pos
  have hpy : ⟪p, y⟫ = h := hxy.symm
  have hxp : ⟪x, p⟫ = h := by rw [← real_inner_comm x p]
  let xh : E := x - h • p
  let yh : E := y - h • p
  have hxh : ⟪xh, xh⟫ = 1 - h ^ 2 := by
    have h1 : ⟪xh, xh⟫ = ⟪x, x⟫ - h * ⟪p, x⟫ - h * ⟪x, p⟫ + h ^ 2 * ⟪p, p⟫ := by
      simp only [xh, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]; ring
    rw [h1, hx, hp, show ⟪p, x⟫ = h from rfl, hxp]; ring
  have hyh : ⟪yh, yh⟫ = 1 - h ^ 2 := by
    have hyp : ⟪y, p⟫ = h := by rw [← real_inner_comm y p]; exact hpy
    have h1 : ⟪yh, yh⟫ = ⟪y, y⟫ - h * ⟪p, y⟫ - h * ⟪y, p⟫ + h ^ 2 * ⟪p, p⟫ := by
      simp only [yh, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]; ring
    rw [h1, hy, hp, hpy, hyp]; ring
  have hpxh : ⟪p, xh⟫ = 0 := by
    simp only [xh, inner_sub_right, real_inner_smul_right, hp]
    rw [show ⟪p, x⟫ = h from rfl]; ring
  have hpyh : ⟪p, yh⟫ = 0 := by
    simp only [yh, inner_sub_right, real_inner_smul_right, hp, hpy]; ring
  have hxh_ne : ⟪xh, xh⟫ ≠ 0 := by rw [hxh]; exact hr2ne
  have hspin : ⟪spin p xh, spin p xh⟫ = 1 - h ^ 2 := by
    rw [spin_dot_spin, hp, hxh, hpxh]; ring
  have hspin_ne : ⟪spin p xh, spin p xh⟫ ≠ 0 := by rw [hspin]; exact hr2ne
  have hpp : ⟪p, p⟫ ≠ 0 := by rw [hp]; norm_num
  have hp_spin : ⟪p, spin p xh⟫ = 0 := inner_spin_self_left p xh
  have hx_spin : ⟪xh, spin p xh⟫ = 0 := inner_spin_self_second p xh
  have hdecomp := decompose_orthogonal_triple hpp hxh_ne hspin_ne hpxh hp_spin hx_spin yh
  set c : ℝ := ⟪xh, yh⟫ / (1 - h ^ 2)
  set d : ℝ := ⟪spin p xh, yh⟫ / (1 - h ^ 2)
  have hyh_eq : yh = c • xh + d • spin p xh := by
    rw [hdecomp, hp, hxh, hspin, hpyh]
    simp [c, d]
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have hcalc : ⟪c • xh + d • spin p xh, c • xh + d • spin p xh⟫ =
        c ^ 2 * (1 - h ^ 2) + d ^ 2 * (1 - h ^ 2) := by
      have hcross1 : ⟪xh, spin p xh⟫ = 0 := hx_spin
      have hcross2 : ⟪spin p xh, xh⟫ = 0 := by rw [real_inner_comm]; exact hx_spin
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hxh, hspin, hcross1, hcross2, mul_zero, add_zero, zero_add]
      ring
    have hnorm : ⟪yh, yh⟫ = 1 - h ^ 2 := hyh
    rw [hyh_eq, hcalc] at hnorm
    have hmul : (c ^ 2 + d ^ 2) * (1 - h ^ 2) = 1 - h ^ 2 := by
      linarith
    have hmul' : (c ^ 2 + d ^ 2) * (1 - h ^ 2) = 1 * (1 - h ^ 2) := by
      linarith
    exact mul_right_cancel₀ hr2ne hmul'
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq hcd
  refine ⟨θ, ?_⟩
  have hx_eq : x = xh + h • p := by simp [xh]
  have hspin_lin : spin p x = spin p xh := by
    simp only [xh, map_sub, map_smul, spin_self, smul_zero, sub_zero]
  have hrot : rotAxis p θ x = c • xh + d • spin p xh + h • p := by
    rw [rotAxis_apply, hcos, hsin, show ⟪p, x⟫ = h from rfl]
    have hxeq : x = xh + h • p := by simp [xh]
    rw [hxeq]
    simp only [map_add, map_smul, spin_self, smul_zero, add_zero]
    module
  rw [hrot]
  have hy_eq : y = yh + h • p := by simp [yh]
  rw [hy_eq, hyh_eq]

lemma spin_spin_self {p x : E} (hp : ⟪p, p⟫ = 1) :
    spin p (spin p x) = ⟪p, x⟫ • p - x := by
  have h := spin_spin_apply p x
  have hanti : spin p (spin p x) = - spin (spin p x) p := spin_antisymm p (spin p x)
  rw [hanti, h, hp]
  module


lemma at_most_one_trig_zero {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∀ θ1 θ2 : ℝ, θ1 ∈ Set.Ioo (0 : ℝ) Real.pi → θ2 ∈ Set.Ioo (0 : ℝ) Real.pi →
      A * Real.cos θ1 + B * Real.sin θ1 = 0 →
      A * Real.cos θ2 + B * Real.sin θ2 = 0 → θ1 = θ2 := by
  intro θ1 θ2 h1 h2 hg1 hg2
  have h1eq : B * (Real.cos θ1 * Real.sin θ2 - Real.cos θ2 * Real.sin θ1) = 0 := by
    linear_combination Real.cos θ1 * hg2 - Real.cos θ2 * hg1
  have h2eq : A * (Real.sin θ1 * Real.cos θ2 - Real.sin θ2 * Real.cos θ1) = 0 := by
    linear_combination Real.sin θ1 * hg2 - Real.sin θ2 * hg1
  have hD : Real.sin (θ2 - θ1) = 0 := by
    rw [Real.sin_sub]
    rcases hAB with hA | hB
    · have : Real.sin θ1 * Real.cos θ2 - Real.sin θ2 * Real.cos θ1 = 0 :=
        (mul_eq_zero.mp h2eq).resolve_left hA
      linarith
    · have : Real.cos θ1 * Real.sin θ2 - Real.cos θ2 * Real.sin θ1 = 0 :=
        (mul_eq_zero.mp h1eq).resolve_left hB
      linarith
  rcases h1 with ⟨h10, h1π⟩
  rcases h2 with ⟨h20, h2π⟩
  have hlt1 : -Real.pi < θ2 - θ1 := by linarith
  have hlt2 : θ2 - θ1 < Real.pi := by linarith
  have := (Real.sin_eq_zero_iff_of_lt_of_lt hlt1 hlt2).mp hD
  linarith

lemma trig_form_spin_rot {p x : E} (hp : ⟪p, p⟫ = 1) (θ : ℝ) :
    spin p (rotAxis p θ x) =
      Real.cos θ • spin p x + Real.sin θ • (⟪p, x⟫ • p - x) := by
  rw [rotAxis_apply]
  simp only [map_add, map_smul, spin_self, smul_zero, add_zero]
  rw [spin_spin_self hp]

lemma coeff_pair_ne_zero {p x y : E} (hp : ⟪p, p⟫ = 1) (hx : ⟪x, x⟫ = 1)
    (hy : ⟪y, y⟫ = 1) (hxabs : ⟪p, x⟫ ^ 2 < 1) (hyabs : ⟪p, y⟫ ^ 2 < 1) :
    ¬ (⟪spin p x, y⟫ = 0 ∧ ⟪⟪p, x⟫ • p - x, y⟫ = 0) := by
  rintro ⟨hA, hB⟩
  set h : ℝ := ⟪p, x⟫
  set k : ℝ := ⟪p, y⟫
  let xh : E := x - h • p
  let yh : E := y - k • p
  have hr2 : 1 - h ^ 2 ≠ 0 := by
    have : 0 < 1 - h ^ 2 := by linarith
    exact ne_of_gt this
  have hxh_inner : ⟪xh, xh⟫ = 1 - h ^ 2 := by
    have h1 : ⟪xh, xh⟫ = ⟪x, x⟫ - h * ⟪p, x⟫ - h * ⟪x, p⟫ + h ^ 2 * ⟪p, p⟫ := by
      simp only [xh, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]; ring
    have hxp : ⟪x, p⟫ = h := by rw [← real_inner_comm x p]
    rw [h1, hx, hp, show ⟪p, x⟫ = h from rfl, hxp]; ring
  have hxh_ne : ⟪xh, xh⟫ ≠ 0 := by rw [hxh_inner]; exact hr2
  have hpp : ⟪p, p⟫ ≠ 0 := by rw [hp]; norm_num
  have hpxh : ⟪p, xh⟫ = 0 := by
    simp only [xh, inner_sub_right, real_inner_smul_right, hp]
    rw [show ⟪p, x⟫ = h from rfl]; ring
  have hspin : ⟪spin p xh, spin p xh⟫ = 1 - h ^ 2 := by
    rw [spin_dot_spin, hp, hxh_inner, hpxh]; ring
  have hspin_ne : ⟪spin p xh, spin p xh⟫ ≠ 0 := by rw [hspin]; exact hr2
  have hpyh : ⟪y, p⟫ = k := by rw [← real_inner_comm y p]
  have hyh_p : ⟪yh, p⟫ = 0 := by
    simp only [yh, inner_sub_left, real_inner_smul_left, hp, hpyh]; ring
  have hxh_y : ⟪xh, y⟫ = 0 := by
    have hneg : ⟪h • p - x, y⟫ = -⟪xh, y⟫ := by
      have : h • p - x = -xh := by simp [xh]
      rw [this, inner_neg_left]
    rw [hneg] at hB
    linarith
  have hyh_xh : ⟪yh, xh⟫ = 0 := by
    simp only [yh, inner_sub_left, real_inner_smul_left, hpxh, mul_zero, sub_zero]
    rw [real_inner_comm xh y]
    exact hxh_y
  have hyh_spin : ⟪yh, spin p xh⟫ = 0 := by
    have hspinxh : spin p xh = spin p x := by
      simp only [xh, map_sub, map_smul, spin_self, smul_zero, sub_zero]
    have hy_spin : ⟪y, spin p xh⟫ = 0 := by
      rw [hspinxh, ← real_inner_comm y (spin p x)]
      exact hA
    simp only [yh, inner_sub_left, real_inner_smul_left]
    rw [hy_spin, inner_spin_self_left p xh]
    ring
  have hp_spin : ⟪p, spin p xh⟫ = 0 := inner_spin_self_left p xh
  have hx_spin : ⟪xh, spin p xh⟫ = 0 := inner_spin_self_second p xh
  have hyh0 : yh = 0 := by
    apply eq_zero_of_orthogonal_three hpp hxh_ne hspin_ne hpxh hp_spin hx_spin
    · exact hyh_p
    · exact hyh_xh
    · exact hyh_spin
  have hy_eq : y = k • p := by
    have : y - k • p = 0 := hyh0
    exact sub_eq_zero.mp this
  have hk2 : k ^ 2 = 1 := by
    have h1 : ⟪y, y⟫ = k ^ 2 * ⟪p, p⟫ := by
      rw [hy_eq, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hy, hp] at h1
    linarith
  have : k ^ 2 < 1 := by simpa [k] using hyabs
  linarith

lemma exists_generic_rotAxis_angle {p : E} (hp : ‖p‖ = 1) {X : Points 7}
    (hXunit : ∀ i, ‖X i‖ = 1) (A B : Finset (Fin 7))
    (hA : ∀ i ∈ A, |⟪p, X i⟫| < 1) (hB : ∀ j ∈ B, |⟪p, X j⟫| < 1) :
    ∃ θ : ℝ, ∀ i ∈ A, ∀ j ∈ B,
      ⟪spin p (rotAxis p θ (X i)), X j⟫ ≠ 0 := by
  classical
  have hpinner : ⟪p, p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hXinner : ∀ i, ⟪X i, X i⟫ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hXunit i]; norm_num
  -- index pairs and their trigonometric coefficients
  let Idx := {q : Fin 7 × Fin 7 // q.1 ∈ A ∧ q.2 ∈ B}
  let Ac (q : Idx) : ℝ := ⟪spin p (X q.1.1), X q.1.2⟫
  let Bc (q : Idx) : ℝ := ⟪⟪p, X q.1.1⟫ • p - X q.1.1, X q.1.2⟫
  have hAB (q : Idx) : Ac q ≠ 0 ∨ Bc q ≠ 0 := by
    by_contra h
    push_neg at h
    have hxabs : ⟪p, X q.1.1⟫ ^ 2 < 1 := by
      have h1 := hA q.1.1 q.2.1
      nlinarith [abs_nonneg ⟪p, X q.1.1⟫, sq_abs ⟪p, X q.1.1⟫]
    have hyabs : ⟪p, X q.1.2⟫ ^ 2 < 1 := by
      have h1 := hB q.1.2 q.2.2
      nlinarith [abs_nonneg ⟪p, X q.1.2⟫, sq_abs ⟪p, X q.1.2⟫]
    exact coeff_pair_ne_zero hpinner (hXinner q.1.1) (hXinner q.1.2) hxabs hyabs
      ⟨h.1, h.2⟩
  let bad (q : Idx) : Set ℝ :=
    {θ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      Ac q * Real.cos θ + Bc q * Real.sin θ = 0}
  have hbad_fin (q : Idx) : (bad q).Finite := by
    apply Set.Subsingleton.finite
    intro θ1 h1 θ2 h2
    exact at_most_one_trig_zero (hAB q) θ1 θ2 h1.1 h2.1 h1.2 h2.2
  let Bad : Set ℝ := ⋃ q : Idx, bad q
  have hBad_fin : Bad.Finite := by
    apply Set.finite_iUnion
    intro q
    exact hbad_fin q
  have hIoo_inf : (Set.Ioo (0 : ℝ) Real.pi).Infinite := by
    apply Set.Ioo_infinite
    exact Real.pi_pos
  obtain ⟨θ0, hθ0mem, hθ0not⟩ := hIoo_inf.exists_notMem_finite hBad_fin
  refine ⟨θ0, ?_⟩
  intro i hi j hj
  let q : Idx := ⟨(i, j), hi, hj⟩
  by_contra hzero
  apply hθ0not
  refine Set.mem_iUnion.mpr ⟨q, ?_⟩
  refine ⟨hθ0mem, ?_⟩
  have htrig := trig_form_spin_rot (p := p) (x := X i) hpinner θ0
  have hinner := congrArg (fun z : E => ⟪z, X j⟫) htrig
  simp only [inner_add_left, real_inner_smul_left] at hinner
  have h1 : Real.cos θ0 * Ac q + Real.sin θ0 * Bc q = 0 := by
    simpa [Ac, Bc, q] using hinner.symm.trans hzero
  simpa [mul_comm] using h1

end Sphere.Proofs.M858Work
