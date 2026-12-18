import SphereWork.M858.M3Shared

/-! Shared-cut height differential equations. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

lemma rotPoints_eq_X_on_V {X : Points 7} {U V : Finset (Fin 7)} {p : Fin 7}
    (hconf : Configuration X) (hpU : p ∈ U) (hpV : p ∈ V)
    (hinter : ∀ i, i ∈ U → i ∈ V → i = p) (θ : ℝ) :
    ∀ i ∈ V, rotPoints U (X p) θ X i = X i := by
  intro i hiV
  by_cases hiU : i ∈ U
  · have hip : i = p := hinter i hiU hiV
    subst hip
    rw [rotPoints_apply_in hpU, rotAxis_fixes (X i) (hconf.2 i) θ]
  · exact rotPoints_apply_out hiU

lemma vertical_eq_b_chord {X Y : Points 7} {p i : Fin 7} (hip : i ≠ p)
    {v : Points 7} {b : EdgeSpace 7} (hYp : Y p = X p)
    (hvp : v p = 0) (hvE : edgeVelocity Y v = b) :
    ⟪X p, v i⟫ = b (chordOf hip.symm) := by
  let e := chordOf hip.symm
  have heq : edgeD Y v e.val.1 e.val.2 = b e := by
    simpa [edgeVelocity] using congrFun hvE e
  rcases chordOf_or hip.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at heq
    unfold edgeD at heq
    rw [hvp, hYp] at heq
    simp only [inner_zero_left, zero_add] at heq
    exact heq
  · rw [h1, h2] at heq
    unfold edgeD at heq
    rw [hvp, hYp] at heq
    simp only [inner_zero_right, add_zero] at heq
    rw [real_inner_comm]
    exact heq

lemma inner_spin_combination_right {p x z : E} {h r s k : ℝ}
    (hform : z = h • p + (r / s) • (x - k • p)) :
    ⟪spin p z, x⟫ = 0 := by
  rw [hform]
  simp only [map_add, map_smul, spin_self, smul_zero, add_zero, map_sub,
    inner_add_left, real_inner_smul_left, inner_sub_left, inner_zero_left]
  rw [show ⟪spin p x, x⟫ = 0 by
    rw [real_inner_comm]; exact inner_spin_self_second p x]
  ring

lemma inner_spin_combination_left {p x z : E} {h r s k : ℝ}
    (hform : z = h • p + (r / s) • (x - k • p)) :
    ⟪z, spin p x⟫ = 0 := by
  rw [hform]
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, inner_spin_self_left p x, inner_spin_self_second p x,
    mul_zero, sub_zero, zero_mul, zero_add, add_zero]

lemma aligned_plus_relation {p y x wi v0 : E} {h k r s u v : ℝ}
    (hp : ⟪p, p⟫ = 1) (hy_unit : ⟪y, y⟫ = 1) (hx_unit : ⟪x, x⟫ = 1)
    (hpy : ⟪p, y⟫ = h) (hpx : ⟪p, x⟫ = k)
    (habs_y : h ^ 2 < 1) (habs_x : k ^ 2 < 1)
    (hr2 : r ^ 2 = 1 - h ^ 2) (hs2 : s ^ 2 = 1 - k ^ 2)
    (hs : s ≠ 0)
    (hform : y = h • p + (r / s) • (x - k • p))
    (hwitan : ⟪y, wi⟫ = 0) (hu : ⟪p, wi⟫ = u)
    (hv0tan : ⟪x, v0⟫ = 0) (hv : ⟪p, v0⟫ = v)
    (hcross : ⟪wi, x⟫ + ⟪y, v0⟫ = 0) :
    (k * u + h * v) - r * s * (h * u / (1 - h ^ 2) + k * v / (1 - k ^ 2)) = 0 := by
  have hr2ne : 1 - h ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hs2ne : 1 - k ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hpy_in : ⟪y, p⟫ = h := by rw [real_inner_comm p y, hpy]
  have hpx_in : ⟪x, p⟫ = k := by rw [real_inner_comm p x, hpx]
  have hyx : ⟪y, x⟫ = h * k + r * s := by
    rw [hform]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, hpx, hpx_in, hp, hpy, hpy_in, hx_unit]
    rw [show 1 - k * k = s ^ 2 by nlinarith [hs2]]
    field_simp [hs]
  obtain ⟨γ, hwi⟩ := velocity_decomp_axis (p := p) (x := y) (v := wi) hp hy_unit
    (by simpa [hpy] using habs_y) hwitan
  obtain ⟨δ, hv0⟩ := velocity_decomp_axis (p := p) (x := x) (v := v0) hp hx_unit
    (by simpa [hpx] using habs_x) hv0tan
  have hwi' : wi = (u / (1 - h ^ 2)) • (p - h • y) + γ • spin p y := by
    simpa [hpy, hu] using hwi
  have hv0' : v0 = (v / (1 - k ^ 2)) • (p - k • x) + δ • spin p x := by
    simpa [hpx, hv] using hv0
  rw [hwi', hv0'] at hcross
  have hsp1 : ⟪spin p y, x⟫ = 0 := inner_spin_combination_right hform
  have hsp2 : ⟪y, spin p x⟫ = 0 := inner_spin_combination_left hform
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, hpx, hpy, hp, hyx, hsp1, hsp2, mul_zero, add_zero,
    zero_add, zero_mul, sub_zero] at hcross
  -- hcross is linear equation; multiply by (1-h²)(1-k²)
  have hmul := congrArg (fun t : ℝ => t * (1 - h ^ 2) * (1 - k ^ 2)) hcross
  field_simp [hr2ne, hs2ne] at hmul
  rw [hpy_in] at hmul
  simp only [mul_zero] at hmul
  field_simp [hr2ne, hs2ne]
  nlinarith [hmul, hr2, hs2]

lemma inner_spin_minus_right {p x z : E} {h r s k : ℝ}
    (hform : z = h • p - (r / s) • (x - k • p)) :
    ⟪spin p z, x⟫ = 0 := by
  rw [hform]
  simp only [map_sub, map_smul, spin_self, smul_zero, sub_zero, map_sub,
    inner_sub_left, real_inner_smul_left, inner_sub_left, inner_zero_left]
  rw [show ⟪spin p x, x⟫ = 0 by
    rw [real_inner_comm]; exact inner_spin_self_second p x]
  ring

lemma inner_spin_minus_left {p x z : E} {h r s k : ℝ}
    (hform : z = h • p - (r / s) • (x - k • p)) :
    ⟪z, spin p x⟫ = 0 := by
  rw [hform]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, inner_spin_self_left p x, inner_spin_self_second p x,
    mul_zero, sub_zero, zero_mul, zero_add, add_zero]

lemma aligned_minus_relation {p y x wi v0 : E} {h k r s u v : ℝ}
    (hp : ⟪p, p⟫ = 1) (hy_unit : ⟪y, y⟫ = 1) (hx_unit : ⟪x, x⟫ = 1)
    (hpy : ⟪p, y⟫ = h) (hpx : ⟪p, x⟫ = k)
    (habs_y : h ^ 2 < 1) (habs_x : k ^ 2 < 1)
    (hr2 : r ^ 2 = 1 - h ^ 2) (hs2 : s ^ 2 = 1 - k ^ 2)
    (hs : s ≠ 0)
    (hform : y = h • p - (r / s) • (x - k • p))
    (hwitan : ⟪y, wi⟫ = 0) (hu : ⟪p, wi⟫ = u)
    (hv0tan : ⟪x, v0⟫ = 0) (hv : ⟪p, v0⟫ = v)
    (hcross : ⟪wi, x⟫ + ⟪y, v0⟫ = 0) :
    (k * u + h * v) + r * s * (h * u / (1 - h ^ 2) + k * v / (1 - k ^ 2)) = 0 := by
  have hr2ne : 1 - h ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hs2ne : 1 - k ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hpy_in : ⟪y, p⟫ = h := by rw [real_inner_comm p y, hpy]
  have hpx_in : ⟪x, p⟫ = k := by rw [real_inner_comm p x, hpx]
  have hyx : ⟪y, x⟫ = h * k - r * s := by
    rw [hform]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, hpx, hp, hpy, hpy_in, hx_unit]
    rw [show 1 - k * k = s ^ 2 by nlinarith [hs2]]
    field_simp [hs]
  obtain ⟨γ, hwi⟩ := velocity_decomp_axis (p := p) (x := y) (v := wi) hp hy_unit
    (by simpa [hpy] using habs_y) hwitan
  obtain ⟨δ, hv0⟩ := velocity_decomp_axis (p := p) (x := x) (v := v0) hp hx_unit
    (by simpa [hpx] using habs_x) hv0tan
  have hwi' : wi = (u / (1 - h ^ 2)) • (p - h • y) + γ • spin p y := by
    simpa [hpy, hu] using hwi
  have hv0' : v0 = (v / (1 - k ^ 2)) • (p - k • x) + δ • spin p x := by
    simpa [hpx, hv] using hv0
  rw [hwi', hv0'] at hcross
  have hsp1 : ⟪spin p y, x⟫ = 0 := inner_spin_minus_right hform
  have hsp2 : ⟪y, spin p x⟫ = 0 := inner_spin_minus_left hform
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, hpx, hpy, hp, hyx, hsp1, hsp2, mul_zero, add_zero,
    zero_add, zero_mul, sub_zero] at hcross
  have hmul := congrArg (fun t : ℝ => t * (1 - h ^ 2) * (1 - k ^ 2)) hcross
  field_simp [hr2ne, hs2ne] at hmul
  rw [hpy_in] at hmul
  simp only [mul_zero] at hmul
  field_simp [hr2ne, hs2ne]
  nlinarith [hmul, hr2, hs2]

lemma b_cross_chord_eq_zero {X : Points 7} {U V : Finset (Fin 7)} {p : Fin 7}
    (hinter : ∀ k, k ∈ U → k ∈ V → k = p)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    {b : EdgeSpace 7} (hbR : SupportsOn (repeatedEdges X) b)
    {i j : Fin 7} (hiU : i ∈ U) (hip : i ≠ p) (hjV : j ∈ V) (hjp : j ≠ p)
    (hij : i ≠ j) :
    b (chordOf hij) = 0 := by
  apply hbR
  intro heR
  rcases hsplitR _ heR with hU | hV
  · change (chordOf hij).val.1 ∈ U ∧ (chordOf hij).val.2 ∈ U at hU
    rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hU; exact hjp (hinter j hU.2 hjV)
    · rw [h1, h2] at hU; exact hjp (hinter j hU.1 hjV)
  · change (chordOf hij).val.1 ∈ V ∧ (chordOf hij).val.2 ∈ V at hV
    rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hV; exact hip (hinter i hiU hV.1)
    · rw [h1, h2] at hV; exact hip (hinter i hiU hV.2)

lemma inner_sub_sq_formula {p x : E} {h : ℝ}
    (hp : ⟪p, p⟫ = 1) (hx : ⟪x, x⟫ = 1) (hpx : ⟪p, x⟫ = h) :
    ⟪x - h • p, x - h • p⟫ = 1 - h ^ 2 := by
  have hxp : ⟪x, p⟫ = h := by rw [real_inner_comm p x]; exact hpx
  have h1 : ⟪x - h • p, x - h • p⟫ =
      ⟪x, x⟫ - h * ⟪p, x⟫ - h * ⟪x, p⟫ + h ^ 2 * ⟪p, p⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]; ring
  rw [h1, hx, hp, hpx, hxp]; ring

lemma y_sign_height {p x : E} {h k r s : ℝ}
    (hp : ⟪p, p⟫ = 1) (hpx : ⟪p, x⟫ = k)
    (y : E) (hform : y = h • p + (r / s) • (x - k • p)) :
    ⟪p, y⟫ = h := by
  rw [hform]
  simp only [inner_add_right, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, hp, hpx]
  ring

lemma y_sign_unit {p x y : E} {h k r s : ℝ}
    (hp : ⟪p, p⟫ = 1) (hx : ⟪x, x⟫ = 1) (hpx : ⟪p, x⟫ = k)
    (hr2 : r ^ 2 = 1 - h ^ 2) (hs2 : s ^ 2 = 1 - k ^ 2) (hs : s ≠ 0)
    (hform : y = h • p + (r / s) • (x - k • p)) :
    ⟪y, y⟫ = 1 := by
  have hxp : ⟪x, p⟫ = k := by rw [real_inner_comm p x]; exact hpx
  have hxh := inner_sub_sq_formula hp hx hpx
  rw [hform]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, hp, hxp, hpx, hxh]
  field_simp [hs]
  nlinarith [hr2, hs2]

lemma shared_pair_equations {X : Points 7} (hconf : Configuration X)
    {U V : Finset (Fin 7)} {p : Fin 7}
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hinter : ∀ k, k ∈ U → k ∈ V → k = p)
    (hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (hbR : SupportsOn (repeatedEdges X) b)
    (hall : ∀ θ : ℝ, b ∈ gramTangent (rotPoints U (X p) θ X))
    {v0 : Points 7} (hv0tan : Tangent X v0) (hv0E : edgeVelocity X v0 = b)
    (hv0p : v0 p = 0)
    {i j : Fin 7} (hiU : i ∈ U) (hip : i ≠ p) (hjV : j ∈ V) (hjp : j ≠ p)
    (habs_i : |⟪X p, X i⟫| < 1) (habs_j : |⟪X p, X j⟫| < 1) :
    let h := ⟪X p, X i⟫
    let k := ⟪X p, X j⟫
    (k * ⟪X p, v0 i⟫ + h * ⟪X p, v0 j⟫ = 0) ∧
    (h * ⟪X p, v0 i⟫ / (1 - h ^ 2) + k * ⟪X p, v0 j⟫ / (1 - k ^ 2) = 0) := by
  classical
  set h : ℝ := ⟪X p, X i⟫
  set k : ℝ := ⟪X p, X j⟫
  have hpnorm : ‖X p‖ = 1 := hconf.2 p
  have hpinner : ⟪X p, X p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hpnorm]; norm_num
  have hXi_unit : ⟪X i, X i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hconf.2 i]; norm_num
  have hXj_unit : ⟪X j, X j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hconf.2 j]; norm_num
  have habs_i_sq : h ^ 2 < 1 := by
    have h1 : |h| < 1 := habs_i
    nlinarith [abs_nonneg h, sq_abs h]
  have habs_j_sq : k ^ 2 < 1 := by
    have h1 : |k| < 1 := habs_j
    nlinarith [abs_nonneg k, sq_abs k]
  have hr2pos : 0 < 1 - h ^ 2 := by linarith
  have hs2pos : 0 < 1 - k ^ 2 := by linarith
  set r : ℝ := Real.sqrt (1 - h ^ 2)
  set s : ℝ := Real.sqrt (1 - k ^ 2)
  have hr2 : r ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (le_of_lt hr2pos)
  have hs2 : s ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (le_of_lt hs2pos)
  have hr : r ≠ 0 := by
    intro h0; rw [h0] at hr2; norm_num at hr2; linarith
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at hs2; norm_num at hs2; linarith
  have hij : i ≠ j := by
    intro hEq
    exact hip (hinter i hiU (hEq ▸ hjV))
  -- common setup for the aligned/anti-aligned rotation
  have aligned_eq (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      let y : E := h • X p + (ε * (r / s)) • (X j - k • X p)
      ((k * ⟪X p, v0 i⟫ + h * ⟪X p, v0 j⟫) -
        ε * r * s * (h * ⟪X p, v0 i⟫ / (1 - h ^ 2) +
          k * ⟪X p, v0 j⟫ / (1 - k ^ 2)) = 0) := by
    intro y
    have hform : y = h • X p + (ε * (r / s)) • (X j - k • X p) := rfl
    have hr2' : (ε * r) ^ 2 = 1 - h ^ 2 := by
      rcases hε with rfl | rfl <;> nlinarith [hr2]
    have hform' : y = h • X p + ((ε * r) / s) • (X j - k • X p) := by
      rw [hform]; congr 1; ring
    have hy_unit : ⟪y, y⟫ = 1 :=
      y_sign_unit hpinner hXj_unit rfl hr2' hs2 hs hform'
    have hpy : ⟪X p, y⟫ = h := y_sign_height hpinner rfl y hform'
    have hrot := exists_rotAxis_eq_of_same_height hpinner hXi_unit hy_unit
      hpy.symm (by simpa [h] using habs_i_sq)
    obtain ⟨θ, hθ⟩ := hrot
    let Y : Points 7 := rotPoints U (X p) θ X
    have hYi : Y i = y := by
      dsimp [Y]
      rw [rotPoints_apply_in hiU]
      exact hθ
    have hYV : ∀ l ∈ V, Y l = X l := fun l hl => rotPoints_eq_X_on_V hconf hpU hpV hinter θ l hl
    have hYp : Y p = X p := by
      dsimp [Y]
      rw [rotPoints_apply_in hpU, rotAxis_fixes (X p) hpnorm θ]
    have hbY : b ∈ gramTangent Y := hall θ
    obtain ⟨vQ, hvQtan, hvQE⟩ := exists_velocity_of_mem_gramTangent hbY
    obtain ⟨w, hwtan, hwE, hwV⟩ := normalize_velocity_on_V (U := U) hspanV hYV
      hvQtan hv0tan hvQE hv0E
    have hwp : w p = 0 := by rw [hwV p hpV]; exact hv0p
    have hwj : w j = v0 j := hwV j hjV
    have hu_eq : ⟪X p, w i⟫ = ⟪X p, v0 i⟫ := by
      have h1 := vertical_eq_b_chord (X := X) (Y := Y) (p := p) (i := i) hip hYp hwp hwE
      have h2 := vertical_eq_b_chord (X := X) (Y := X) (p := p) (i := i) hip rfl hv0p hv0E
      exact h1.trans h2.symm
    have hbz : b (chordOf hij) = 0 :=
      b_cross_chord_eq_zero hinter hsplitR hbR hiU hip hjV hjp hij
    have hcross : ⟪w i, X j⟫ + ⟪y, v0 j⟫ = 0 := by
      let e := chordOf hij
      have heq : edgeD Y w e.val.1 e.val.2 = b e := by
        simpa [edgeVelocity] using congrFun hwE e
      rw [hbz] at heq
      rcases chordOf_or hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at heq
        unfold edgeD at heq
        rw [hYV j hjV, hwj, hYi] at heq
        exact heq
      · rw [h1, h2] at heq
        unfold edgeD at heq
        rw [hwj, hYV j hjV, hYi] at heq
        linarith [real_inner_comm (v0 j) y, real_inner_comm (X j) (w i)]
    -- apply the aligned relation (works for ε = ±1 by extending the hform)
    have hwi_tan : ⟪y, w i⟫ = 0 := by
      rw [← hYi]; exact hwtan i
    have hv0_tan : ⟪X j, v0 j⟫ = 0 := hv0tan j
    have key := aligned_plus_relation (p := X p) (y := y) (x := X j)
      (wi := w i) (v0 := v0 j) (h := h) (k := k) (r := ε * r) (s := s)
      (u := ⟪X p, v0 i⟫) (v := ⟪X p, v0 j⟫)
      hpinner hy_unit hXj_unit hpy rfl habs_i_sq habs_j_sq hr2' hs2 hs
      hform' hwi_tan hu_eq hv0_tan rfl hcross
    -- key: A - (εr)s B = 0, which is exactly the claim
    have hkey : (k * ⟪X p, v0 i⟫ + h * ⟪X p, v0 j⟫) -
        ε * r * s * (h * ⟪X p, v0 i⟫ / (1 - h ^ 2) +
          k * ⟪X p, v0 j⟫ / (1 - k ^ 2)) = 0 := by
      convert key using 2 <;> ring
    exact hkey
  have hplus := aligned_eq 1 (Or.inl rfl)
  have hminus := aligned_eq (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, neg_mul, sub_neg_eq_add] at hplus hminus
  constructor
  · linarith
  · have hB : r * s * (h * ⟪X p, v0 i⟫ / (1 - h ^ 2) +
        k * ⟪X p, v0 j⟫ / (1 - k ^ 2)) = 0 := by linarith
    exact (mul_eq_zero.mp hB).resolve_left (mul_ne_zero hr hs)

end Sphere.Proofs.M858Work
