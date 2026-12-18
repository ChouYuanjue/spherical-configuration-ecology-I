import SphereWork.M858.M3SharedEq
import SphereWork.M858.M3Equatorial

/-! Propagation of the shared-cut height equations and the equatorial contradiction. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

lemma pair_zero_of_abs_ne {h k u v : ℝ}
    (h1 : 1 - h ^ 2 ≠ 0) (h2 : 1 - k ^ 2 ≠ 0) (hne : |h| ≠ |k|)
    (e1 : k * u + h * v = 0)
    (e2 : h * u / (1 - h ^ 2) + k * v / (1 - k ^ 2) = 0) : u = 0 ∧ v = 0 := by
  have hsq : h ^ 2 ≠ k ^ 2 := by
    intro hEq
    apply hne
    have hnn : |h| ^ 2 = |k| ^ 2 := by
      rw [sq_abs, sq_abs]; exact hEq
    have ha : 0 ≤ |h| := abs_nonneg h
    have hb : 0 ≤ |k| := abs_nonneg k
    nlinarith
  have e2' : h * (1 - k ^ 2) * u + k * (1 - h ^ 2) * v = 0 := by
    have := congrArg (fun x : ℝ => x * (1 - h ^ 2) * (1 - k ^ 2)) e2
    field_simp [h1, h2] at this
    linarith
  have hcu : (k ^ 2 - h ^ 2) * u = 0 := by
    linear_combination k * (1 - h ^ 2) * e1 - h * e2'
  have hu : u = 0 := (mul_eq_zero.mp hcu).resolve_left (by intro h0; apply hsq; linarith)
  constructor
  · exact hu
  · rw [hu] at e1 e2
    simp only [mul_zero, zero_add] at e1
    have hkv : k * v = 0 := by
      have := congrArg (fun x : ℝ => x * (1 - h ^ 2) * (1 - k ^ 2)) e2
      field_simp [h1, h2] at this
      ring_nf at this
      have hfactor : -(h ^ 2 * k * v) + k * v = (1 - h ^ 2) * (k * v) := by ring
      rw [hfactor] at this
      exact (mul_eq_zero.mp this).resolve_left h1
    by_cases hk : k = 0
    · have hh : h ≠ 0 := by intro h0; apply hne; simp [hk, h0]
      exact (mul_eq_zero.mp e1).resolve_left hh
    · exact (mul_eq_zero.mp hkv).resolve_left hk

lemma propagate_heights_zero {U0 V0 : Finset (Fin 7)} {h k u v : Fin 7 → ℝ}
    (hpair : ∃ i ∈ U0, ∃ j ∈ V0, |h i| ≠ |k j|)
    (hU_nz : ∃ i ∈ U0, h i ≠ 0) (hV_nz : ∃ j ∈ V0, k j ≠ 0)
    (hUabs : ∀ i ∈ U0, 1 - h i ^ 2 ≠ 0) (hVabs : ∀ j ∈ V0, 1 - k j ^ 2 ≠ 0)
    (e1 : ∀ i ∈ U0, ∀ j ∈ V0, k j * u i + h i * v j = 0)
    (e2 : ∀ i ∈ U0, ∀ j ∈ V0,
      h i * u i / (1 - h i ^ 2) + k j * v j / (1 - k j ^ 2) = 0) :
    (∀ i ∈ U0, u i = 0) ∧ (∀ j ∈ V0, v j = 0) := by
  classical
  obtain ⟨i0, hi0U, j0, hj0V, hne⟩ := hpair
  obtain ⟨hu0, hv0⟩ := pair_zero_of_abs_ne (hUabs i0 hi0U) (hVabs j0 hj0V) hne
    (e1 i0 hi0U j0 hj0V) (e2 i0 hi0U j0 hj0V)
  rcases eq_or_ne (h i0) 0 with hhi0 | hhi0
  · have hkj0 : k j0 ≠ 0 := by
      intro hk0; apply hne; rw [hhi0, hk0, abs_zero]
    have huall : ∀ i ∈ U0, u i = 0 := by
      intro i hi
      have := e1 i hi j0 hj0V
      rw [hv0, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hkj0
    refine ⟨huall, ?_⟩
    intro j hj
    obtain ⟨i1, hi1U, hhi1⟩ := hU_nz
    have := e1 i1 hi1U j hj
    rw [huall i1 hi1U, mul_zero, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_left hhi1
  · have hvall : ∀ j ∈ V0, v j = 0 := by
      intro j hj
      have := e1 i0 hi0U j hj
      rw [hu0, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left hhi0
    refine ⟨?_, hvall⟩
    intro i hi
    obtain ⟨j1, hj1V, hkj1⟩ := hV_nz
    have := e1 i hi j1 hj1V
    rw [hvall j1 hj1V, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hkj1

lemma equatorial_u_zero {U0 V0 : Finset (Fin 7)} {h k u v : Fin 7 → ℝ}
    (hUzero : ∀ i ∈ U0, h i = 0) (hV_nz : ∃ j ∈ V0, k j ≠ 0)
    (e1 : ∀ i ∈ U0, ∀ j ∈ V0, k j * u i + h i * v j = 0) :
    ∀ i ∈ U0, u i = 0 := by
  intro i hi
  obtain ⟨j1, hj1V, hkj1⟩ := hV_nz
  have := e1 i hi j1 hj1V
  rw [hUzero i hi, zero_mul, add_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hkj1

lemma equatorial_chord_eq_zero {X : Points 7} (hconf : Configuration X)
    {U V : Finset (Fin 7)} {p i : Fin 7}
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hinter : ∀ k, k ∈ U → k ∈ V → k = p)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hiU : i ∈ U) (hip : i ≠ p)
    (hheights : ∀ q ∈ U, q ≠ p → ⟪X p, X q⟫ = 0)
    {n : EdgeSpace 7} (hn : NormalStress X n) (hsuppR : SupportsOn (repeatedEdges X) n) :
    n (chordOf hip.symm) = 0 := by
  classical
  have hsubsing : ∀ a b, a ∈ U → a ∈ V → b ∈ U → b ∈ V → a = b := by
    intro a b haU haV hbU hbV
    rw [hinter a haU haV, hinter b hbU hbV]
  have hblocks := normalStress_restrict_blocks hconf hsubsing hsplitR hn hsuppR
  have hnU : NormalStress X (restrictU U n) := hblocks.1
  have hrow : RowParallel X (restrictU U n) :=
    (normalStress_iff_rowParallel X _ hconf.2).mp hnU
  obtain ⟨c, hc⟩ := hrow i
  have hinner0 : ⟪X p, rowVec X (restrictU U n) i⟫ = 0 := by
    rw [hc, inner_smul_right, hheights i hiU hip, mul_zero]
  have hsum : ⟪X p, rowVec X (restrictU U n) i⟫ =
      ∑ q : Fin 7, symCoeff (restrictU U n) i q * ⟪X p, X q⟫ := by
    rw [rowVec, inner_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [real_inner_smul_right]
  rw [hsum] at hinner0
  have hsingle : (∑ q : Fin 7, symCoeff (restrictU U n) i q * ⟪X p, X q⟫) =
      symCoeff (restrictU U n) i p := by
    rw [Finset.sum_eq_single p]
    · have hpinner : ⟪X p, X p⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hconf.2 p]; norm_num
      rw [hpinner, mul_one]
    · intro q hq hqp
      by_cases hqU : q ∈ U
      · rw [hheights q hqU hqp, mul_zero]
      · have hnot : ¬ (i ∈ U ∧ q ∈ U) := fun h => hqU h.2
        rw [symCoeff_eq_zero_of_not_edgesIn (supportsOn_restrictU U n) hnot, zero_mul]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hsingle] at hinner0
  -- relate symCoeff to chord value
  have hchord : restrictU U n (chordOf hip.symm) = n (chordOf hip.symm) := by
    apply restrictU_apply_in
    rcases chordOf_or hip.symm with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2]; exact ⟨hpU, hiU⟩
    · rw [h1,h2]; exact ⟨hiU, hpU⟩
  have hsym : symCoeff (restrictU U n) i p = restrictU U n (chordOf hip.symm) := by
    unfold symCoeff chordOf
    by_cases hip' : i < p
    · have hpi' : ¬ p < i := by omega
      simp only [hip', hpi', dif_pos, dif_neg, ↓reduceDIte]
    · have hpi' : p < i := lt_of_le_of_ne (le_of_not_gt hip') (Ne.symm hip)
      simp only [hip', hpi', dif_pos, dif_neg, ↓reduceDIte]
  rw [hsym, hchord] at hinner0
  exact hinner0

lemma edgeD_add_velocity (X u v : Points 7) (i j : Fin 7) :
    edgeD X (u + v) i j = edgeD X u i j + edgeD X v i j := by
  unfold edgeD
  simp only [Pi.add_apply, inner_add_left, inner_add_right]
  ring

lemma exists_velocity_v0_p_zero {X : Points 7} (hconf : Configuration X)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (p : Fin 7) :
    ∃ v0 : Points 7, Tangent X v0 ∧ edgeVelocity X v0 = b ∧ v0 p = 0 := by
  obtain ⟨v, hvtan, hvE⟩ := exists_velocity_of_mem_gramTangent hbW
  have hw : ⟪X p, -v p⟫ = 0 := by
    rw [inner_neg_right, hvtan p, neg_zero]
  obtain ⟨S, hSskew, hSp⟩ := exists_skew_apply (u := X p) (w := -v p) (hconf.2 p) hw
  let v0 : Points 7 := v + fun i => S (X i)
  refine ⟨v0, ?_, ?_, ?_⟩
  · intro i
    simp only [v0, Pi.add_apply, inner_add_right]
    rw [hvtan i, zero_add, real_inner_comm]
    exact skew_inner_self_zero hSskew (X i)
  · funext e
    have h1 := congrFun hvE e
    have h2 : edgeD X (fun i => S (X i)) e.val.1 e.val.2 = 0 :=
      edgeD_skew_zero hSskew e.val.1 e.val.2
    change edgeD X (v + fun i => S (X i)) e.val.1 e.val.2 = b e
    rw [edgeD_add_velocity, h2, add_zero]
    simpa [edgeVelocity] using h1
  · simp only [v0, Pi.add_apply]
    rw [hSp, add_neg_cancel]

lemma horizontal_tangent_eq_smul_spin {p x v : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (habs : ⟪p, x⟫ ^ 2 < 1) (hvp : ⟪p, v⟫ = 0) (hvx : ⟪x, v⟫ = 0) :
    ∃ ω : ℝ, v = ω • spin p x := by
  have hpinner : ⟪p, p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hxinner : ⟪x, x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  obtain ⟨γ, hγ⟩ := velocity_decomp_axis (p := p) (x := x) (v := v) hpinner hxinner habs hvx
  refine ⟨γ, ?_⟩
  simpa [hvp] using hγ

lemma shared_non_equatorial_zero {X : Points 7}
    (hM855 : M855) (hsmall : smallSeven X)
    {U V : Finset (Fin 7)} {p : Fin 7}
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hcover : ∀ i, i ∈ U ∨ i ∈ V)
    (hinter : ∀ k, k ∈ U → k ∈ V → k = p)
    (hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hU0ne : (U.erase p).Nonempty) (hV0ne : (V.erase p).Nonempty)
    (hUne : ∃ i ∈ U.erase p, ⟪X p, X i⟫ ≠ 0)
    (hVne : ∃ j ∈ V.erase p, ⟪X p, X j⟫ ≠ 0)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (hbR : SupportsOn (repeatedEdges X) b)
    (hall : ∀ θ : ℝ, b ∈ gramTangent (rotPoints U (X p) θ X)) :
    b = 0 := by
  classical
  have hconf : Configuration X := hsmall.1
  have hpnorm : ‖X p‖ = 1 := hconf.2 p
  obtain ⟨v0, hv0tan, hv0E, hv0p⟩ := exists_velocity_v0_p_zero hconf hbW p
  let U0 : Finset (Fin 7) := U.erase p
  let V0 : Finset (Fin 7) := V.erase p
  have hmemU0 : ∀ i ∈ U0, i ∈ U ∧ i ≠ p := by
    intro i hi; exact ⟨Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi⟩
  have hmemV0 : ∀ j ∈ V0, j ∈ V ∧ j ≠ p := by
    intro j hj; exact ⟨Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
  have hUabs_lt : ∀ i ∈ U0, |⟪X p, X i⟫| < 1 := by
    intro i hi; obtain ⟨_, hip⟩ := hmemU0 i hi
    exact inner_abs_lt_one hM855 hsmall (Ne.symm hip)
  have hVabs_lt : ∀ j ∈ V0, |⟪X p, X j⟫| < 1 := by
    intro j hj; obtain ⟨_, hjp⟩ := hmemV0 j hj
    exact inner_abs_lt_one hM855 hsmall (Ne.symm hjp)
  let hh : Fin 7 → ℝ := fun i => ⟪X p, X i⟫
  let kk : Fin 7 → ℝ := fun j => ⟪X p, X j⟫
  let uu : Fin 7 → ℝ := fun i => ⟪X p, v0 i⟫
  let vv : Fin 7 → ℝ := fun j => ⟪X p, v0 j⟫
  have e1 : ∀ i ∈ U0, ∀ j ∈ V0, kk j * uu i + hh i * vv j = 0 := by
    intro i hi j hj
    obtain ⟨hiU, hip⟩ := hmemU0 i hi
    obtain ⟨hjV, hjp⟩ := hmemV0 j hj
    have hpair := (shared_pair_equations hconf hpU hpV hinter hspanV hsplitR hbW hbR
      hall hv0tan hv0E hv0p hiU hip hjV hjp (hUabs_lt i hi) (hVabs_lt j hj)).1
    simpa [hh, kk, uu, vv] using hpair
  have e2 : ∀ i ∈ U0, ∀ j ∈ V0,
      hh i * uu i / (1 - hh i ^ 2) + kk j * vv j / (1 - kk j ^ 2) = 0 := by
    intro i hi j hj
    obtain ⟨hiU, hip⟩ := hmemU0 i hi
    obtain ⟨hjV, hjp⟩ := hmemV0 j hj
    have hpair := (shared_pair_equations hconf hpU hpV hinter hspanV hsplitR hbW hbR
      hall hv0tan hv0E hv0p hiU hip hjV hjp (hUabs_lt i hi) (hVabs_lt j hj)).2
    simpa [hh, kk, uu, vv] using hpair
  have hpair_abs : ∃ i ∈ U0, ∃ j ∈ V0, |hh i| ≠ |kk j| := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨i0, hi0⟩ := hU0ne
    obtain ⟨j0, hj0⟩ := hV0ne
    let a : ℝ := |hh i0|
    have hbase : |hh i0| = |kk j0| := hnot i0 hi0 j0 hj0
    have ha : ∀ q : Fin 7, q ≠ p → |⟪X q, X p⟫| = a := by
      intro q hqp
      by_cases hqU : q ∈ U0
      · have hq := hnot q hqU j0 hj0
        have hcomm : |⟪X q, X p⟫| = |⟪X p, X q⟫| := by rw [real_inner_comm]
        calc |⟪X q, X p⟫| = |⟪X p, X q⟫| := hcomm
          _ = |hh q| := rfl
          _ = |kk j0| := hq
          _ = |hh i0| := hbase.symm
      · have hqU' : q ∉ U.erase p := hqU
        have hqV : q ∈ V0 := by
          refine Finset.mem_erase.mpr ⟨hqp, ?_⟩
          rcases hcover q with hU | hV
          · exact absurd (Finset.mem_erase.mpr ⟨hqp, hU⟩) hqU'
          · exact hV
        have hq := hnot i0 hi0 q hqV
        have hcomm : |⟪X q, X p⟫| = |⟪X p, X q⟫| := by rw [real_inner_comm]
        calc |⟪X q, X p⟫| = |⟪X p, X q⟫| := hcomm
          _ = |kk q| := rfl
          _ = |hh i0| := hq.symm
    exact six_abs_height_impossible hM855 hsmall p ha
  have hU_nz : ∃ i ∈ U0, hh i ≠ 0 := hUne
  have hV_nz : ∃ j ∈ V0, kk j ≠ 0 := hVne
  have hUabs : ∀ i ∈ U0, 1 - hh i ^ 2 ≠ 0 := by
    intro i hi
    have h := hUabs_lt i hi
    have hs : hh i ^ 2 < 1 := by
      have ha := abs_nonneg (hh i)
      have hsq := sq_abs (hh i)
      nlinarith
    exact ne_of_gt (by linarith)
  have hVabs : ∀ j ∈ V0, 1 - kk j ^ 2 ≠ 0 := by
    intro j hj
    have h := hVabs_lt j hj
    have hs : kk j ^ 2 < 1 := by
      have ha := abs_nonneg (kk j)
      have hsq := sq_abs (kk j)
      nlinarith
    exact ne_of_gt (by linarith)
  obtain ⟨hu_zero, hv_zero⟩ := propagate_heights_zero hpair_abs hU_nz hV_nz hUabs hVabs e1 e2
  -- choose a generic rotation angle
  obtain ⟨θ0, hθ0⟩ := exists_generic_rotAxis_angle hpnorm hconf.2 U0 V0 hUabs_lt hVabs_lt
  let Y : Points 7 := rotPoints U (X p) θ0 X
  have hYV : ∀ l ∈ V, Y l = X l := fun l hl => rotPoints_eq_X_on_V hconf hpU hpV hinter θ0 l hl
  have hbY : b ∈ gramTangent Y := hall θ0
  obtain ⟨vQ, hvQtan, hvQE⟩ := exists_velocity_of_mem_gramTangent hbY
  obtain ⟨w, hwtan, hwE, hwV⟩ := normalize_velocity_on_V (U := U) hspanV hYV
    hvQtan hv0tan hvQE hv0E
  have hwp : w p = 0 := by rw [hwV p hpV]; exact hv0p
  have hYp : Y p = X p := by
    dsimp [Y]; rw [rotPoints_apply_in hpU, rotAxis_fixes (X p) hpnorm θ0]
  -- vertical components vanish for all vertices except possibly p; p is zero
  have hvertU : ∀ i ∈ U0, ⟪X p, w i⟫ = 0 := by
    intro i hi
    obtain ⟨hiU, hip⟩ := hmemU0 i hi
    have h1 := vertical_eq_b_chord (X := X) (Y := Y) (p := p) (i := i) hip hYp hwp hwE
    have h2 := vertical_eq_b_chord (X := X) (Y := X) (p := p) (i := i) hip rfl hv0p hv0E
    have hu0 : ⟪X p, v0 i⟫ = 0 := hu_zero i hi
    rw [← h2, hu0] at h1
    exact h1
  have hvertV : ∀ j ∈ V0, ⟪X p, w j⟫ = 0 := by
    intro j hj
    obtain ⟨hjV, _⟩ := hmemV0 j hj
    have hwj : w j = v0 j := hwV j hjV
    rw [hwj]
    exact hv_zero j hj
  -- each non-p vertex has a well-defined angular velocity about p
  have hω_ex : ∀ k : Fin 7, k ≠ p → ∃ ω : ℝ, w k = ω • spin (X p) (Y k) := by
    intro k hkp
    have hY_unit : ‖Y k‖ = 1 := by
      dsimp [Y]
      exact norm_rotPoints hpnorm hconf.2 θ0 k
    have hk_abs : ⟪X p, Y k⟫ ^ 2 < 1 := by
      have hheight : ⟪X p, Y k⟫ = ⟪X p, X k⟫ := by
        dsimp [Y]
        by_cases hkU : k ∈ U
        · rw [rotPoints_apply_in hkU]
          have hpfix : rotAxis (X p) θ0 (X p) = X p := rotAxis_fixes (X p) hpnorm θ0
          calc ⟪X p, rotAxis (X p) θ0 (X k)⟫
              = ⟪rotAxis (X p) θ0 (X p), rotAxis (X p) θ0 (X k)⟫ := by rw [hpfix]
            _ = ⟪X p, X k⟫ := rotAxis_inner (X p) hpnorm θ0 (X p) (X k)
        · rw [rotPoints_apply_out hkU]
      have hklt : |⟪X p, X k⟫| < 1 := by
        by_cases hkU0 : k ∈ U0
        · exact hUabs_lt k hkU0
        · have hkV : k ∈ V := by
            rcases hcover k with hU | hV
            · exact absurd (Finset.mem_erase.mpr ⟨hkp, hU⟩) hkU0
            · exact hV
          have hkV0 : k ∈ V0 := Finset.mem_erase.mpr ⟨hkp, hkV⟩
          exact hVabs_lt k hkV0
      have habs := abs_nonneg ⟪X p, X k⟫
      have hsq := sq_abs ⟪X p, X k⟫
      rw [hheight]
      nlinarith
    have hvert : ⟪X p, w k⟫ = 0 := by
      by_cases hkU0 : k ∈ U0
      · exact hvertU k hkU0
      · have hkV0 : k ∈ V0 := by
          refine Finset.mem_erase.mpr ⟨hkp, ?_⟩
          rcases hcover k with hU | hV
          · exact absurd (Finset.mem_erase.mpr ⟨hkp, hU⟩) hkU0
          · exact hV
        exact hvertV k hkV0
    have htank := hwtan k
    exact horizontal_tangent_eq_smul_spin hpnorm hY_unit hk_abs hvert htank
  classical
  let ωfun : Fin 7 → ℝ := fun k => if hk : k = p then 0 else (hω_ex k hk).choose
  have hωfun : ∀ k (hk : k ≠ p), w k = ωfun k • spin (X p) (Y k) := by
    intro k hk
    simp only [ωfun, dif_neg hk]
    exact (hω_ex k hk).choose_spec
  -- angular velocities equal on every cross pair
  have hω_cross : ∀ i ∈ U0, ∀ j ∈ V0, ωfun i = ωfun j := by
    intro i hi j hj
    have hip := (hmemU0 i hi).2
    have hjp := (hmemV0 j hj).2
    have hiU := (hmemU0 i hi).1
    have hjV := (hmemV0 j hj).1
    have hij : i ≠ j := by
      intro hEq; exact hip (hinter i hiU (hEq ▸ hjV))
    have hbz : b (chordOf hij) = 0 :=
      b_cross_chord_eq_zero hinter hsplitR hbR hiU hip hjV hjp hij
    have heq : edgeD Y w (chordOf hij).val.1 (chordOf hij).val.2 = 0 := by
      have := congrFun hwE (chordOf hij)
      change edgeVelocity Y w (chordOf hij) = b (chordOf hij) at this
      rw [hbz] at this
      simpa [edgeVelocity] using this
    have hcross : ⟪w i, X j⟫ + ⟪Y i, w j⟫ = 0 := by
      rcases chordOf_or hij with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h1,h2] at heq
        unfold edgeD at heq
        rw [hYV j hjV] at heq
        exact heq
      · rw [h1,h2] at heq
        unfold edgeD at heq
        rw [hYV j hjV] at heq
        rw [real_inner_comm (Y i) (w j), real_inner_comm (w i) (X j)] at heq
        simpa [add_comm] using heq
    rw [hωfun i hip, hωfun j hjp] at hcross
    have hspin_eq : spin (X p) (Y j) = spin (X p) (X j) := by
      change spin (X p) (Y j) = spin (X p) (X j)
      rw [hYV j hjV]
    rw [hspin_eq] at hcross
    have hG : ⟪spin (X p) (Y i), X j⟫ ≠ 0 := by
      dsimp [Y]
      rw [rotPoints_apply_in (hmemU0 i hi).1]
      exact hθ0 i hi j hj
    have hskew : ⟪Y i, spin (X p) (X j)⟫ = -⟪spin (X p) (Y i), X j⟫ := by
      have := skew_spin (X p) (Y i) (X j)
      linarith
    simp only [real_inner_smul_left, real_inner_smul_right] at hcross
    rw [hskew] at hcross
    have : (ωfun i - ωfun j) * ⟪spin (X p) (Y i), X j⟫ = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hG)
  -- all angular velocities are equal
  obtain ⟨i1, hi1⟩ := hU0ne
  obtain ⟨j1, hj1⟩ := hV0ne
  have hip1 := (hmemU0 i1 hi1).2
  have hjp1 := (hmemV0 j1 hj1).2
  let ω0 : ℝ := ωfun i1
  have hωall : ∀ k, k ≠ p → ωfun k = ω0 := by
    intro k hkp
    by_cases hkU0 : k ∈ U0
    · have h1 := hω_cross k hkU0 j1 hj1
      have h2 := hω_cross i1 hi1 j1 hj1
      exact h1.trans h2.symm
    · have hkV0 : k ∈ V0 := by
        refine Finset.mem_erase.mpr ⟨hkp, ?_⟩
        rcases hcover k with hU | hV
        · exact absurd (Finset.mem_erase.mpr ⟨hkp, hU⟩) hkU0
        · exact hV
      exact (hω_cross i1 hi1 k hkV0).symm
  have hw_global : w = fun k => ω0 • spin (X p) (Y k) := by
    funext k
    by_cases hkp : k = p
    · subst hkp
      rw [hwp, hYp, spin_self, smul_zero]
    · rw [hωfun k hkp, hωall k hkp]
  have hb0 : b = 0 := by
    rw [← hwE, hw_global]
    funext e
    unfold edgeVelocity edgeD
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [real_inner_smul_left, real_inner_smul_right]
    simp only [Pi.zero_apply]
    have hskew := skew_spin (X p) (Y e.val.1) (Y e.val.2)
    linear_combination ω0 * hskew
  exact hb0

lemma shared_equatorial_chord_zero {X : Points 7}
    (hM855 : M855) (hsmall : smallSeven X)
    {U V : Finset (Fin 7)} {p : Fin 7}
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hcover : ∀ i, i ∈ U ∨ i ∈ V)
    (hinter : ∀ k, k ∈ U → k ∈ V → k = p)
    (hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hU0ne : (U.erase p).Nonempty) (hV0ne : (V.erase p).Nonempty)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (hbR : SupportsOn (repeatedEdges X) b)
    (hall : ∀ θ : ℝ, b ∈ gramTangent (rotPoints U (X p) θ X)) :
    ((∀ i ∈ U.erase p, ⟪X p, X i⟫ = 0) →
      ∀ i ∈ U.erase p, ∀ hip : i ≠ p, b (chordOf hip.symm) = 0) ∧
    ((∀ j ∈ V.erase p, ⟪X p, X j⟫ = 0) →
      ∀ j ∈ V.erase p, ∀ hjp : j ≠ p, b (chordOf hjp.symm) = 0) := by
  classical
  have hconf : Configuration X := hsmall.1
  obtain ⟨v0, hv0tan, hv0E, hv0p⟩ := exists_velocity_v0_p_zero hconf hbW p
  let U0 : Finset (Fin 7) := U.erase p
  let V0 : Finset (Fin 7) := V.erase p
  have hmemU0 : ∀ i ∈ U0, i ∈ U ∧ i ≠ p := fun i hi =>
    ⟨Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi⟩
  have hmemV0 : ∀ j ∈ V0, j ∈ V ∧ j ≠ p := fun j hj =>
    ⟨Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
  have hUabs_lt : ∀ i ∈ U0, |⟪X p, X i⟫| < 1 := by
    intro i hi; obtain ⟨_, hip⟩ := hmemU0 i hi
    exact inner_abs_lt_one hM855 hsmall (Ne.symm hip)
  have hVabs_lt : ∀ j ∈ V0, |⟪X p, X j⟫| < 1 := by
    intro j hj; obtain ⟨_, hjp⟩ := hmemV0 j hj
    exact inner_abs_lt_one hM855 hsmall (Ne.symm hjp)
  let hh : Fin 7 → ℝ := fun i => ⟪X p, X i⟫
  let kk : Fin 7 → ℝ := fun j => ⟪X p, X j⟫
  let uu : Fin 7 → ℝ := fun i => ⟪X p, v0 i⟫
  let vv : Fin 7 → ℝ := fun j => ⟪X p, v0 j⟫
  have e1 : ∀ i ∈ U0, ∀ j ∈ V0, kk j * uu i + hh i * vv j = 0 := by
    intro i hi j hj
    obtain ⟨hiU, hip⟩ := hmemU0 i hi
    obtain ⟨hjV, hjp⟩ := hmemV0 j hj
    have hpair := (shared_pair_equations hconf hpU hpV hinter hspanV hsplitR hbW hbR
      hall hv0tan hv0E hv0p hiU hip hjV hjp (hUabs_lt i hi) (hVabs_lt j hj)).1
    simpa [hh, kk, uu, vv] using hpair
  have hnotall : ¬ (∀ q : Fin 7, q ≠ p → |⟪X q, X p⟫| = 0) := by
    intro hall0
    exact six_abs_height_impossible hM855 hsmall p (a := 0) hall0
  have hVnz_of_Uzero (hUz : ∀ i ∈ U0, hh i = 0) :
      ∃ j ∈ V0, kk j ≠ 0 := by
    by_contra hnot
    push_neg at hnot
    apply hnotall
    intro q hqp
    have hq : q = p ∨ q ∈ U0 ∨ q ∈ V0 := by
      rcases hcover q with hU | hV
      · by_cases hqp' : q = p
        · exact Or.inl hqp'
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hqp', hU⟩))
      · by_cases hqp' : q = p
        · exact Or.inl hqp'
        · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hqp', hV⟩))
    rcases hq with hEq | hqU | hqV
    · exact absurd hEq hqp
    · have := hUz q hqU
      simpa [hh, real_inner_comm] using this
    · have := hnot q hqV
      simpa [kk, real_inner_comm] using this
  have hUnz_of_Vzero (hVz : ∀ j ∈ V0, kk j = 0) :
      ∃ i ∈ U0, hh i ≠ 0 := by
    by_contra hnot
    push_neg at hnot
    apply hnotall
    intro q hqp
    have hq : q = p ∨ q ∈ U0 ∨ q ∈ V0 := by
      rcases hcover q with hU | hV
      · by_cases hqp' : q = p
        · exact Or.inl hqp'
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hqp', hU⟩))
      · by_cases hqp' : q = p
        · exact Or.inl hqp'
        · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hqp', hV⟩))
    rcases hq with hEq | hqU | hqV
    · exact absurd hEq hqp
    · have := hnot q hqU
      simpa [hh, real_inner_comm] using this
    · have := hVz q hqV
      simpa [kk, real_inner_comm] using this
  constructor
  · intro hUz i hi hip
    have hVnz := hVnz_of_Uzero hUz
    have hu := equatorial_u_zero (U0 := U0) (V0 := V0) (h := hh) (k := kk)
      (u := uu) (v := vv) hUz hVnz e1 i hi
    have h1 := vertical_eq_b_chord (X := X) (Y := X) (p := p) (i := i) hip rfl hv0p hv0E
    have hu0 : ⟪X p, v0 i⟫ = 0 := hu
    rw [hu0] at h1
    exact h1.symm
  · intro hVz j hj hjp
    obtain ⟨i1, hi1U, hhi1⟩ := hUnz_of_Vzero hVz
    have hv : vv j = 0 := by
      have h := e1 i1 hi1U j hj
      have hk0 : kk j = 0 := hVz j hj
      rw [hk0, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hhi1
    have h1 := vertical_eq_b_chord (X := X) (Y := X) (p := p) (i := j) hjp rfl hv0p hv0E
    have hv0 : ⟪X p, v0 j⟫ = 0 := hv
    rw [hv0] at h1
    exact h1.symm

end Sphere.Proofs.M858Work
