import SphereTasks.Part1A

namespace Sphere.Proofs
open Sphere
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M104Work

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma stdRef_eq : (turn 0 (-1) 1 : E → E) = reflection (xyz 0 1 0) := by
  funext p
  ext k
  fin_cases k
  · simp [turn, reflection, xyz, inner_fin3]
  · simp [turn, reflection, xyz, inner_fin3]; ring
  · simp [turn, reflection, xyz, inner_fin3]

private lemma turn_zero_id : (turn 0 1 1 : E → E) = id := by
  funext p
  ext k
  fin_cases k <;> simp [turn, xyz]

private lemma reflection_conj (Q : O) (v x : E) :
    Q.symm (reflection v (Q x)) = reflection (Q.symm v) x := by
  have hinner : ⟪Q x, v⟫ = ⟪x, Q.symm v⟫ := by
    conv_lhs => rw [← Q.apply_symm_apply v]
    rw [Q.inner_map_map]
  simp only [reflection, map_sub, map_smul, hinner]
  simp

private lemma range_comp (Q : O) (X : Points n) :
    Set.range (fun i => Q (X i)) = Q '' Set.range X := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

private lemma preserves_conj_down {n : ℕ} (Q : O) {X : Points n} {R : O}
    (hR : Preserves (fun i => Q (X i)) (R : E → E)) :
    Preserves X (fun x => Q.symm (R (Q x))) := by
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_comp Q X
  have hR' : R '' (Q '' Set.range X) = Q '' Set.range X := by
    simpa [Preserves, hY] using hR
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Q.symm (R (Q x)) ∈ Set.range X
    have hmem : R (Q x) ∈ Q '' Set.range X := by
      rw [← hR']
      exact ⟨Q x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, hRy⟩ := hmem
    have heq : Q.symm (R (Q x)) = y := by
      rw [← hRy, Q.symm_apply_apply]
    rw [heq]
    exact hy
  · intro hz
    have hmem : Q z ∈ Q '' Set.range X := ⟨z, hz, rfl⟩
    rw [← hR'] at hmem
    obtain ⟨w, hw, hRw⟩ := hmem
    obtain ⟨y, hy, rfl⟩ := hw
    refine ⟨y, hy, ?_⟩
    change Q.symm (R (Q y)) = z
    rw [hRw, Q.symm_apply_apply]

private lemma preserves_conj_up {n : ℕ} (Q U : O) {X : Points n}
    (hU : Preserves X (U : E → E)) :
    Preserves (fun i => Q (X i)) ((Q.symm.trans (U.trans Q) : O) : E → E) := by
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_comp Q X
  have hX : U '' Set.range X = Set.range X := by simpa [Preserves] using hU
  have hH : ((Q.symm.trans (U.trans Q) : O) : E → E) = fun y => Q (U (Q.symm y)) := by
    funext y; rfl
  rw [Preserves, hY, hH]
  -- goal: (fun y => Q (U (Q.symm y))) '' (Q '' range X) = Q '' range X
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simp only [Q.symm_apply_apply]
    refine ⟨U x, ?_, rfl⟩
    rw [← hX]
    exact ⟨x, hx, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxpre : U.symm x ∈ Set.range X := by
      have hmem : x ∈ U '' Set.range X := by
        rw [hX]
        exact hx
      obtain ⟨a, ha, hUa⟩ := hmem
      have : a = U.symm x := by
        rw [← hUa, U.symm_apply_apply]
      rwa [this] at ha
    refine ⟨Q (U.symm x), ⟨U.symm x, hxpre, rfl⟩, ?_⟩
    simp only [Q.symm_apply_apply, U.apply_symm_apply]

private lemma reflection_inner_self (u x : E) :
    ⟪reflection u x, u⟫ = ⟪x, u⟫ - 2 * ⟪x, u⟫ * ⟪u, u⟫ := by
  simp [reflection, inner_sub_left, inner_smul_left]

private lemma reflection_norm (u : E) (hu : ‖u‖ = 1) (x : E) : ‖reflection u x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [reflection, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, huu]
  rw [real_inner_comm x u]
  ring

private lemma reflection_sq (u : E) (hu : ‖u‖ = 1) (x : E) :
    reflection u (reflection u x) = x := by
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hinner : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
    rw [reflection_inner_self, huu]; ring
  rw [reflection]
  rw [hinner]
  rw [reflection]
  module

private noncomputable def reflectionEquiv (u : E) (hu : ‖u‖ = 1) : O :=
  let L : E →ₗ[ℝ] E :=
    { toFun := reflection u
      map_add' := by
        intro x y
        have hi : ⟪x + y, u⟫ = ⟪x, u⟫ + ⟪y, u⟫ := by rw [inner_add_left]
        simp only [reflection, hi]
        module
      map_smul' := by
        intro c x
        have hi : ⟪c • x, u⟫ = c * ⟪x, u⟫ := by
          rw [inner_smul_left, conj_trivial]
        simp only [reflection, hi, RingHom.id_apply]
        have h : 2 * (c * ⟪x, u⟫) = c * (2 * ⟪x, u⟫) := by ring
        rw [h]
        module }
  { toLinearEquiv := LinearEquiv.ofInvolutive L (reflection_sq u hu)
    norm_map' := reflection_norm u hu }

private lemma e2_norm : ‖(xyz 0 1 0 : E)‖ = 1 := by
  have hinner : ⟪(xyz 0 1 0 : E), (xyz 0 1 0 : E)⟫ = 1 := by
    simp only [xyz, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  rw [real_inner_self_eq_norm_sq] at hinner
  nlinarith [norm_nonneg (xyz 0 1 0 : E)]

private lemma reflection_mem_of_Cs {n : ℕ} {X : Points n} (Q : O)
    (hQ : FullGroup (fun i => Q (X i)) = Cs) :
    reflection (Q.symm (xyz 0 1 0)) ∈ FullGroup X ∧
      ∀ g ∈ FullGroup X, g = id ∨ g = reflection (Q.symm (xyz 0 1 0)) := by
  let e2 : E := xyz 0 1 0
  let u : E := Q.symm e2
  have hstd_mem : (turn 0 (-1) 1 : E → E) ∈ FullGroup (fun i => Q (X i)) := by
    rw [hQ]
    exact ⟨(-1 : ℝ), Or.inr rfl, rfl⟩
  obtain ⟨⟨R, hRfun⟩, hRpres⟩ := hstd_mem
  have hRpres' : Preserves (fun i => Q (X i)) (R : E → E) := by
    simpa [hRfun] using hRpres
  let V : O := Q.trans (R.trans Q.symm)
  have hVfun : (V : E → E) = reflection u := by
    funext x
    change Q.symm (R (Q x)) = reflection u x
    rw [hRfun, stdRef_eq, reflection_conj]
  have hVpres : Preserves X (V : E → E) := by
    have hVeq : (V : E → E) = fun x => Q.symm (R (Q x)) := by
      funext x
      rfl
    rw [hVeq]
    exact preserves_conj_down (Q := Q) (X := X) (R := R) hRpres'
  have hRmem : reflection u ∈ FullGroup X := by
    refine ⟨⟨V, ?_⟩, ?_⟩
    · exact hVfun
    · rw [← hVfun]
      exact hVpres
  constructor
  · exact hRmem
  · intro g hg
    obtain ⟨⟨U, hU⟩, hUpres⟩ := hg
    have hUpres' : Preserves X (U : E → E) := by
      rw [hU]
      exact hUpres
    let H : O := Q.symm.trans (U.trans Q)
    have hHpres : Preserves (fun i => Q (X i)) (H : E → E) := by
      simpa [H] using preserves_conj_up (Q := Q) (U := U) (X := X) hUpres' 
    have hHmem : (H : E → E) ∈ FullGroup (fun i => Q (X i)) := ⟨⟨H, rfl⟩, hHpres⟩
    rw [hQ] at hHmem
    rcases hHmem with ⟨s, hs, hHs⟩
    have hUeq : (U : E → E) = fun x => Q.symm (H (Q x)) := by
      funext x
      simp only [H]
      -- H (Q x) = Q (U (Q.symm (Q x)))
      have hHx : H (Q x) = Q (U x) := by
        change (Q.symm.trans (U.trans Q)) (Q x) = Q (U x)
        simp
      rw [hHx, Q.symm_apply_apply]
    rcases hs with hs1 | hsneg
    · subst hs1
      left
      rw [← hU, hUeq]
      funext x
      have hHs' : H (Q x) = Q x := by
        rw [hHs]
        rw [turn_zero_id]
        rfl
      simp [hHs']
    · have hsm : s = -1 := by linarith
      subst hsm
      right
      rw [← hU, hUeq]
      funext x
      have hHx : H (Q x) = reflection e2 (Q x) := by
        rw [hHs, stdRef_eq]
      rw [hHx]
      exact reflection_conj Q e2 x

private lemma id_mem_fullGroup {n : ℕ} (X : Points n) : (id : E → E) ∈ FullGroup X := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, rfl⟩, ?_⟩
  simp [Preserves]

private lemma orbit_eq_pair {n : ℕ} {X : Points n} {u : E}
    (hR : reflection u ∈ FullGroup X)
    (hGmem : ∀ g ∈ FullGroup X, g = id ∨ g = reflection u) (x : E) :
    orbit (FullGroup X) x = {x, reflection u x} := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hGmem g hg with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hy
    rcases hy with rfl | rfl
    · exact ⟨id, id_mem_fullGroup X, rfl⟩
    · exact ⟨reflection u, hR, rfl⟩

private lemma orbit_ncard_eq_one_iff {n : ℕ} {X : Points n} {u : E}
    (hR : reflection u ∈ FullGroup X)
    (hGmem : ∀ g ∈ FullGroup X, g = id ∨ g = reflection u) (x : E) :
    (orbit (FullGroup X) x).ncard = 1 ↔ reflection u x = x := by
  rw [orbit_eq_pair hR hGmem x]
  constructor
  · intro h
    by_contra hne
    have h2 : ({x, reflection u x} : Set E).ncard = 2 := Set.ncard_pair (Ne.symm hne)
    rw [h2] at h
    norm_num at h
  · intro h
    rw [h]
    simp [Set.ncard_singleton]

private lemma p_injective {n : ℕ} {X : Points n} {sizes : List ℕ}
    (p : Fin sizes.length → E)
    (hp_mem : ∀ i, p i ∈ Set.range X ∧ (orbit (FullGroup X) (p i)).ncard = sizes.get i)
    (hp_cov : ∀ x ∈ Set.range X, ∃! i, x ∈ orbit (FullGroup X) (p i)) :
    Function.Injective p := by
  intro i j hij
  have hid : id ∈ FullGroup X := id_mem_fullGroup X
  have hmem_j : p j ∈ orbit (FullGroup X) (p j) := ⟨id, hid, rfl⟩
  have hmem_i : p j ∈ orbit (FullGroup X) (p i) := by
    rw [hij]
    exact hmem_j
  obtain ⟨k, hk, huniq⟩ := hp_cov (p j) (hp_mem j).1
  have h1 : j = k := huniq j hmem_j
  have h2 : i = k := huniq i hmem_i
  exact h2.trans h1.symm

private lemma fixed_eq_image {n : ℕ} {X : Points n} {u : E} {sizes : List ℕ}
    (hu : ‖u‖ = 1)
    (hR : reflection u ∈ FullGroup X)
    (hGmem : ∀ g ∈ FullGroup X, g = id ∨ g = reflection u)
    (p : Fin sizes.length → E)
    (hp_mem : ∀ i, p i ∈ Set.range X ∧ (orbit (FullGroup X) (p i)).ncard = sizes.get i)
    (hp_cov : ∀ x ∈ Set.range X, ∃! i, x ∈ orbit (FullGroup X) (p i)) :
    fixed X u = p '' {i : Fin sizes.length | sizes.get i = 1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, huniq⟩ := hp_cov x hx.1
    rw [orbit_eq_pair hR hGmem (p i)] at hi
    rcases hi with hxi | hxi
    · subst hxi
      refine ⟨i, ?_, rfl⟩
      change sizes.get i = 1
      rw [← (hp_mem i).2]
      exact (orbit_ncard_eq_one_iff hR hGmem (p i)).mpr hx.2
    · have hfix : reflection u x = x := hx.2
      rw [hxi] at hfix
      rw [reflection_sq u hu (p i)] at hfix
      have hpi_fixed : reflection u (p i) = p i := hfix.symm
      have hsize : sizes.get i = 1 := by
        rw [← (hp_mem i).2]
        exact (orbit_ncard_eq_one_iff hR hGmem (p i)).mpr hpi_fixed
      refine ⟨i, hsize, ?_⟩
      exact (hxi.trans hpi_fixed).symm
  · rintro ⟨i, hi, rfl⟩
    constructor
    · exact (hp_mem i).1
    · have h1 : (orbit (FullGroup X) (p i)).ncard = 1 := by
        rw [(hp_mem i).2, hi]
      exact (orbit_ncard_eq_one_iff hR hGmem (p i)).mp h1

private lemma count_one_eq_card (sizes : List ℕ) :
    sizes.count 1 = (Finset.univ.filter (fun i : Fin sizes.length => sizes.get i = 1)).card := by
  have h := List.Vector.count_toList (a := (1 : ℕ)) (v := (⟨sizes, rfl⟩ : List.Vector ℕ sizes.length))
  simp only [List.Vector.toList, List.Vector.get] at h
  exact h

private lemma index_ncard (sizes : List ℕ) :
    ({i : Fin sizes.length | sizes.get i = 1} : Set (Fin sizes.length)).ncard = sizes.count 1 := by
  have h1 : ({i : Fin sizes.length | sizes.get i = 1} : Set (Fin sizes.length)).ncard =
      (Finset.univ.filter (fun i : Fin sizes.length => sizes.get i = 1)).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext i
    simp
  rw [h1, ← count_one_eq_card sizes]

private lemma reflection_self (v : E) (hv : ‖v‖ = 1) : reflection v v = -v := by
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  simp only [reflection, hvv]
  module

private lemma reflection_ne_id (v : E) (hv : ‖v‖ = 1) : (reflection v : E → E) ≠ id := by
  intro h
  have h1 : reflection v v = v := by rw [h]; rfl
  have h2 : reflection v v = -v := reflection_self v hv
  have hneg : -v = v := h2.symm.trans h1
  have hinner := congrArg (fun x : E => ⟪x, v⟫) hneg
  rw [inner_neg_left] at hinner
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  rw [hvv] at hinner
  norm_num at hinner

private lemma reflection_ne_reflection_of_orthogonal {u v : E} (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) : (reflection v : E → E) ≠ reflection u := by
  intro h
  have h1 : reflection v v = v := by
    rw [h]
    have hvu : ⟪v, u⟫ = 0 := by
      rw [real_inner_comm, huv]
    simp only [reflection, hvu]
    simp
  have h2 : reflection v v = -v := reflection_self v hv
  have hneg : -v = v := h2.symm.trans h1
  have hinner := congrArg (fun x : E => ⟪x, v⟫) hneg
  rw [inner_neg_left] at hinner
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  rw [hvv] at hinner
  norm_num at hinner

end M104Work

open M104Work

theorem verifiedM104 (hM102 : M102) : M104 := by
  intro n X sizes _hconf htype
  obtain ⟨⟨Q, hQ⟩, ⟨p, hp_mem, hp_cov⟩⟩ := htype
  let u : E := Q.symm (xyz 0 1 0)
  obtain ⟨hRmem, hGmem⟩ := reflection_mem_of_Cs Q hQ
  have hu : ‖u‖ = 1 := by
    change ‖Q.symm (xyz 0 1 0)‖ = 1
    rw [Q.symm.norm_map]
    exact e2_norm
  have hp_inj : Function.Injective p := p_injective p hp_mem hp_cov
  have hcount : (fixed X u).ncard = sizes.count 1 := by
    rw [fixed_eq_image hu hRmem hGmem p hp_mem hp_cov, Set.ncard_image_of_injective _ hp_inj]
    exact index_ncard sizes
  refine ⟨u, ?_, hcount, ?_⟩
  · exact ⟨hu, hRmem.2⟩
  · intro v hv
    rcases hv with ⟨⟨hv_norm, hv_pres⟩, huv⟩
    have hv_mem : reflection v ∈ FullGroup X := by
      refine ⟨⟨reflectionEquiv v hv_norm, ?_⟩, ?_⟩
      · rfl
      · exact hv_pres
    rcases hGmem (reflection v) hv_mem with h | h
    · exact reflection_ne_id v hv_norm h
    · exact reflection_ne_reflection_of_orthogonal hv_norm huv h

end Sphere.Proofs
