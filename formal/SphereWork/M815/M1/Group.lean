import SphereWork.M815.M1.Limit
noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-! ## Reflection normals in `C2v` -/

private lemma refl_coord (w x : E) (k : Fin 3) :
    (reflection w x) k = x k - 2 * (⟪x, w⟫) * w k := by
  simp [reflection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private lemma inner_xyz_basis (a b c : ℝ) (w : E) :
    ⟪xyz a b c, w⟫ = a * w 0 + b * w 1 + c * w 2 := by
  rw [ip]; simp [xyz]

private lemma turn_xyz_coord (a s : ℝ) (x y z : ℝ) :
    turn a s 1 (xyz x y z) =
      xyz (Real.cos a * x - Real.sin a * (s * y))
          (Real.sin a * x + Real.cos a * (s * y)) z := by
  ext i; fin_cases i <;> simp [turn, xyz]

/-- The only unit vectors whose reflection belongs to the standard `C2v`
are `±e₀` and `±e₁`. -/
lemma C2v_reflection_normal {w : E} (hw : ‖w‖ = 1) (h : reflection w ∈ C2v) :
    w = xyz 1 0 0 ∨ w = xyz (-1) 0 0 ∨ w = xyz 0 1 0 ∨ w = xyz 0 (-1) 0 := by
  obtain ⟨j, s, hs, hturn⟩ := h
  have hw0 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    rw [← norm_sq_coord, hw]; norm_num
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have app (x : E) : reflection w x = turn (j.val * Real.pi) s 1 x :=
    congrFun hturn x
  rcases hs with rfl | rfl
  · rcases hj with rfl | rfl
    · -- identity, impossible since w ≠ 0
      have h0 := congrArg (fun v : E => v 0) (app (xyz 1 0 0))
      have h1 := congrArg (fun v : E => v 1) (app (xyz 0 1 0))
      have h2 := congrArg (fun v : E => v 2) (app (xyz 0 0 1))
      simp [reflection, turn, xyz, ip] at h0 h1 h2
      nlinarith
    · -- half turn, not a reflection
      have h0 := congrArg (fun v : E => v 0) (app (xyz 1 0 0))
      have h1 := congrArg (fun v : E => v 1) (app (xyz 1 0 0))
      have h2 := congrArg (fun v : E => v 2) (app (xyz 1 0 0))
      simp [reflection, turn, xyz, ip, Real.cos_pi, Real.sin_pi] at h0 h1 h2
      have hw0sq : w 0 ^ 2 = 1 := by linarith
      have hw0ne : w 0 ≠ 0 := by intro hh; rw [hh] at hw0sq; norm_num at hw0sq
      have hw1 : w 1 = 0 := by
        rcases h1 with h | h
        · exact absurd h hw0ne
        · exact h
      have h10 := congrArg (fun v : E => v 1) (app (xyz 0 1 0))
      simp [reflection, turn, xyz, ip, Real.cos_pi, Real.sin_pi, hw1] at h10
      norm_num at h10
  · rcases hj with rfl | rfl
    · -- reflection normal e1
      have h0 := congrArg (fun v : E => v 0) (app (xyz 1 0 0))
      have h1 := congrArg (fun v : E => v 1) (app (xyz 1 0 0))
      have h2 := congrArg (fun v : E => v 2) (app (xyz 1 0 0))
      simp [reflection, turn, xyz, ip] at h0 h1 h2
      have h00 : w 0 = 0 := by nlinarith [sq_nonneg (w 0)]
      have hw2 : w 2 = 0 := by
        have := congrArg (fun v : E => v 2) (app (xyz 0 0 1))
        simp [reflection, turn, xyz, ip] at this
        nlinarith [sq_nonneg (w 2)]
      have hw1sq : w 1 ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hw1sq with h1' | h1'
      · right; right; left
        exact ext3 (by rw [xyz_apply0]; exact h00) (by rw [xyz_apply1]; exact h1')
          (by rw [xyz_apply2]; exact hw2)
      · right; right; right
        exact ext3 (by rw [xyz_apply0]; exact h00) (by rw [xyz_apply1]; exact h1')
          (by rw [xyz_apply2]; exact hw2)
    · -- reflection normal e0
      have h0 := congrArg (fun v : E => v 0) (app (xyz 1 0 0))
      have h1 := congrArg (fun v : E => v 1) (app (xyz 1 0 0))
      have h2 := congrArg (fun v : E => v 2) (app (xyz 1 0 0))
      simp [reflection, turn, xyz, ip, Real.cos_pi, Real.sin_pi] at h0 h1 h2
      have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1)]
      have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 2)]
      have hw0sq : w 0 ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hw0sq with h0' | h0'
      · left
        exact ext3 (by rw [xyz_apply0]; exact h0') (by rw [xyz_apply1]; exact hw1)
          (by rw [xyz_apply2]; exact hw2)
      · right; left
        exact ext3 (by rw [xyz_apply0]; exact h0') (by rw [xyz_apply1]; exact hw1)
          (by rw [xyz_apply2]; exact hw2)

/-! ## Explicit orthogonal reflection map -/

private lemma reflection_norm' {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖reflection u x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have huu : ⟪u, u⟫ = 1 := inner_uu hu
  simp only [reflection, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    huu, mul_one, conj_trivial]
  rw [real_inner_comm x u]
  ring

noncomputable def reflectionEquiv (u : E) (hu : ‖u‖ = 1) : O :=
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
  { toLinearEquiv := LinearEquiv.ofInvolutive L (refl_refl hu)
    norm_map' := reflection_norm' hu }

lemma coe_reflectionEquiv (u : E) (hu : ‖u‖ = 1) :
    (reflectionEquiv u hu : E → E) = reflection u := rfl

lemma reflection_mem_fullGroup {X : Points 7} {u : E} (hu : ‖u‖ = 1)
    (h : Preserves X (reflection u)) :
    reflection u ∈ FullGroup X :=
  ⟨⟨reflectionEquiv u hu, rfl⟩, h⟩

lemma reflection_orth_symm (Q : O) (u : E) :
    reflection (Q u) = fun x => Q (reflection u (Q.symm x)) := by
  funext x
  have := reflection_orth Q u (Q.symm x)
  simpa using this

lemma fullGroup_reflection_conj {X : Points 7} (Q : O) {u : E} (hu : ‖u‖ = 1)
    (h : Preserves X (reflection u)) :
    reflection (Q u) ∈ FullGroup (fun i => Q (X i)) := by
  have hmem : reflection u ∈ FullGroup X := reflection_mem_fullGroup hu h
  have hpres : Preserves X (reflection u) := hmem.2
  refine ⟨⟨reflectionEquiv (Q u) (by rw [Q.norm_map]; exact hu), rfl⟩, ?_⟩
  unfold Preserves at hpres ⊢
  rw [range_orth, reflection_orth_symm]
  have h1 : (fun x => Q (reflection u (Q.symm x))) '' (Q '' Set.range X) =
      Q '' (reflection u '' Set.range X) := by
    ext y; constructor
    · rintro ⟨z, hz, hyz⟩
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨i, rfl⟩ := hw
      exact ⟨reflection u (X i), ⟨X i, ⟨i, rfl⟩, rfl⟩, by simpa using hyz⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hw
      obtain ⟨i, rfl⟩ := hv
      exact ⟨Q (X i), ⟨X i, ⟨i, rfl⟩, rfl⟩, by simp⟩
  rw [h1, hpres]

/-! ## Mirrors of `Pcfg = designArc 0` -/

lemma xyz_eq_xyz_iff (a b c d e f : ℝ) :
    (xyz a b c : E) = xyz d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [xyz] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma xyz_neg_iff (a b c d e f : ℝ) :
    (xyz a b c : E) = -(xyz d e f) ↔ a = -d ∧ b = -e ∧ c = -f := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [xyz] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i; fin_cases i <;> simp [xyz]

lemma xyz_eq_zero_iff (a b c : ℝ) :
    (xyz a b c : E) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [xyz] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i; fin_cases i <;> simp [xyz]

lemma ip_xyz (a b c d e f : ℝ) :
    ⟪(xyz a b c : E), xyz d e f⟫ = a * d + b * e + c * f := by
  rw [ip]; simp [xyz]

lemma reflection_e2_xyz (x y z : ℝ) :
    reflection (xyz 0 1 0) (xyz x y z) = xyz x (-y) z := by
  ext i
  fin_cases i <;>
    simp [reflection, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] <;> ring

lemma arcRemapPerm_invol : ∀ i, arcRemapPerm (arcRemapPerm i) = i := by decide

lemma reflection_e2_eq_flipY : reflection (xyz 0 1 0) = flipY := by
  funext x
  have hx : x = xyz (x 0) (x 1) (x 2) := by
    apply ext3 <;> rfl
  rw [hx, reflection_e2_xyz]
  ext i; fin_cases i <;> simp [flipY, xyz]

lemma refl_e2_Pcfg (i : Fin 7) : reflection (xyz 0 1 0) (Pcfg i) = Pcfg (arcRemapPerm i) := by
  rw [reflection_e2_eq_flipY]
  have h := arc_symm 0 (arcRemapPerm i)
  -- h : designArc 0 (arcRemapPerm i) = flipY (designArc 0 (arcRemapPerm (arcRemapPerm i)))
  rw [arcRemapPerm_invol] at h
  exact h.symm

lemma Pcfg_mirror_e2_mem : reflection (xyz 0 1 0) ∈ FullGroup Pcfg := by
  have hu : ‖(xyz 0 1 0 : E)‖ = 1 := by
    have h2 : ‖(xyz 0 1 0 : E)‖ ^ 2 = 1 := by
      rw [norm_sq_coord]; simp [xyz]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)
  refine reflection_mem_fullGroup hu ?_
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨arcRemapPerm i, by rw [refl_e2_Pcfg]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Pcfg (arcRemapPerm i), ⟨_, rfl⟩, ?_⟩
    rw [refl_e2_Pcfg, arcRemapPerm_invol]

lemma Pcfg_mirrorNormal_fixed : (fixed Pcfg mirrorNormal).ncard = 1 := by
  have hfixset : fixed Pcfg mirrorNormal = Pcfg '' {i : Fin 7 | stdPair i = i} := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hx⟩
      refine ⟨i, ?_, rfl⟩
      apply Pcfg_config.1
      rw [refl_designArc] at hx
      exact hx
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [refl_designArc, hi]
  have hset : {i : Fin 7 | stdPair i = i} = {0} := by
    ext i; fin_cases i <;> simp [stdPair_zero, stdPair_one, stdPair_two, stdPair_three,
      stdPair_four, stdPair_five, stdPair_six]
  rw [hfixset, Set.ncard_image_of_injective _ Pcfg_config.1, hset, Set.ncard_singleton]

lemma Pcfg_mirror_e2_fixed : (fixed Pcfg (xyz 0 1 0)).ncard = 3 := by
  have hu : ‖(xyz 0 1 0 : E)‖ = 1 := by
    have h2 : ‖(xyz 0 1 0 : E)‖ ^ 2 = 1 := by
      rw [norm_sq_coord]; simp [xyz]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)
  have hfixset : fixed Pcfg (xyz 0 1 0) = Pcfg '' {i : Fin 7 | arcRemapPerm i = i} := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hx⟩
      refine ⟨i, ?_, rfl⟩
      apply Pcfg_config.1
      rw [refl_e2_Pcfg] at hx
      exact hx
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [refl_e2_Pcfg, hi]
  have hset : {i : Fin 7 | arcRemapPerm i = i} = ({0, 1, 2} : Set (Fin 7)) := by
    ext i; fin_cases i <;> decide
  have hcard : ({0, 1, 2} : Set (Fin 7)).ncard = 3 := by
    have hfin : ({0, 1, 2} : Set (Fin 7)) = (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7)) := by
      ext i; simp
    rw [hfin, Set.ncard_coe_finset]
    decide
  rw [hfixset, Set.ncard_image_of_injective _ Pcfg_config.1, hset, hcard]


lemma reflection_neg (u x : E) : reflection (-u) x = reflection u x := by
  simp only [reflection, inner_neg_right, neg_mul, neg_neg, smul_neg, sub_neg_eq_add]
  module

lemma neg_xyz (a b c : ℝ) : -(xyz a b c) = xyz (-a) (-b) (-c) := by
  ext i; fin_cases i <;> simp [xyz]

lemma fixed_reflection_neg (X : Points 7) (u : E) : fixed X (-u) = fixed X u := by
  ext x
  simp only [fixed, Set.mem_setOf_eq, reflection_neg]

lemma Pcfg_mirrorNormal_pres : Preserves Pcfg (reflection mirrorNormal) := by
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨stdPair i, by rw [refl_designArc]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Pcfg (stdPair i), ⟨_, rfl⟩, ?_⟩
    rw [refl_designArc, stdPair_invol]

lemma Pcfg_mirror_normal_class {u : E} (hu : ‖u‖ = 1)
    (hpres : Preserves Pcfg (reflection u)) (hfix : (fixed Pcfg u).ncard = 1) :
    u = mirrorNormal ∨ u = xyz 0 0 (-1) := by
  obtain ⟨Q0, hQ0⟩ := Pcfg_hasType.1
  have hmem (v : E) (hv : ‖v‖ = 1) (hp : Preserves Pcfg (reflection v)) :
      reflection (Q0 v) ∈ C2v := by
    rw [← hQ0]
    exact fullGroup_reflection_conj Q0 hv hp
  have hnormQ (v : E) (hv : ‖v‖ = 1) : ‖Q0 v‖ = 1 := by
    rw [Q0.norm_map]; exact hv
  have he2norm : ‖(xyz 0 1 0 : E)‖ = 1 := by
    have h2 : ‖(xyz 0 1 0 : E)‖ ^ 2 = 1 := by rw [norm_sq_coord]; simp [xyz]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)
  have hu3mem := C2v_reflection_normal (hnormQ mirrorNormal mirrorNormal_norm)
    (hmem mirrorNormal mirrorNormal_norm Pcfg_mirrorNormal_pres)
  have hu2mem := C2v_reflection_normal (hnormQ (xyz 0 1 0) he2norm)
    (hmem (xyz 0 1 0) he2norm Pcfg_mirror_e2_mem.2)
  have humem := C2v_reflection_normal (hnormQ u hu) (hmem u hu hpres)
  have horth : ⟪Q0 mirrorNormal, Q0 (xyz 0 1 0)⟫ = 0 := by
    rw [Q0.inner_map_map]
    simp [mirrorNormal, xyz, ip]
  have posQ {x y : E} (h : Q0 x = Q0 y) : x = y := Q0.injective h
  have negQ {x y : E} (h : Q0 x = - Q0 y) : x = -y := by
    have : Q0 x = Q0 (-y) := by simpa using h
    exact Q0.injective this
  -- A finite axis check.
  have key {a b c : E}
      (ha : a = xyz 1 0 0 ∨ a = xyz (-1) 0 0 ∨ a = xyz 0 1 0 ∨ a = xyz 0 (-1) 0)
      (hb : b = xyz 1 0 0 ∨ b = xyz (-1) 0 0 ∨ b = xyz 0 1 0 ∨ b = xyz 0 (-1) 0)
      (hc : c = xyz 1 0 0 ∨ c = xyz (-1) 0 0 ∨ c = xyz 0 1 0 ∨ c = xyz 0 (-1) 0)
      (ho : ⟪a, b⟫ = 0) : c = a ∨ c = -a ∨ c = b ∨ c = -b := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      simp [xyz_eq_xyz_iff, xyz_neg_iff, xyz_eq_zero_iff, ip_xyz] at ho ⊢
  have hc := key hu3mem hu2mem humem horth
  have hneg_mirror : -mirrorNormal = xyz 0 0 (-1) := by
    ext i; fin_cases i <;> simp [mirrorNormal, xyz]
  rcases hc with h | h | h | h
  · left
    exact posQ h
  · right
    have hu : u = -mirrorNormal := negQ h
    rw [hu, hneg_mirror]
  · exfalso
    have hu : u = xyz 0 1 0 := posQ h
    rw [hu, Pcfg_mirror_e2_fixed] at hfix; norm_num at hfix
  · exfalso
    have hu : u = - (xyz 0 1 0) := negQ h
    rw [hu, fixed_reflection_neg, Pcfg_mirror_e2_fixed] at hfix; norm_num at hfix

end Sphere.Work.M815
