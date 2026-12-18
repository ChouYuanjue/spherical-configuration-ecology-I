import SphereWork.M815.M3.Basic
import SphereWork.M815.Glue
import SphereWork.M815.V811.Design

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks
open Sphere.Work.M815

namespace Sphere.Work.M815.M3

/-! ## Diagonal sign isometries and the group `C2v` -/

/-- Diagonal sign map on `E`. -/
def diagFun3 (e d f : ℝ) (p : E) : E := xyz (e * p 0) (d * p 1) (f * p 2)

def diagLM3 (e d f : ℝ) : E →ₗ[ℝ] E where
  toFun := diagFun3 e d f
  map_add' p q := by ext k; fin_cases k <;> simp [diagFun3, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [diagFun3, xyz] <;> ring

lemma diagLM3_norm (e d f : ℝ) (he : Sign e) (hd : Sign d) (hf : Sign f) (p : E) :
    ‖diagLM3 e d f p‖ = ‖p‖ := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hf2 : f ^ 2 = 1 := by rcases hf with rfl | rfl <;> norm_num
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hsq : ‖diagLM3 e d f p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hp]
    dsimp [diagLM3, diagFun3]
    rw [V811.ip, V811.ip]
    simp only [V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2]
    calc
      (e * p 0) * (e * p 0) + (d * p 1) * (d * p 1) + (f * p 2) * (f * p 2) =
          e ^ 2 * p 0 ^ 2 + d ^ 2 * p 1 ^ 2 + f ^ 2 * p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [he2, hd2, hf2]; ring
  nlinarith [norm_nonneg (diagLM3 e d f p), norm_nonneg p]

lemma sign_one : Sign (1 : ℝ) := Or.inl rfl
lemma sign_neg_one : Sign (-1 : ℝ) := Or.inr rfl

def diagO3 (e d f : ℝ) (he : Sign e) (hd : Sign d) (hf : Sign f) : O :=
  (LinearIsometry.mk (diagLM3 e d f) (diagLM3_norm e d f he hd hf)).toLinearIsometryEquiv rfl

lemma diagO3_coe (e d f : ℝ) (he : Sign e) (hd : Sign d) (hf : Sign f) :
    (diagO3 e d f he hd hf : E → E) = diagFun3 e d f := rfl

/-- Coordinate swap `(x,y,z) ↦ (z,y,x)`. -/
def swapXZFun (p : E) : E := xyz (p 2) (p 1) (p 0)

def swapXZLM : E →ₗ[ℝ] E where
  toFun := swapXZFun
  map_add' p q := by ext k; fin_cases k <;> simp [swapXZFun, xyz]
  map_smul' r p := by ext k; fin_cases k <;> simp [swapXZFun, xyz]

lemma swapXZLM_norm (p : E) : ‖swapXZLM p‖ = ‖p‖ := by
  have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
  have hsq : ‖swapXZLM p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hp]
    dsimp [swapXZLM, swapXZFun]
    rw [V811.ip, V811.ip]
    simp only [V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2]
    ring
  nlinarith [norm_nonneg (swapXZLM p), norm_nonneg p]

def swapXZO : O := (LinearIsometry.mk swapXZLM swapXZLM_norm).toLinearIsometryEquiv rfl

lemma swapXZO_coe : (swapXZO : E → E) = swapXZFun := rfl

lemma swapXZO_invol (p : E) : swapXZO (swapXZO p) = p := by
  change swapXZFun (swapXZFun p) = p
  ext k; fin_cases k <;> simp [swapXZFun, xyz]

lemma C2v_eq :
    C2v = {g : E → E | ∃ e d : ℝ, Sign e ∧ Sign d ∧ g = diagFun3 e d 1} := by
  ext g
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    fin_cases j
    · refine ⟨1, s, Or.inl rfl, hs, ?_⟩
      ext p k; fin_cases k <;> simp [turn, diagFun3, xyz, Real.cos_zero, Real.sin_zero]
    · refine ⟨-1, -s, Or.inr rfl, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> simp [Sign]
      · ext p k; fin_cases k <;>
          simp [turn, diagFun3, xyz, Real.cos_pi, Real.sin_pi] <;> ring
  · rintro ⟨e, d, he, hd, rfl⟩
    rcases he with rfl | rfl
    · refine ⟨0, d, hd, ?_⟩
      ext p k; fin_cases k <;> simp [turn, diagFun3, xyz, Real.cos_zero, Real.sin_zero]
      try ring
    · refine ⟨1, -d, ?_, ?_⟩
      · rcases hd with rfl | rfl <;> simp [Sign]
      · ext p k; fin_cases k <;>
          simp [turn, diagFun3, xyz, Real.cos_pi, Real.sin_pi] <;> ring

lemma ncard_C2v : C2v.ncard = 4 := by
  rw [C2v_eq]
  -- image of `Fin 2 × Bool`
  let f : Fin 2 × Bool → (E → E) := fun q =>
    diagFun3 (if q.1 = 0 then 1 else -1) (if q.2 then 1 else -1) 1
  have hset : {g : E → E | ∃ e d : ℝ, Sign e ∧ Sign d ∧ g = diagFun3 e d 1} = Set.range f := by
    ext g; constructor
    · rintro ⟨e, d, he, hd, rfl⟩
      rcases he with rfl | rfl
      · rcases hd with rfl | rfl
        · exact ⟨(0, true), rfl⟩
        · exact ⟨(0, false), rfl⟩
      · rcases hd with rfl | rfl
        · exact ⟨(1, true), rfl⟩
        · exact ⟨(1, false), rfl⟩
    · rintro ⟨q, rfl⟩
      dsimp [f]
      by_cases h1 : q.1 = 0 <;> by_cases h2 : q.2
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp [h1, h2]⟩
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp [h1, h2]⟩
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp [h1, h2]⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp [h1, h2]⟩
  rw [hset, Set.ncard_range_of_injective]
  · simp
  · intro q r h
    have h1 := congrArg (fun g : E → E => g (xyz 1 0 0) 0) h
    have h2 := congrArg (fun g : E → E => g (xyz 0 1 0) 1) h
    simp [f, diagFun3, xyz] at h1 h2
    rcases q with ⟨q1, q2⟩
    rcases r with ⟨r1, r2⟩
    simp only [f] at h1 h2
    apply Prod.ext
    · fin_cases q1 <;> fin_cases r1 <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false] at h1 ⊢ <;>
        try norm_num at h1
    · cases q2 <;> cases r2 <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, reduceIte] at h2 ⊢ <;>
        try norm_num at h2

/-! ## Full rank and type of the reference arc point -/

lemma fullRank_designArc0 : FullRank (designArc 0) := by
  unfold FullRank
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hd : IsDesign2 (designArc 0) := V811.arc_design 0
  have hzero : ∀ i, ⟪designArc 0 i, v⟫ = 0 := by
    intro i
    exact (Submodule.mem_orthogonal _ v).mp hv (designArc 0 i)
      (Submodule.subset_span ⟨i, rfl⟩)
  have hsum : (∑ i, ⟪designArc 0 i, v⟫ * ⟪designArc 0 i, v⟫) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hzero i]; ring
  have hmom := V811.moment hd v v
  rw [hsum] at hmom
  have hvm : ⟪v, v⟫ = 0 := by
    have h73 : ((7 : ℕ) : ℝ) / 3 ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hmom.symm).resolve_left h73
  exact inner_self_eq_zero.mp hvm

lemma hasType_designArc0 : HasType (designArc 0) C2v [1, 2, 4] :=
  glue_hasType_designArc_zero

lemma hasType_designArc0_of (hM320 : M320) : HasType (designArc 0) C2v [1, 2, 4] :=
  glue_hasType_designArc_zero_of hM320

/-! ## Stabilizer, full group and near-containment -/

/-- Label permutations preserving the Gram matrix of `X`. -/
def Stable (X : Points 7) : Set (Equiv.Perm (Fin 7)) :=
  {σ | ∀ i j, ⟪X (σ i), X (σ j)⟫ = ⟪X i, X j⟫}

lemma eventually_stable_subset_designArc0 :
    ∀ᶠ Y in 𝓝 (designArc 0), Stable Y ⊆ Stable (designArc 0) := by
  change ∀ᶠ Y in 𝓝 (designArc 0), ∀ σ, σ ∈ Stable Y → σ ∈ Stable (designArc 0)
  rw [eventually_all]
  intro σ
  by_cases hs : σ ∈ Stable (designArc 0)
  · exact Eventually.of_forall (fun _ _ => hs)
  · change ¬ ∀ i j, ⟪designArc 0 (σ i), designArc 0 (σ j)⟫ = ⟪designArc 0 i, designArc 0 j⟫ at hs
    push Not at hs
    obtain ⟨i, j, hij⟩ := hs
    have hc : Continuous (fun Y : Points 7 =>
        ⟪Y (σ i), Y (σ j)⟫ - ⟪Y i, Y j⟫) := by fun_prop
    have hn := hc.continuousAt.eventually_ne (x := designArc 0) (sub_ne_zero.mpr hij)
    filter_upwards [hn] with Y hy h
    exact (hy (sub_eq_zero.mpr (h i j))).elim

lemma exists_pos_stable_subset_designArc0 :
    ∃ ε > 0, ∀ Y : Points 7, dist Y (designArc 0) < ε → Stable Y ⊆ Stable (designArc 0) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp eventually_stable_subset_designArc0
  exact ⟨ε, hε, fun Y hY => h hY⟩

lemma eq_of_apply_eq_of_fullRank {X : Points 7} (hX : FullRank X) {Q R : O}
    (h : ∀ i, Q (X i) = R (X i)) : Q = R := by
  apply LinearIsometryEquiv.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range X) := by rw [hX]; trivial
  refine Submodule.span_induction (p := fun y _ => Q y = R y) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i, rfl⟩
    exact h i
  · simp
  · intro y z _ _ hy hz
    rw [map_add, map_add, hy, hz]
  · intro a y _ hy
    rw [map_smul, map_smul, hy]

lemma ncard_fullGroup_orth (X : Points 7) (Q : O) :
    (FullGroup (fun i => Q (X i))).ncard = (FullGroup X).ncard := by
  rw [glue_fullGroup_orth X Q]
  have himg : {g : E → E | ∃ h ∈ FullGroup X, g = fun x => Q (h (Q.symm x))} =
      (fun h : E → E => fun x => Q (h (Q.symm x))) '' (FullGroup X) := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, hfl⟩; exact ⟨h, hh, hfl.symm⟩
  rw [himg, Set.ncard_image_of_injective]
  intro h1 h2 heq
  funext x
  have := congrArg (fun g : E → E => Q.symm (g (Q x))) heq
  simpa using this

lemma ncard_fullGroup_designArc0 : (FullGroup (designArc 0)).ncard = 4 := by
  obtain ⟨⟨Q, hQ⟩, _⟩ := hasType_designArc0
  have h1 : (FullGroup (fun i => Q (designArc 0 i))).ncard = 4 := by
    rw [hQ, ncard_C2v]
  have h2 := ncard_fullGroup_orth (designArc 0) Q
  change (FullGroup (fun i => Q (designArc 0 i))).ncard = (FullGroup (designArc 0)).ncard at h2
  omega

lemma ncard_fullGroup_designArc0_of (hM320 : M320) :
    (FullGroup (designArc 0)).ncard = 4 := by
  obtain ⟨⟨Q, hQ⟩, _⟩ := hasType_designArc0_of hM320
  have h1 : (FullGroup (fun i => Q (designArc 0 i))).ncard = 4 := by
    rw [hQ, ncard_C2v]
  have h2 := ncard_fullGroup_orth (designArc 0) Q
  change (FullGroup (fun i => Q (designArc 0 i))).ncard = (FullGroup (designArc 0)).ncard at h2
  omega

lemma ncard_stable_eq_fullGroup {X : Points 7} (hXcfg : Configuration X) (hXrk : FullRank X) :
    (Stable X).ncard = (FullGroup X).ncard := by
  classical
  have hex : ∀ σ, σ ∈ Stable X → ∃ Q : O, ∀ i, X (σ i) = Q (X i) := by
    intro σ hσ
    exact gram_align (fun i => X (σ i)) X (fun i j => hσ i j)
  let Qof : (σ : Equiv.Perm (Fin 7)) → σ ∈ Stable X → O :=
    fun σ hσ => Classical.choose (hex σ hσ)
  have Qspec : ∀ σ hσ i, X (σ i) = Qof σ hσ (X i) :=
    fun σ hσ => Classical.choose_spec (hex σ hσ)
  refine Set.ncard_congr (fun σ hσ => (Qof σ hσ : E → E)) ?_ ?_ ?_
  · intro σ hσ
    refine ⟨⟨Qof σ hσ, rfl⟩, ?_⟩
    unfold Preserves
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, Qspec σ hσ i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨X (σ.symm i), ⟨σ.symm i, rfl⟩, by
        rw [← Qspec σ hσ (σ.symm i)]; simp⟩
  · intro σ τ hσ hτ heq
    apply Equiv.ext
    intro i
    apply hXcfg.1
    calc X (σ i) = Qof σ hσ (X i) := Qspec σ hσ i
      _ = Qof τ hτ (X i) := by rw [show (Qof σ hσ : E → E) = (Qof τ hτ : E → E) from heq]
      _ = X (τ i) := (Qspec τ hτ i).symm
  · rintro g ⟨⟨U, hU⟩, hpres⟩
    have hpresU : Preserves X (U : E → E) := by simpa [hU] using hpres
    have hmem : ∀ i, ∃ j, X j = U (X i) := by
      intro i
      have hx : X i ∈ Set.range X := ⟨i, rfl⟩
      have : U (X i) ∈ U '' Set.range X := ⟨X i, hx, rfl⟩
      rw [hpresU] at this
      exact this
    let σfun : Fin 7 → Fin 7 := fun i => Classical.choose (hmem i)
    have hσfun : ∀ i, X (σfun i) = U (X i) := fun i => Classical.choose_spec (hmem i)
    have hinj : Function.Injective σfun := by
      intro i j hij
      apply hXcfg.1
      apply U.injective
      rw [← hσfun i, ← hσfun j, hij]
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective σfun
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hσ : σ ∈ Stable X := by
      intro i j
      change ⟪X (σfun i), X (σfun j)⟫ = ⟪X i, X j⟫
      rw [hσfun i, hσfun j]
      exact U.inner_map_map _ _
    refine ⟨σ, hσ, ?_⟩
    have hfunO : Qof σ hσ = U := by
      apply eq_of_apply_eq_of_fullRank hXrk
      intro i
      exact (Qspec σ hσ i).symm.trans (hσfun i)
    have hfun : (Qof σ hσ : E → E) = (U : E → E) := by rw [hfunO]
    simpa [hU] using hfun

lemma ncard_stable_designArc0 : (Stable (designArc 0)).ncard = 4 := by
  rw [ncard_stable_eq_fullGroup (V811.arc_config 0) fullRank_designArc0,
    ncard_fullGroup_designArc0]

lemma ncard_stable_designArc0_of (hM320 : M320) :
    (Stable (designArc 0)).ncard = 4 := by
  rw [ncard_stable_eq_fullGroup (V811.arc_config 0) fullRank_designArc0,
    ncard_fullGroup_designArc0_of hM320]

/-! ## Full rank persists near the reference arc point -/

def idx3 : Fin 3 → Fin 7 := ![0, 1, 3]

def coordMat (Y : Points 7) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => Y (idx3 i) j

lemma continuous_coordMat :
    Continuous (fun Y : Points 7 => coordMat Y) := by
  have hentry (i : Fin 3) (j : Fin 3) :
      Continuous (fun Y : Points 7 => coordMat Y i j) := by
    have h1 : Continuous (fun Y : Points 7 => Y (idx3 i)) := continuous_apply (idx3 i)
    have h2 : Continuous (fun x : E => x j) := by fun_prop
    exact h2.comp h1
  exact continuous_pi fun i => continuous_pi fun j => hentry i j

lemma det_coordMat_designArc0 :
    (coordMat (designArc 0)).det = V811.ah 0 0 * (Real.sqrt 21 / 6) := by
  have hx0 : V811.ax 0 0 = -((1 + Real.sqrt 14) / 6) := by
    simpa [rawP, rawOfArc] using rawP_0
  have hy0 : V811.ay 0 0 = 0 := by
    simpa [rawP, rawOfArc] using rawP_1
  have hy1 : V811.ay 0 1 = -Real.sqrt 21 / 6 := by
    simpa [rawP, rawOfArc] using rawP_3
  rw [Matrix.det_fin_three]
  simp only [coordMat, Matrix.of_apply, idx3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    V811.d0, V811.d1, V811.d3, V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2,
    hx0, hy0, hy1]
  ring

lemma det_coordMat_designArc0_pos : 0 < (coordMat (designArc 0)).det := by
  rw [det_coordMat_designArc0]
  exact mul_pos (V811.height_pos 0 0) (by positivity)

lemma exists_pos_fullRank_near_designArc0 :
    ∃ ε > 0, ∀ Y : Points 7, dist Y (designArc 0) < ε → FullRank Y := by
  have hcont : Continuous (fun Y : Points 7 => (coordMat Y).det) :=
    continuous_coordMat.matrix_det
  have hne := hcont.continuousAt.eventually_ne (x := designArc 0)
    (ne_of_gt det_coordMat_designArc0_pos)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hne
  refine ⟨ε, hε, fun Y hY => ?_⟩
  have hdet : (coordMat Y).det ≠ 0 := h hY
  unfold FullRank
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hzero : ∀ i, ⟪Y i, v⟫ = 0 := by
    intro i
    exact (Submodule.mem_orthogonal _ v).mp hv (Y i) (Submodule.subset_span ⟨i, rfl⟩)
  have hvec : (fun j : Fin 3 => v j) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    funext i
    have hinner := hzero (idx3 i)
    rw [V811.ip] at hinner
    simpa [Matrix.mulVec, dotProduct, coordMat, Fin.sum_univ_three, mul_comm] using hinner
  apply V811.ext3
  · exact congrFun hvec 0
  · exact congrFun hvec 1
  · exact congrFun hvec 2

/-! ## The two reflections on `designArc 0` -/

lemma reflection_mirrorNormal_eq_diag :
    reflection mirrorNormal = diagFun3 1 1 (-1) := by
  funext p
  apply V811.ext3 <;>
    simp [reflection, mirrorNormal, diagFun3, xyz, V811.ip] <;> ring

lemma flipY_eq_diag : flipY = diagFun3 1 (-1) 1 := by
  funext p
  apply V811.ext3 <;> simp [flipY, diagFun3, xyz]

lemma flipRaw_rawP : flipRaw rawP = tau rawP := by
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [flipRaw_apply0, tau_apply0]
  · rw [flipRaw_apply1, tau_apply1, rawP_1]; ring
  · rw [flipRaw_apply2, tau_apply2, rawP_2, rawP_4]
  · rw [flipRaw_apply3, tau_apply3, rawP_3, rawP_5]; ring
  · rw [flipRaw_apply4, tau_apply4, rawP_2, rawP_4]
  · rw [flipRaw_apply5, tau_apply5, rawP_3, rawP_5]; ring

lemma designArc0_eq_canon_rawP : designArc 0 = canon rawP := by
  rw [← canon_arc 0]
  rfl

lemma flipY_designArc0 (i : Fin 7) :
    flipY (designArc 0 i) = designArc 0 (pairSwap i) := by
  rw [designArc0_eq_canon_rawP]
  calc flipY (canon rawP i) = canon (flipRaw rawP) i := (canon_flipRaw rawP i).symm
    _ = canon (tau rawP) i := by rw [flipRaw_rawP]
    _ = canon rawP (pairSwap i) := canon_tau rawP i

lemma reflZ_designArc0 (i : Fin 7) :
    diagFun3 1 1 (-1) (designArc 0 i) = designArc 0 (stdPair i) := by
  rw [← reflection_mirrorNormal_eq_diag]
  exact glue_refl_designArc 0 i

/-! ## Preserves lemmas -/

lemma preserves_id (X : Points 7) : Preserves X id := by
  simp [Preserves]

lemma preserves_comp {X : Points 7} {f g : E → E}
    (hg : Preserves X g) (hf : Preserves X f) : Preserves X (g ∘ f) := by
  unfold Preserves at *
  rw [Set.image_comp, hf, hg]

lemma preserves_diag_1pf {X : Points 7} (hrefl : Preserves X (reflection mirrorNormal))
    (hflip : Preserves X flipY) {d f : ℝ} (hd : Sign d) (hf : Sign f) :
    Preserves X (diagFun3 1 d f) := by
  rcases hd with rfl | rfl <;> rcases hf with rfl | rfl
  · have : diagFun3 1 1 1 = id := by funext p; apply V811.ext3 <;> simp [diagFun3, xyz]
    rw [this]; exact preserves_id X
  · have h : diagFun3 1 1 (-1) = reflection mirrorNormal := reflection_mirrorNormal_eq_diag.symm
    rw [h]; exact hrefl
  · have h : diagFun3 1 (-1) 1 = flipY := flipY_eq_diag.symm
    rw [h]; exact hflip
  · have hcomp : diagFun3 1 (-1) (-1) = diagFun3 1 1 (-1) ∘ diagFun3 1 (-1) 1 := by
      funext p; apply V811.ext3 <;> simp [diagFun3, xyz]
    rw [hcomp]
    exact preserves_comp (by rwa [reflection_mirrorNormal_eq_diag] at hrefl)
      (by rwa [flipY_eq_diag] at hflip)

lemma exists_perm_of_preserves_O {X : Points 7} (hX : Configuration X) (U : O)
    (hU : Preserves X (U : E → E)) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, U (X i) = X (σ i) := by
  classical
  have hmem : ∀ i, ∃ j, U (X i) = X j := by
    intro i
    have hx : X i ∈ Set.range X := ⟨i, rfl⟩
    have : U (X i) ∈ U '' Set.range X := ⟨X i, hx, rfl⟩
    rw [hU] at this
    rcases this with ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  let σf : Fin 7 → Fin 7 := fun i => Classical.choose (hmem i)
  have hσf : ∀ i, U (X i) = X (σf i) := fun i => Classical.choose_spec (hmem i)
  have hinj : Function.Injective σf := by
    intro i j hij
    apply hX.1
    apply U.injective
    rw [hσf i, hσf j, hij]
  refine ⟨Equiv.ofBijective σf ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, fun i => ?_⟩
  exact hσf i


/-! ## The diagonal group fixing the first coordinate -/

def Hset : Set (E → E) :=
  {g : E → E | ∃ d f : ℝ, Sign d ∧ Sign f ∧ g = diagFun3 1 d f}

lemma ncard_Hset : Hset.ncard = 4 := by
  unfold Hset
  let f : Fin 2 × Bool → (E → E) := fun q =>
    diagFun3 1 (if q.1 = 0 then 1 else -1) (if q.2 then 1 else -1)
  have hset : {g : E → E | ∃ d f : ℝ, Sign d ∧ Sign f ∧ g = diagFun3 1 d f} = Set.range f := by
    ext g; constructor
    · rintro ⟨d, f0, hd, hf, rfl⟩
      rcases hd with rfl | rfl
      · rcases hf with rfl | rfl
        · exact ⟨(0, true), rfl⟩
        · exact ⟨(0, false), rfl⟩
      · rcases hf with rfl | rfl
        · exact ⟨(1, true), rfl⟩
        · exact ⟨(1, false), rfl⟩
    · rintro ⟨q, rfl⟩
      dsimp [f]
      by_cases h1 : q.1 = 0 <;> by_cases h2 : q.2
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp [h1, h2]⟩
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp [h1, h2]⟩
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp [h1, h2]⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp [h1, h2]⟩
  rw [hset, Set.ncard_range_of_injective]
  · simp
  · intro q r h
    have h1 := congrArg (fun g : E → E => g (xyz 0 1 0) 1) h
    have h2 := congrArg (fun g : E → E => g (xyz 0 0 1) 2) h
    simp [f, diagFun3, xyz] at h1 h2
    rcases q with ⟨q1, q2⟩
    rcases r with ⟨r1, r2⟩
    simp only [f] at h1 h2
    apply Prod.ext
    · fin_cases q1 <;> fin_cases r1 <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false] at h1 ⊢ <;>
        try norm_num at h1
    · cases q2 <;> cases r2 <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, reduceIte] at h2 ⊢ <;>
        try norm_num at h2

lemma mem_Hset_diag {d f : ℝ} (hd : Sign d) (hf : Sign f) :
    diagFun3 1 d f ∈ Hset := ⟨d, f, hd, hf, rfl⟩

lemma diagO3_mem_fullGroup {X : Points 7} {d f : ℝ} (hd : Sign d) (hf : Sign f)
    (hpres : Preserves X (diagFun3 1 d f)) :
    (diagFun3 1 d f) ∈ FullGroup X := by
  refine ⟨⟨diagO3 1 d f sign_one hd hf, ?_⟩, hpres⟩
  exact diagO3_coe 1 d f (Or.inl rfl) hd hf

lemma reflection_mem_fullGroup_of {X : Points 7}
    (hpres : Preserves X (reflection mirrorNormal)) :
    (reflection mirrorNormal) ∈ FullGroup X := by
  have := diagO3_mem_fullGroup (X := X) (d := 1) (f := -1) sign_one sign_neg_one
    (by rwa [← reflection_mirrorNormal_eq_diag])
  simpa [reflection_mirrorNormal_eq_diag] using this

lemma flipY_mem_fullGroup_of {X : Points 7} (hpres : Preserves X flipY) :
    flipY ∈ FullGroup X := by
  have := diagO3_mem_fullGroup (X := X) (d := -1) (f := 1) sign_neg_one sign_one
    (by rwa [← flipY_eq_diag])
  simpa [flipY_eq_diag] using this

/-! ## Action of the two reflections on the canonical slice -/

lemma pairSwap_invol (i : Fin 7) : pairSwap (pairSwap i) = i := by
  fin_cases i <;> simp [pairSwap_0, pairSwap_1, pairSwap_2, pairSwap_3, pairSwap_4,
    pairSwap_5, pairSwap_6]

lemma refl_canon (r : V6) (i : Fin 7) :
    reflection mirrorNormal (canon r i) = canon r (stdPair i) := by
  fin_cases i <;>
    simp [canon, stdPair_zero, stdPair_one, stdPair_two, stdPair_three, stdPair_four,
      stdPair_five, stdPair_six, pairPoint, pairBack, glue_refl_mirrorNormal_xyz]

lemma flipY_canon_of_T {r : V6} (hT : T r = r) (i : Fin 7) :
    flipY (canon r i) = canon r (pairSwap i) := by
  have h := canon_T r (pairSwap i)
  rw [hT, pairSwap_invol] at h
  exact h.symm

lemma preserves_refl_canon (r : V6) :
    Preserves (canon r) (reflection mirrorNormal) := by
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨stdPair i, (refl_canon r i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨canon r (stdPair i), ⟨stdPair i, rfl⟩, ?_⟩
    rw [refl_canon, stdPair_invol]

lemma preserves_flipY_canon_of_T {r : V6} (hT : T r = r) :
    Preserves (canon r) flipY := by
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨pairSwap i, (flipY_canon_of_T hT i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨canon r (pairSwap i), ⟨pairSwap i, rfl⟩, ?_⟩
    rw [flipY_canon_of_T hT, pairSwap_invol]

/-! ## The four label permutations produced by the two reflections -/

lemma stable_one (X : Points 7) : (1 : Equiv.Perm (Fin 7)) ∈ Stable X := by
  intro i j
  simp

lemma stable_mul {X : Points 7} {σ τ : Equiv.Perm (Fin 7)}
    (hσ : σ ∈ Stable X) (hτ : τ ∈ Stable X) : σ * τ ∈ Stable X := by
  intro i j
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [hσ (τ i) (τ j), hτ i j]

lemma inner_diagFun3 {e d f : ℝ} (he : Sign e) (hd : Sign d) (hf : Sign f) (x y : E) :
    ⟪diagFun3 e d f x, diagFun3 e d f y⟫ = ⟪x, y⟫ := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hf2 : f ^ 2 = 1 := by rcases hf with rfl | rfl <;> norm_num
  rw [V811.ip, V811.ip]
  simp only [diagFun3, V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2]
  linear_combination (x 0 * y 0) * he2 + (x 1 * y 1) * hd2 + (x 2 * y 2) * hf2

lemma stdPair_mem_stable_designArc0 : stdPair ∈ Stable (designArc 0) := by
  intro i j
  rw [← reflZ_designArc0 i, ← reflZ_designArc0 j]
  exact inner_diagFun3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) _ _

lemma pairSwap_mem_stable_designArc0 : pairSwap ∈ Stable (designArc 0) := by
  intro i j
  rw [← flipY_designArc0 i, ← flipY_designArc0 j]
  exact flipY_inner _ _

/-- The four permutations generated by `stdPair` and `pairSwap`. -/
def S4 : Set (Equiv.Perm (Fin 7)) := {1, stdPair, pairSwap, stdPair * pairSwap}

lemma ncard_S4 : S4.ncard = 4 := by
  have h : S4 = ↑({1, stdPair, pairSwap, stdPair * pairSwap} : Finset (Equiv.Perm (Fin 7))) := by
    ext σ
    simp [S4]
  rw [h, Set.ncard_coe_finset]
  decide

lemma S4_subset_stable_designArc0 : S4 ⊆ Stable (designArc 0) := by
  intro σ hσ
  simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · exact stable_one _
  · exact stdPair_mem_stable_designArc0
  · exact pairSwap_mem_stable_designArc0
  · exact stable_mul stdPair_mem_stable_designArc0 pairSwap_mem_stable_designArc0

lemma stable_designArc0_eq_S4 : Stable (designArc 0) = S4 := by
  have hle : (Stable (designArc 0)).ncard ≤ S4.ncard := by
    rw [ncard_S4, ncard_stable_designArc0]
  exact (Set.eq_of_subset_of_ncard_le S4_subset_stable_designArc0 hle
    (Set.toFinite (Stable (designArc 0)))).symm

lemma stable_designArc0_eq_S4_of (hM320 : M320) : Stable (designArc 0) = S4 := by
  have hle : (Stable (designArc 0)).ncard ≤ S4.ncard := by
    rw [ncard_S4, ncard_stable_designArc0_of hM320]
  exact (Set.eq_of_subset_of_ncard_le S4_subset_stable_designArc0 hle
    (Set.toFinite (Stable (designArc 0)))).symm

/-! ## Identifying the full group of a `T`-fixed canonical configuration -/

lemma S4_subset_stable_canon {r : V6} (hT : T r = r) : S4 ⊆ Stable (canon r) := by
  intro σ hσ
  simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · exact stable_one _
  · intro i j
    rw [← refl_canon r i, ← refl_canon r j, reflection_mirrorNormal_eq_diag]
    exact inner_diagFun3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) _ _
  · intro i j
    rw [← flipY_canon_of_T hT i, ← flipY_canon_of_T hT j]
    exact flipY_inner _ _
  · intro i j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have h1 : stdPair ∈ Stable (canon r) := by
      intro a b
      rw [← refl_canon r a, ← refl_canon r b, reflection_mirrorNormal_eq_diag]
      exact inner_diagFun3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) _ _
    have h2 : pairSwap ∈ Stable (canon r) := by
      intro a b
      rw [← flipY_canon_of_T hT a, ← flipY_canon_of_T hT b]
      exact flipY_inner _ _
    exact h1 (pairSwap i) (pairSwap j) |>.trans (h2 i j)

lemma diagFun3_one (p : E) : diagFun3 1 1 1 p = p := by
  apply V811.ext3 <;> simp [diagFun3, xyz]

lemma diagFun3_comp (p : E) :
    diagFun3 1 (-1) (-1) p = diagFun3 1 1 (-1) (diagFun3 1 (-1) 1 p) := by
  apply V811.ext3 <;> simp [diagFun3, xyz]

lemma eq_diag_of_apply_eq {X : Points 7} (hX : FullRank X) {U : O} {d f : ℝ}
    (hd : Sign d) (hf : Sign f) (h : ∀ i, U (X i) = diagFun3 1 d f (X i)) :
    (U : E → E) = diagFun3 1 d f := by
  have hO : U = diagO3 1 d f sign_one hd hf := by
    apply eq_of_apply_eq_of_fullRank hX
    intro i
    rw [diagO3_coe]
    exact h i
  rw [hO, diagO3_coe]

lemma fullGroup_canon_eq_Hset {r : V6} (hcfg : Configuration (canon r))
    (hrank : FullRank (canon r))
    (hsub : Stable (canon r) ⊆ Stable (designArc 0)) (hT : T r = r) :
    FullGroup (canon r) = Hset := by
  have hStab : Stable (canon r) = S4 := by
    apply Set.Subset.antisymm _ (S4_subset_stable_canon hT)
    intro σ hσ
    rw [← stable_designArc0_eq_S4]
    exact hsub hσ
  have hHsub : Hset ⊆ FullGroup (canon r) := by
    intro g hg
    rcases hg with ⟨d, f, hd, hf, rfl⟩
    exact diagO3_mem_fullGroup hd hf
      (preserves_diag_1pf (preserves_refl_canon r) (preserves_flipY_canon_of_T hT) hd hf)
  have hncardFG : (FullGroup (canon r)).ncard = 4 := by
    rw [← ncard_stable_eq_fullGroup hcfg hrank, hStab, ncard_S4]
  have hle : (FullGroup (canon r)).ncard ≤ Hset.ncard := by
    rw [hncardFG, ncard_Hset]
  have hfin : (FullGroup (canon r)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncardFG]; norm_num)
  exact (Set.eq_of_subset_of_ncard_le hHsub hle hfin).symm

lemma fullGroup_canon_eq_Hset_of (hM320 : M320) {r : V6}
    (hcfg : Configuration (canon r))
    (hrank : FullRank (canon r))
    (hsub : Stable (canon r) ⊆ Stable (designArc 0)) (hT : T r = r) :
    FullGroup (canon r) = Hset := by
  have hStab : Stable (canon r) = S4 := by
    apply Set.Subset.antisymm _ (S4_subset_stable_canon hT)
    intro σ hσ
    rw [← stable_designArc0_eq_S4_of hM320]
    exact hsub hσ
  have hHsub : Hset ⊆ FullGroup (canon r) := by
    intro g hg
    rcases hg with ⟨d, f, hd, hf, rfl⟩
    exact diagO3_mem_fullGroup hd hf
      (preserves_diag_1pf (preserves_refl_canon r) (preserves_flipY_canon_of_T hT) hd hf)
  have hncardFG : (FullGroup (canon r)).ncard = 4 := by
    rw [← ncard_stable_eq_fullGroup hcfg hrank, hStab, ncard_S4]
  have hle : (FullGroup (canon r)).ncard ≤ Hset.ncard := by
    rw [hncardFG, ncard_Hset]
  have hfin : (FullGroup (canon r)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncardFG]; norm_num)
  exact (Set.eq_of_subset_of_ncard_le hHsub hle hfin).symm

/-! ## Conjugating the diagonal group to `C2v` -/

lemma swapXZ_conj_diag (d f : ℝ) :
    (fun x : E => swapXZFun (diagFun3 1 d f (swapXZFun x))) = diagFun3 f d 1 := by
  funext x
  apply V811.ext3 <;> simp [swapXZFun, diagFun3, xyz]

lemma swapXZO_symm_coe : ((swapXZO.symm : O) : E → E) = swapXZFun := by
  have h : ((swapXZO.symm : O) : E → E) = (swapXZO : E → E) := by
    funext x
    apply swapXZO.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (swapXZO_invol x).symm
  rw [h, swapXZO_coe]

lemma fullGroup_swap_canon_eq_C2v {r : V6} (hFG : FullGroup (canon r) = Hset) :
    FullGroup (fun i => swapXZO (canon r i)) = C2v := by
  rw [glue_fullGroup_orth (canon r) swapXZO, hFG, C2v_eq]
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    rcases hh with ⟨d, f, hd, hf, rfl⟩
    refine ⟨f, d, hf, hd, ?_⟩
    funext x
    rw [swapXZO_symm_coe, show swapXZO (diagFun3 1 d f (swapXZFun x)) =
      swapXZFun (diagFun3 1 d f (swapXZFun x)) from by rw [swapXZO_coe]]
    exact congrFun (swapXZ_conj_diag d f) x
  · rintro ⟨e, d, he, hd, rfl⟩
    refine ⟨diagFun3 1 d e, ⟨d, e, hd, he, rfl⟩, ?_⟩
    funext x
    rw [swapXZO_symm_coe, show swapXZO (diagFun3 1 d e (swapXZFun x)) =
      swapXZFun (diagFun3 1 d e (swapXZFun x)) from by rw [swapXZO_coe]]
    exact congrFun (swapXZ_conj_diag d e) x

/-! ## Orbits of the canonical configuration under `Hset` -/

lemma diag_11_canon (r : V6) (i : Fin 7) :
    diagFun3 1 1 1 (canon r i) = canon r i := diagFun3_one _

lemma diag_1m1_canon (r : V6) (i : Fin 7) :
    diagFun3 1 1 (-1) (canon r i) = canon r (stdPair i) := by
  rw [← reflection_mirrorNormal_eq_diag]
  exact refl_canon r i

lemma diag_m11_canon {r : V6} (hT : T r = r) (i : Fin 7) :
    diagFun3 1 (-1) 1 (canon r i) = canon r (pairSwap i) := by
  rw [← flipY_eq_diag]
  exact flipY_canon_of_T hT i

lemma diag_m1m1_canon {r : V6} (hT : T r = r) (i : Fin 7) :
    diagFun3 1 (-1) (-1) (canon r i) = canon r (stdPair (pairSwap i)) := by
  rw [diagFun3_comp, ← reflection_mirrorNormal_eq_diag, ← flipY_eq_diag,
    flipY_canon_of_T hT i, refl_canon]

lemma orbit_canon_eq {r : V6} (hT : T r = r) (hFG : FullGroup (canon r) = Hset) (i : Fin 7) :
    orbit (FullGroup (canon r)) (canon r i) =
      {canon r i, canon r (stdPair i), canon r (pairSwap i), canon r (stdPair (pairSwap i))} := by
  rw [hFG]
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hg with ⟨d, f, hd, hf, rfl⟩
    rcases hd with rfl | rfl <;> rcases hf with rfl | rfl
    · rw [diag_11_canon]; simp
    · rw [diag_1m1_canon]; simp
    · rw [diag_m11_canon hT]; simp
    · rw [diag_m1m1_canon hT]; simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨id, ?_, by simp⟩
      refine ⟨1, 1, sign_one, sign_one, ?_⟩
      funext p; exact (diagFun3_one p).symm
    · refine ⟨diagFun3 1 1 (-1), mem_Hset_diag sign_one sign_neg_one, ?_⟩
      exact diag_1m1_canon r i
    · refine ⟨diagFun3 1 (-1) 1, mem_Hset_diag sign_neg_one sign_one, ?_⟩
      exact diag_m11_canon hT i
    · refine ⟨diagFun3 1 (-1) (-1), mem_Hset_diag sign_neg_one sign_neg_one, ?_⟩
      exact diag_m1m1_canon hT i

lemma orbit_canon0 {r : V6} (hT : T r = r) (hFG : FullGroup (canon r) = Hset) :
    orbit (FullGroup (canon r)) (canon r 0) = {canon r 0} := by
  rw [orbit_canon_eq hT hFG 0]
  simp [stdPair_zero, pairSwap_0]

lemma orbit_canon1 {r : V6} (hT : T r = r) (hFG : FullGroup (canon r) = Hset) :
    orbit (FullGroup (canon r)) (canon r 1) = {canon r 1, canon r 2} := by
  rw [orbit_canon_eq hT hFG 1]
  simp [stdPair_one, pairSwap_1]

lemma orbit_canon3 {r : V6} (hT : T r = r) (hFG : FullGroup (canon r) = Hset) :
    orbit (FullGroup (canon r)) (canon r 3) =
      {canon r 3, canon r 4, canon r 5, canon r 6} := by
  rw [orbit_canon_eq hT hFG 3]
  simp [stdPair_three, pairSwap_3, stdPair_five]

lemma ncard_canon_3456 {r : V6} (hcfg : Configuration (canon r)) :
    ({canon r 3, canon r 4, canon r 5, canon r 6} : Set E).ncard = 4 := by
  have hne : ∀ i j : Fin 7, i ≠ j → canon r i ≠ canon r j :=
    fun i j hij h => hij (hcfg.1 h)
  have h1 : canon r 3 ∉ ({canon r 4, canon r 5, canon r 6} : Set E) := by
    simp [hne 3 4 (by norm_num), hne 3 5 (by norm_num), hne 3 6 (by norm_num)]
  have h2 : canon r 4 ∉ ({canon r 5, canon r 6} : Set E) := by
    simp [hne 4 5 (by norm_num), hne 4 6 (by norm_num)]
  have h3 : canon r 5 ∉ ({canon r 6} : Set E) := by
    simp [hne 5 6 (by norm_num)]
  have hf6 : ({canon r 6} : Set E).Finite := Set.finite_singleton _
  have hf56 : ({canon r 5, canon r 6} : Set E).Finite := Set.Finite.insert _ hf6
  have hf456 : ({canon r 4, canon r 5, canon r 6} : Set E).Finite := Set.Finite.insert _ hf56
  rw [show ({canon r 3, canon r 4, canon r 5, canon r 6} : Set E) =
      insert (canon r 3) (insert (canon r 4) (insert (canon r 5) {canon r 6})) from rfl,
    Set.ncard_insert_of_notMem h1 hf456, Set.ncard_insert_of_notMem h2 hf56,
    Set.ncard_insert_of_notMem h3 hf6, Set.ncard_singleton]

lemma orbitSizes_canon {r : V6} (hcfg : Configuration (canon r)) (hT : T r = r)
    (hFG : FullGroup (canon r) = Hset) :
    OrbitSizes (canon r) (FullGroup (canon r)) [1, 2, 4] := by
  classical
  let p : Fin 3 → E := ![canon r 0, canon r 1, canon r 3]
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i
    · constructor
      · exact ⟨0, by simp [p]⟩
      · change (orbit (FullGroup (canon r)) (canon r 0)).ncard = ([1, 2, 4] : List ℕ).get 0
        rw [orbit_canon0 hT hFG, Set.ncard_singleton]
        rfl
    · constructor
      · exact ⟨1, by simp [p]⟩
      · change (orbit (FullGroup (canon r)) (canon r 1)).ncard = ([1, 2, 4] : List ℕ).get 1
        rw [orbit_canon1 hT hFG, Set.ncard_pair]
        · rfl
        · intro h
          have := hcfg.1 h
          norm_num at this
    · constructor
      · exact ⟨3, by simp [p]⟩
      · change (orbit (FullGroup (canon r)) (canon r 3)).ncard = ([1, 2, 4] : List ℕ).get 2
        rw [orbit_canon3 hT hFG, ncard_canon_3456 hcfg]
        rfl
  · intro x hx
    rcases hx with ⟨i, rfl⟩
    have hmem : ∀ (i : Fin 7) (j : Fin 3),
        canon r i ∈ orbit (FullGroup (canon r)) (p j) ↔
        (j = 0 ∧ i = 0) ∨ (j = 1 ∧ (i = 1 ∨ i = 2)) ∨
          (j = 2 ∧ (i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6)) := by
      intro i j
      fin_cases j
      · simp [p, orbit_canon0 hT hFG, hcfg.1.eq_iff]
      · simp [p, orbit_canon1 hT hFG, hcfg.1.eq_iff]
      · simp [p, orbit_canon3 hT hFG, hcfg.1.eq_iff]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · refine ⟨0, (hmem 0 0).mpr (by simp), fun j hj => ?_⟩
      change canon r 0 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl
    · refine ⟨1, (hmem 1 1).mpr (by simp), fun j hj => ?_⟩
      change canon r 1 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl
    · refine ⟨1, (hmem 2 1).mpr (by simp), fun j hj => ?_⟩
      change canon r 2 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl
    · refine ⟨2, (hmem 3 2).mpr (by simp), fun j hj => ?_⟩
      change canon r 3 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl
    · refine ⟨2, (hmem 4 2).mpr (by simp), fun j hj => ?_⟩
      change canon r 4 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl
    · refine ⟨2, (hmem 5 2).mpr (by simp), fun j hj => ?_⟩
      change canon r 5 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl
    · refine ⟨2, (hmem 6 2).mpr (by simp), fun j hj => ?_⟩
      change canon r 6 ∈ orbit (FullGroup (canon r)) (p j) at hj
      rw [hmem] at hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq] at hj ⊢ <;> simp at hj <;> rfl

/-- Main output of item (4): a `T`-fixed canonical configuration close to the
reference arc point has exact type `C2v [1,2,4]`. -/
theorem exists_eps_hasType_canon_fixedT :
    ∃ ε > 0, ∀ (r : V6), Configuration (canon r) →
      dist (canon r) (designArc 0) < ε → T r = r → HasType (canon r) C2v [1, 2, 4] := by
  obtain ⟨ε1, hε1, hstab⟩ := exists_pos_stable_subset_designArc0
  obtain ⟨ε2, hε2, hrank⟩ := exists_pos_fullRank_near_designArc0
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun r hcfg hclose hT => ?_⟩
  have hclose1 : dist (canon r) (designArc 0) < ε1 := lt_of_lt_of_le hclose (min_le_left _ _)
  have hclose2 : dist (canon r) (designArc 0) < ε2 := lt_of_lt_of_le hclose (min_le_right _ _)
  have hsub : Stable (canon r) ⊆ Stable (designArc 0) := hstab (canon r) hclose1
  have hrk : FullRank (canon r) := hrank (canon r) hclose2
  have hFG : FullGroup (canon r) = Hset := fullGroup_canon_eq_Hset hcfg hrk hsub hT
  exact ⟨⟨swapXZO, fullGroup_swap_canon_eq_C2v hFG⟩, orbitSizes_canon hcfg hT hFG⟩

theorem exists_eps_hasType_canon_fixedT_of (hM320 : M320) :
    ∃ ε > 0, ∀ (r : V6), Configuration (canon r) →
      dist (canon r) (designArc 0) < ε → T r = r → HasType (canon r) C2v [1, 2, 4] := by
  obtain ⟨ε1, hε1, hstab⟩ := exists_pos_stable_subset_designArc0
  obtain ⟨ε2, hε2, hrank⟩ := exists_pos_fullRank_near_designArc0
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun r hcfg hclose hT => ?_⟩
  have hclose1 : dist (canon r) (designArc 0) < ε1 := lt_of_lt_of_le hclose (min_le_left _ _)
  have hclose2 : dist (canon r) (designArc 0) < ε2 := lt_of_lt_of_le hclose (min_le_right _ _)
  have hsub : Stable (canon r) ⊆ Stable (designArc 0) := hstab (canon r) hclose1
  have hrk : FullRank (canon r) := hrank (canon r) hclose2
  have hFG : FullGroup (canon r) = Hset := fullGroup_canon_eq_Hset_of hM320 hcfg hrk hsub hT
  exact ⟨⟨swapXZO, fullGroup_swap_canon_eq_C2v hFG⟩, orbitSizes_canon hcfg hT hFG⟩

end Sphere.Work.M815.M3
