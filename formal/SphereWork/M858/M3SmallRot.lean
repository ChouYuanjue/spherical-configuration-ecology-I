import SphereWork.M858.M3Rotate

/-! Rotation curves: continuity, eventual configuration, rank preservation,
    and grouping preservation for block rotations. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-! ### Continuity and limits of rotation curves -/

lemma continuous_rotAxis_coord (u x : E) (a : Fin 3) :
    Continuous (fun θ : ℝ => (rotAxis u θ x) a) := by
  have hfun : (fun θ : ℝ => (rotAxis u θ x) a) =
      fun θ => Real.cos θ * x a + Real.sin θ * (spin u x) a +
        (1 - Real.cos θ) * ⟪u, x⟫ * u a := by
    funext θ
    rw [rotAxis_apply]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xyz]
  rw [hfun]
  fun_prop

lemma continuous_rotPoints_coord (S : Finset (Fin 7)) (u : E) (X : Points 7) (i : Fin 7)
    (a : Fin 3) : Continuous (fun θ : ℝ => rotPoints S u θ X i a) := by
  by_cases hi : i ∈ S
  · have hfun : (fun θ : ℝ => rotPoints S u θ X i a) =
        fun θ => (rotAxis u θ (X i)) a := by
      funext θ; simp [hi]
    rw [hfun]
    exact continuous_rotAxis_coord u (X i) a
  · have hfun : (fun θ : ℝ => rotPoints S u θ X i a) = fun _ => X i a := by
      funext θ; simp [hi]
    rw [hfun]
    exact continuous_const

lemma continuous_E_of_coords {f : ℝ → E}
    (h : ∀ a : Fin 3, Continuous (fun θ => f θ a)) : Continuous f := by
  have hpi : Continuous (fun θ => fun a : Fin 3 => f θ a) := continuous_pi h
  have h2 : Continuous (fun θ =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm (fun a => f θ a)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
  convert h2 using 1
  funext θ
  apply PiLp.ext
  intro a
  rfl

lemma tendsto_E_of_coords {f : ℝ → E} {x : E}
    (h : ∀ a : Fin 3, Tendsto (fun θ => f θ a) (𝓝 0) (𝓝 (x a))) :
    Tendsto f (𝓝 0) (𝓝 x) := by
  have hpi : Tendsto (fun θ => fun a : Fin 3 => f θ a) (𝓝 0) (𝓝 (fun a => x a)) :=
    tendsto_pi_nhds.mpr h
  have h2 := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.tendsto
    (fun a : Fin 3 => x a)).comp hpi
  have hx : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
      (fun a : Fin 3 => x a) = x := by
    apply PiLp.ext; intro a; rfl
  have hfun : (fun θ => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
      (fun a : Fin 3 => f θ a)) = f := by
    funext θ; apply PiLp.ext; intro a; rfl
  simp only [Function.comp_def] at h2
  rwa [hx, hfun] at h2

lemma continuous_rotPoints_point (S : Finset (Fin 7)) (u : E) (X : Points 7) (i : Fin 7) :
    Continuous (fun θ : ℝ => rotPoints S u θ X i) :=
  continuous_E_of_coords (continuous_rotPoints_coord S u X i)

lemma tendsto_rotPoints_zero (S : Finset (Fin 7)) (u : E) (X : Points 7) :
    Tendsto (fun θ : ℝ => rotPoints S u θ X) (𝓝 0) (𝓝 X) := by
  rw [tendsto_pi_nhds]
  intro i
  have hcont := continuous_rotPoints_point S u X i
  have hval : rotPoints S u 0 X i = X i := by
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  rw [← hval]
  exact hcont.tendsto 0

lemma norm_rotPoints {X : Points 7} {S : Finset (Fin 7)} {u : E} (hu : ‖u‖ = 1)
    (hX : ∀ i, ‖X i‖ = 1) (θ : ℝ) : ∀ i, ‖rotPoints S u θ X i‖ = 1 := by
  intro i
  by_cases hi : i ∈ S
  · rw [rotPoints_apply_in hi]
    have hsq : ‖rotAxis u θ (X i)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, rotAxis_inner u hu θ (X i) (X i),
        real_inner_self_eq_norm_sq, hX i, one_pow]
    nlinarith [norm_nonneg (rotAxis u θ (X i))]
  · rw [rotPoints_apply_out hi]; exact hX i

lemma eventually_configuration_rotPoints {X : Points 7} (hconf : Configuration X)
    {u : E} (hu : ‖u‖ = 1) (S : Finset (Fin 7)) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), Configuration (rotPoints S u θ X) := by
  have hpair : ∀ i j : Fin 7, i ≠ j →
      ∀ᶠ θ in 𝓝 (0 : ℝ), rotPoints S u θ X i ≠ rotPoints S u θ X j := by
    intro i j hij
    have hne : X i ≠ X j := fun h => hij (hconf.1 h)
    have hex : ∃ a : Fin 3, X i a ≠ X j a := by
      by_contra h
      push_neg at h
      apply hne
      apply PiLp.ext
      intro a
      exact h a
    obtain ⟨a, ha⟩ := hex
    let g : ℝ → ℝ := fun θ => rotPoints S u θ X i a - rotPoints S u θ X j a
    have hcont : Continuous g :=
      (continuous_rotPoints_coord S u X i a).sub (continuous_rotPoints_coord S u X j a)
    have hg0 : g 0 ≠ 0 := by
      have hi0 : rotPoints S u 0 X i = X i := by by_cases hi : i ∈ S <;> simp [hi]
      have hj0 : rotPoints S u 0 X j = X j := by by_cases hj : j ∈ S <;> simp [hj]
      simp only [g, hi0, hj0]
      exact sub_ne_zero.mpr ha
    have htend : Tendsto g (𝓝 (0 : ℝ)) (𝓝 (g 0)) := hcont.tendsto 0
    have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), g θ ≠ 0 :=
      htend.eventually_ne (by rw [ne_eq]; exact hg0)
    filter_upwards [hev] with θ hθ hEq
    apply hθ
    simp only [g]
    have := congrArg (fun z : E => z a) hEq
    simpa using sub_eq_zero.mpr this
  have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 → rotPoints S u θ X p.1 ≠ rotPoints S u θ X p.2 := by
    rw [eventually_all]
    intro p
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall (fun θ h => absurd hp h)
    · filter_upwards [hpair p.1 p.2 hp] with θ hθ
      intro _
      exact hθ
  have hfin : ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∀ i j : Fin 7, i ≠ j → rotPoints S u θ X i ≠ rotPoints S u θ X j := by
    filter_upwards [h1] with θ hθ i j hij
    exact hθ (i, j) hij
  filter_upwards [hfin] with θ hθ
  refine ⟨fun i j hij => ?_, fun i => norm_rotPoints hu hconf.2 θ i⟩
  by_contra hne
  exact hθ i j hne hij

lemma fullRank_rotPoints_of_subset_fixed {X : Points 7} {S : Finset (Fin 7)}
    {u : E} {θ : ℝ} {B : Finset (Fin 7)}
    (hfix : ∀ i ∈ B, i ∉ S)
    (hspan : Submodule.span ℝ (Set.range (fun i : B => X i.val)) = ⊤) :
    FullRank (rotPoints S u θ X) := by
  unfold FullRank
  rw [eq_top_iff]
  rw [← hspan]
  apply Submodule.span_mono
  rintro x ⟨i, rfl⟩
  refine ⟨i.val, ?_⟩
  rw [rotPoints_apply_out (hfix i i.property)]

lemma fullRank_four_subset (hM855 : M855) {X : Points 7} (hX : smallSeven X)
    (B : Finset (Fin 7)) (hB : 4 ≤ B.card) :
    Submodule.span ℝ (Set.range (fun i : B => X i.val)) = ⊤ := by
  obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq (s := B) (n := 4) hB
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
  let f : Fin 4 → Fin 7 := fun k => (e k).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hFR : FullRank (X ∘ f) := (hM855 X hX).2.1 f hf
  unfold FullRank at hFR
  rw [eq_top_iff, ← hFR]
  apply Submodule.span_mono
  rintro x ⟨k, rfl⟩
  exact ⟨⟨f k, hSB (e k).property⟩, rfl⟩

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

/-! ### Preservation of Gram values under a block rotation -/

lemma gramEdges_rotPoints_eq_of_mem_U {X : Points 7} {U : Finset (Fin 7)} {u : E}
    (hu : ‖u‖ = 1) (θ : ℝ) {e : ChordIndex 7} (he : e ∈ edgesIn U) :
    gramEdges (rotPoints U u θ X) e = gramEdges X e := by
  obtain ⟨h1, h2⟩ := he
  unfold gramEdges
  simp only [rotPoints, if_pos h1, if_pos h2]
  exact rotAxis_inner u hu θ (X e.val.1) (X e.val.2)

lemma gramEdges_rotPoints_eq_of_mem_V_disjoint {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} (θ : ℝ) (hdisj : ∀ i, i ∈ U → i ∈ V → False)
    {e : ChordIndex 7} (he : e ∈ edgesIn V) :
    gramEdges (rotPoints U u θ X) e = gramEdges X e := by
  obtain ⟨h1, h2⟩ := he
  have h1U : e.val.1 ∉ U := fun h => hdisj e.val.1 h h1
  have h2U : e.val.2 ∉ U := fun h => hdisj e.val.2 h h2
  simp only [gramEdges, rotPoints, if_neg h1U, if_neg h2U]

lemma gramEdges_rotPoints_eq_of_mem_V_shared {X : Points 7} {U V : Finset (Fin 7)} {p : Fin 7}
    {u : E} (θ : ℝ) (hpfix : rotAxis u θ (X p) = X p)
    (hinter : ∀ i, i ∈ U → i ∈ V → i = p)
    {e : ChordIndex 7} (he : e ∈ edgesIn V) :
    gramEdges (rotPoints U u θ X) e = gramEdges X e := by
  obtain ⟨h1, h2⟩ := he
  by_cases h1U : e.val.1 ∈ U
  · have h1p : e.val.1 = p := hinter e.val.1 h1U h1
    have h2U : e.val.2 ∉ U := by
      intro h2U
      have h2p : e.val.2 = p := hinter e.val.2 h2U h2
      exact e.property.ne (h1p.trans h2p.symm)
    unfold gramEdges
    simp only [rotPoints, if_pos h1U, if_neg h2U]
    have hrot : rotAxis u θ (X e.val.1) = X e.val.1 := by rw [h1p, hpfix]
    rw [hrot]
  · by_cases h2U : e.val.2 ∈ U
    · have h2p : e.val.2 = p := hinter e.val.2 h2U h2
      have h1U' : e.val.1 ∉ U := h1U
      unfold gramEdges
      simp only [rotPoints, if_pos h2U, if_neg h1U']
      have hrot : rotAxis u θ (X e.val.2) = X e.val.2 := by rw [h2p, hpfix]
      rw [hrot]
    · unfold gramEdges
      simp only [rotPoints, if_neg h1U, if_neg h2U]

lemma gramEdges_mem_edgeClasses_of_eq_on_R {X Z : Points 7}
    (hEq : ∀ e ∈ repeatedEdges X, gramEdges Z e = gramEdges X e) :
    gramEdges Z ∈ edgeClasses X := by
  rw [mem_edgeClass_iff]
  intro e f hef
  by_cases h : e = f
  · subst h; rfl
  · have heR : e ∈ repeatedEdges X := ⟨f, h, hef⟩
    have hfR : f ∈ repeatedEdges X := ⟨e, Ne.symm h, hef.symm⟩
    rw [hEq e heR, hEq f hfR]
    exact hef

lemma edgeClasses_subset_of_eq_on_R {X Z : Points 7}
    (hEq : ∀ e ∈ repeatedEdges X, gramEdges Z e = gramEdges X e) :
    edgeClasses Z ≤ edgeClasses X := by
  intro s hs
  rw [mem_edgeClass_iff] at hs ⊢
  intro e f hef
  by_cases h : e = f
  · subst h; rfl
  · have heR : e ∈ repeatedEdges X := ⟨f, h, hef⟩
    have hfR : f ∈ repeatedEdges X := ⟨e, Ne.symm h, hef.symm⟩
    apply hs
    rw [hEq e heR, hEq f hfR]
    exact hef

lemma gramEdges_rotPoints_mem_edgeClasses_disjoint {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} (hu : ‖u‖ = 1) (θ : ℝ)
    (hdisj : ∀ i, i ∈ U → i ∈ V → False)
    (hsplit : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V) :
    gramEdges (rotPoints U u θ X) ∈ edgeClasses X := by
  apply gramEdges_mem_edgeClasses_of_eq_on_R
  intro e he
  rcases hsplit e he with hU | hV
  · exact gramEdges_rotPoints_eq_of_mem_U hu θ hU
  · exact gramEdges_rotPoints_eq_of_mem_V_disjoint θ hdisj hV

lemma gramEdges_rotPoints_mem_edgeClasses_shared {X : Points 7} {U V : Finset (Fin 7)}
    {p : Fin 7} {u : E} (hu : ‖u‖ = 1) (θ : ℝ)
    (hpfix : rotAxis u θ (X p) = X p)
    (hinter : ∀ i, i ∈ U → i ∈ V → i = p)
    (hsplit : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V) :
    gramEdges (rotPoints U u θ X) ∈ edgeClasses X := by
  apply gramEdges_mem_edgeClasses_of_eq_on_R
  intro e he
  rcases hsplit e he with hU | hV
  · exact gramEdges_rotPoints_eq_of_mem_U hu θ hU
  · exact gramEdges_rotPoints_eq_of_mem_V_shared θ hpfix hinter hV

lemma edgeClasses_rotPoints_subset_disjoint {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} (hu : ‖u‖ = 1) (θ : ℝ)
    (hdisj : ∀ i, i ∈ U → i ∈ V → False)
    (hsplit : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V) :
    edgeClasses (rotPoints U u θ X) ≤ edgeClasses X := by
  apply edgeClasses_subset_of_eq_on_R
  intro e he
  rcases hsplit e he with hU | hV
  · exact gramEdges_rotPoints_eq_of_mem_U hu θ hU
  · exact gramEdges_rotPoints_eq_of_mem_V_disjoint θ hdisj hV

lemma edgeClasses_rotPoints_subset_shared {X : Points 7} {U V : Finset (Fin 7)}
    {p : Fin 7} {u : E} (hu : ‖u‖ = 1) (θ : ℝ)
    (hpfix : rotAxis u θ (X p) = X p)
    (hinter : ∀ i, i ∈ U → i ∈ V → i = p)
    (hsplit : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V) :
    edgeClasses (rotPoints U u θ X) ≤ edgeClasses X := by
  apply edgeClasses_subset_of_eq_on_R
  intro e he
  rcases hsplit e he with hU | hV
  · exact gramEdges_rotPoints_eq_of_mem_U hu θ hU
  · exact gramEdges_rotPoints_eq_of_mem_V_shared θ hpfix hinter hV

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

lemma fullRank_rotPoints_of_V_agree {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} {θ : ℝ}
    (hVeq : ∀ i ∈ V, rotPoints U u θ X i = X i)
    (hspanV : Submodule.span ℝ (Set.range (fun i : V => X i.val)) = ⊤) :
    FullRank (rotPoints U u θ X) := by
  unfold FullRank
  rw [eq_top_iff, ← hspanV]
  apply Submodule.span_mono
  rintro x ⟨i, rfl⟩
  refine ⟨i.val, ?_⟩
  exact hVeq i.val i.property

lemma gramEdges_rotPoints_eq_of_mem_V_agree {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} (θ : ℝ) (hVeq : ∀ i ∈ V, rotPoints U u θ X i = X i)
    {e : ChordIndex 7} (he : e ∈ edgesIn V) :
    gramEdges (rotPoints U u θ X) e = gramEdges X e := by
  obtain ⟨h1, h2⟩ := he
  unfold gramEdges
  rw [hVeq e.val.1 h1, hVeq e.val.2 h2]

lemma gramEdges_rotPoints_mem_edgeClasses_blocks {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} (hu : ‖u‖ = 1) (θ : ℝ)
    (hVeq : ∀ i ∈ V, rotPoints U u θ X i = X i)
    (hsplit : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V) :
    gramEdges (rotPoints U u θ X) ∈ edgeClasses X := by
  apply gramEdges_mem_edgeClasses_of_eq_on_R
  intro e he
  rcases hsplit e he with hU | hV
  · exact gramEdges_rotPoints_eq_of_mem_U hu θ hU
  · exact gramEdges_rotPoints_eq_of_mem_V_agree θ hVeq hV

lemma edgeClasses_rotPoints_subset_blocks {X : Points 7} {U V : Finset (Fin 7)}
    {u : E} (hu : ‖u‖ = 1) (θ : ℝ)
    (hVeq : ∀ i ∈ V, rotPoints U u θ X i = X i)
    (hsplit : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V) :
    edgeClasses (rotPoints U u θ X) ≤ edgeClasses X := by
  apply edgeClasses_subset_of_eq_on_R
  intro e he
  rcases hsplit e he with hU | hV
  · exact gramEdges_rotPoints_eq_of_mem_U hu θ hU
  · exact gramEdges_rotPoints_eq_of_mem_V_agree θ hVeq hV

/-- Generic block decomposition of a normal stress supported on the repeated graph,
    for two blocks covering all vertices and intersecting in at most one vertex. -/
lemma normalStress_restrict_blocks {X : Points 7} (hconf : Configuration X)
    {U V : Finset (Fin 7)}
    (hsubsing : ∀ i j, i ∈ U → i ∈ V → j ∈ U → j ∈ V → i = j)
    (hsplit : ∀ e ∈ repeatedEdges X,
      (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V))
    {a : EdgeSpace 7} (ha : NormalStress X a) (hsuppR : SupportsOn (repeatedEdges X) a) :
    NormalStress X (restrictU U a) ∧ NormalStress X (restrictU V a) := by
  by_cases hdisj : ∀ i, i ∈ U → i ∈ V → False
  · exact normalStress_restrictU_disjoint hconf hdisj hsplit ha hsuppR
  · have hex : ∃ p, p ∈ U ∧ p ∈ V := by
      by_contra h
      push_neg at h
      exact hdisj (fun i hiU hiV => h i hiU hiV)
    obtain ⟨p, hpU, hpV⟩ := hex
    have hinter : ∀ i, i ∈ U → i ∈ V → i = p := by
      intro i hiU hiV
      exact hsubsing i p hiU hiV hpU hpV
    exact normalStress_restrictU_shared hconf hpU hpV hinter hsplit ha hsuppR

lemma edgeScalar_self_eq_zero {a : EdgeSpace 7} (h : edgeScalar a a = 0) : a = 0 := by
  funext e
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_self_nonneg (a x))).mp h e (Finset.mem_univ e)
  exact mul_self_eq_zero.mp hterm

end Sphere.Proofs.M858Work
