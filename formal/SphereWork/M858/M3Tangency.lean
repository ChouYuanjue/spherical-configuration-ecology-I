import Mathlib.Analysis.Normed.Module.Connected
import SphereWork.M858.M3SmallRot

/-! Local stable neighborhood and analytic continuation of tangency under block rotation. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-- Around a stable parameter of an analytic family, there is a ball on which the
family remains an analytic family and every grouping equality is the same as at
the stable parameter. -/
lemma exists_local_stable_family {m : ℕ} {U : Set (Vec m)} {Y : Vec m → Points 7}
    {f : Vec m → ℝ → ℝ} {a0 : Vec m}
    (hfam : edgeAnalyticFamily U Y f) (hstab : stableGrouping U Y a0) :
    ∃ ε > 0, Metric.ball a0 ε ⊆ U ∧ edgeAnalyticFamily (Metric.ball a0 ε) Y f ∧
      ∀ b ∈ Metric.ball a0 ε, stableGrouping U Y b := by
  have ha0U : a0 ∈ U := hstab.1
  have hcont_coord (i : Fin 7) : ContinuousAt (fun b : Vec m => Y b i) a0 := by
    have hY := (hfam.2.2.2 a0 ha0U).1
    exact (continuous_apply i).continuousAt.comp hY.continuousAt
  -- continuity of gramEdges along Y
  have hcont_inner (i j : Fin 7) :
      ContinuousAt (fun b : Vec m => ⟪Y b i, Y b j⟫) a0 :=
    (hcont_coord i).inner (hcont_coord j)
  have hev_pair : ∀ p : ChordIndex 7 × ChordIndex 7,
      ∀ᶠ b in 𝓝 a0,
        gramEdges (Y a0) p.1 ≠ gramEdges (Y a0) p.2 →
          gramEdges (Y b) p.1 ≠ gramEdges (Y b) p.2 := by
    intro p
    by_cases h0 : gramEdges (Y a0) p.1 = gramEdges (Y a0) p.2
    · exact Eventually.of_forall (fun b h => absurd h0 h)
    · have hg : ContinuousAt
          (fun b : Vec m => gramEdges (Y b) p.1 - gramEdges (Y b) p.2) a0 :=
        (hcont_inner p.1.val.1 p.1.val.2).sub (hcont_inner p.2.val.1 p.2.val.2)
      have hg0 : gramEdges (Y a0) p.1 - gramEdges (Y a0) p.2 ≠ 0 :=
        sub_ne_zero.mpr h0
      have hev := (hg.tendsto).eventually_ne (b₂ := (0 : ℝ)) (by simpa using hg0)
      filter_upwards [hev] with b hb _
      intro hbeq
      apply hb
      simpa [gramEdges] using sub_eq_zero.mpr hbeq
  have hall : ∀ᶠ b in 𝓝 a0, ∀ p : ChordIndex 7 × ChordIndex 7,
      gramEdges (Y a0) p.1 ≠ gramEdges (Y a0) p.2 →
        gramEdges (Y b) p.1 ≠ gramEdges (Y b) p.2 := by
    rw [eventually_all]
    exact hev_pair
  have hU : U ∈ 𝓝 a0 := hfam.1.mem_nhds ha0U
  obtain ⟨ε₁, hε₁pos, hε₁sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε₂, hε₂pos, hε₂sub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min ε₁ ε₂, lt_min hε₁pos hε₂pos, ?_, ?_, ?_⟩
  · intro b hb
    exact hε₁sub (Metric.ball_subset_ball (min_le_left _ _) hb)
  · refine ⟨Metric.isOpen_ball, Metric.isPreconnected_ball,
      ⟨a0, Metric.mem_ball_self (lt_min hε₁pos hε₂pos)⟩, ?_⟩
    intro a ha
    exact hfam.2.2.2 a (hε₁sub (Metric.ball_subset_ball (min_le_left _ _) ha))
  · intro b hb
    refine ⟨hε₁sub (Metric.ball_subset_ball (min_le_left _ _) hb), ?_⟩
    intro e h heq c hc
    have hcomp := hε₂sub (Metric.ball_subset_ball (min_le_right _ _) hb) (e, h)
    have h0eq : gramEdges (Y a0) e = gramEdges (Y a0) h := by
      by_contra hne
      exact (hcomp hne) heq
    exact hstab.2 e h h0eq c hc

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

lemma continuous_gramEdges_rotPoints (U : Finset (Fin 7)) (u : E) (X : Points 7)
    (e : ChordIndex 7) :
    Continuous (fun θ : ℝ => gramEdges (rotPoints U u θ X) e) := by
  unfold gramEdges
  exact (continuous_rotPoints_point U u X e.val.1).inner
    (continuous_rotPoints_point U u X e.val.2)

lemma eventually_rotPoints_eq_imp_X_eq (U : Finset (Fin 7)) (u : E) (X : Points 7) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ e f : ChordIndex 7,
      gramEdges (rotPoints U u θ X) e = gramEdges (rotPoints U u θ X) f →
        gramEdges X e = gramEdges X f := by
  have hpair : ∀ p : ChordIndex 7 × ChordIndex 7,
      ∀ᶠ θ in 𝓝 (0 : ℝ),
        gramEdges (rotPoints U u θ X) p.1 = gramEdges (rotPoints U u θ X) p.2 →
          gramEdges X p.1 = gramEdges X p.2 := by
    intro p
    by_cases hp : gramEdges X p.1 = gramEdges X p.2
    · exact Eventually.of_forall (fun θ _ => hp)
    · let g : ℝ → ℝ := fun θ =>
        gramEdges (rotPoints U u θ X) p.1 - gramEdges (rotPoints U u θ X) p.2
      have hcont : Continuous g :=
        (continuous_gramEdges_rotPoints U u X p.1).sub
          (continuous_gramEdges_rotPoints U u X p.2)
      have hg0 : g 0 ≠ 0 := by
        have h0 : rotPoints U u 0 X = X := by
          funext i; by_cases hi : i ∈ U <;> simp [hi]
        simp only [g, h0]
        exact sub_ne_zero.mpr hp
      have hev := (hcont.tendsto 0).eventually_ne (b₂ := (0 : ℝ)) hg0
      filter_upwards [hev] with θ hθ hθeq
      exfalso
      exact hθ (sub_eq_zero.mpr hθeq)
  have hall : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ p : ChordIndex 7 × ChordIndex 7,
      gramEdges (rotPoints U u θ X) p.1 = gramEdges (rotPoints U u θ X) p.2 →
        gramEdges X p.1 = gramEdges X p.2 := by
    rw [eventually_all]
    exact hpair
  filter_upwards [hall] with θ hθ e f hef
  exact hθ (e, f) hef

lemma repeatedEdges_eq_of_gramEdges_iff {X Z : Points 7}
    (hiff : ∀ e f : ChordIndex 7, gramEdges Z e = gramEdges Z f ↔
      gramEdges X e = gramEdges X f) :
    repeatedEdges Z = repeatedEdges X := by
  ext e
  constructor
  · rintro ⟨f, hef, hgram⟩
    exact ⟨f, hef, (hiff e f).mp hgram⟩
  · rintro ⟨f, hef, hgram⟩
    exact ⟨f, hef, (hiff e f).mpr hgram⟩

/-- Small relative block rotations preserve tangency of `b` (analytic version). -/
lemma small_rotation_tangent {X : Points 7} (hM852 : M852) (hM854 : M854) (hM855 : M855)
    (hsmall : smallSeven X) (hp : persistentAt X)
    {U V : Finset (Fin 7)} {u : E} (hu : ‖u‖ = 1)
    (hsubsing : ∀ i j, i ∈ U → i ∈ V → j ∈ U → j ∈ V → i = j)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hVeq : ∀ θ, ∀ i ∈ V, rotPoints U u θ X i = X i)
    (hspanV : Submodule.span ℝ (Set.range (fun i : V => X i.val)) = ⊤)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (hbS : IsSperp X b)
    (hbR : SupportsOn (repeatedEdges X) b) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), b ∈ gramTangent (rotPoints U u θ X) := by
  classical
  have hconf : Configuration X := hsmall.1
  have hfullX : FullRank X := by
    have h := fullRank_four_subset hM855 hsmall Finset.univ (by simp)
    have hrange : Set.range (fun i : (Finset.univ : Finset (Fin 7)) => X i.val) = Set.range X := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, Finset.mem_univ i⟩, rfl⟩
    unfold FullRank
    rw [← hrange]
    exact h
  have hunitX : ∀ i, ‖X i‖ = 1 := hconf.2
  obtain ⟨m, Uf, Y, ffun, a0, hfam, hstab, hXeq⟩ := hp
  have hXeq' : Y a0 = X := hXeq.symm
  obtain ⟨ε, hεpos, hballU, hfamLoc, hstabLoc⟩ := exists_local_stable_family hfam hstab
  have hmemBall : a0 ∈ Metric.ball a0 ε := Metric.mem_ball_self hεpos
  have hstabLoc0 : stableGrouping (Metric.ball a0 ε) Y a0 :=
    ⟨hmemBall, fun e h heq b hb => hstab.2 e h heq b (hballU hb)⟩
  have hloc := (hM854 7 m (Metric.ball a0 ε) Y ffun hfamLoc a0 hstabLoc0).1
  have hlocX : ∀ᶠ Z in 𝓝 X, Configuration Z →
      gramEdges Z ∈ edgeClasses X → ∃ b0 ∈ Metric.ball a0 ε, gramEdges (Y b0) = gramEdges Z := by
    simpa [hXeq'] using hloc
  have hconfθ := eventually_configuration_rotPoints hconf hu U
  have hlocθ : ∀ᶠ θ in 𝓝 (0 : ℝ), Configuration (rotPoints U u θ X) →
      gramEdges (rotPoints U u θ X) ∈ edgeClasses X →
        ∃ b0 ∈ Metric.ball a0 ε,
          gramEdges (Y b0) = gramEdges (rotPoints U u θ X) :=
    (tendsto_rotPoints_zero U u X).eventually hlocX
  have heqXθ := eventually_rotPoints_eq_imp_X_eq U u X
  filter_upwards [hconfθ, hlocθ, heqXθ] with θ hconfθ hlocθ heqXθ
  let Z : Points 7 := rotPoints U u θ X
  have hclassZ : gramEdges Z ∈ edgeClasses X :=
    gramEdges_rotPoints_mem_edgeClasses_blocks hu θ (hVeq θ) hsplitR
  obtain ⟨b0, hb0ball, hgram0⟩ := hlocθ hconfθ hclassZ
  have hb0U : b0 ∈ Uf := hballU hb0ball
  have hY0 := hfam.2.2.2 b0 hb0U
  have hconfY : Configuration (Y b0) := hY0.2.1
  have hfullY : FullRank (Y b0) := hY0.2.2.1
  have hpresY : preservesClasses (Y b0) (edgeClasses (Y b0)) :=
    (hM852 7 m Uf Y ffun hfam b0 (hstabLoc b0 hb0ball)).1
  have hfullZ : FullRank Z := fullRank_rotPoints_of_V_agree (hVeq θ) hspanV
  have hpresZ : preservesClasses Z (edgeClasses Z) :=
    preservesClasses_of_gramEdges_eq hfullY hfullZ hconfY hconfθ
      (fun e => congrFun hgram0 e) hpresY
  have hbSperpZ : IsSperp Z b := by
    intro s hs
    exact hbS s (edgeClasses_rotPoints_subset_blocks hu θ (hVeq θ) hsplitR hs)
  obtain ⟨w, n, hwW, hwS, hnStress, hbn⟩ := sperp_decomp hpresZ hbSperpZ
  -- n is supported on the same repeated-edge graph as X
  have hsuppRZ : SupportsOn (repeatedEdges Z) n := supportsOn_repeated hnStress
  have hiff : ∀ e f : ChordIndex 7,
      gramEdges Z e = gramEdges Z f ↔ gramEdges X e = gramEdges X f := by
    intro e f
    constructor
    · exact heqXθ e f
    · intro h
      rw [mem_edgeClass_iff X] at hclassZ
      exact hclassZ e f h
  have hR_eq : repeatedEdges Z = repeatedEdges X := repeatedEdges_eq_of_gramEdges_iff hiff
  have hsuppR : SupportsOn (repeatedEdges X) n := by
    intro e he
    exact hsuppRZ e (by rw [hR_eq]; exact he)
  -- block decomposition of n at Z
  have hsplitZ : ∀ e ∈ repeatedEdges Z,
      (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V) := by
    intro e he
    rw [hR_eq] at he
    exact hsplitR e he
  have hdecomp : restrictU U n + restrictU V n = n :=
    restrictU_add_of_support (X := X) (U := U) (V := V)
      (fun e h1 h2 h3 h4 => by
        have h1eq : e.val.1 = e.val.2 := hsubsing e.val.1 e.val.2 h1 h3 h2 h4
        exact e.property.ne h1eq) hsuppR hsplitR
  have hblocks := normalStress_restrict_blocks (X := Z) hconfθ
    (U := U) (V := V) hsubsing hsplitZ hnStress.1 hsuppRZ
  set nU := restrictU U n
  set nV := restrictU V n
  have hsuppU : SupportsOn (edgesIn U) nU := supportsOn_restrictU U n
  have hsuppV : SupportsOn (edgesIn V) nV := supportsOn_restrictU V n
  have hnU_X : NormalStress X nU :=
    (normalStress_rotPoints_iff (X := X) (A := U) hu hsuppU
      (fun i _ => hunitX i)).mp hblocks.1
  have hnV_X : NormalStress X nV :=
    (normalStress_agree_on_vertices (X := X) (X' := Z) (A := V) hsuppV
      (fun i hi => hVeq θ i hi) (fun i _ => hunitX i)).mp hblocks.2
  have hb_nU : edgeScalar b nU = 0 := by
    rw [edgeScalar_symm]
    exact hnU_X b hbW
  have hb_nV : edgeScalar b nV = 0 := by
    rw [edgeScalar_symm]
    exact hnV_X b hbW
  have hb_n : edgeScalar b n = 0 := by
    rw [show n = nU + nV from hdecomp.symm, edgeScalar_add_right, hb_nU, hb_nV, add_zero]
  have hn0 : n = 0 := by
    have h1 : edgeScalar b n = edgeScalar n n := by
      rw [hbn, edgeScalar_add_left]
      have hw_n : edgeScalar w n = 0 := by
        rw [edgeScalar_symm]
        exact hnStress.1 w hwW
      rw [hw_n, zero_add]
    rw [hb_n] at h1
    exact edgeScalar_self_eq_zero h1.symm
  have hbw : b = w := by
    rw [hbn, hn0, add_zero]
  rw [hbw]
  exact hwW

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

/-- Analytic continuation: if `b` is tangent for all small relative block rotations,
then it is tangent for all rotations. -/
lemma block_rotation_tangent_all {X : Points 7}
    (hM852 : M852) (hM854 : M854) (hM855 : M855)
    (hsmall : smallSeven X) (hp : persistentAt X)
    {U V : Finset (Fin 7)} {u : E} (hu : ‖u‖ = 1)
    (hsubsing : ∀ i j, i ∈ U → i ∈ V → j ∈ U → j ∈ V → i = j)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hVeq : ∀ θ, ∀ i ∈ V, rotPoints U u θ X i = X i)
    (hspanV : Submodule.span ℝ (Set.range (fun i : V => X i.val)) = ⊤)
    {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (hbS : IsSperp X b)
    (hbR : SupportsOn (repeatedEdges X) b) :
    ∀ θ : ℝ, b ∈ gramTangent (rotPoints U u θ X) := by
  have hfull (θ : ℝ) : FullRank (rotPoints U u θ X) :=
    fullRank_rotPoints_of_V_agree (hVeq θ) hspanV
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), projMat b (rotPoints U u θ X) = 0 := by
    filter_upwards [small_rotation_tangent hM852 hM854 hM855 hsmall hp hu hsubsing
      hsplitR hVeq hspanV hbW hbS hbR] with θ hθ
    have hmem : b ∈ (compress (rotPoints U u θ X)).ker := by
      rw [compress_ker_eq_gramTangent _ (hfull θ)]
      exact hθ
    exact (compress_eq_zero_iff_projMat_eq_zero (hfull θ) b).mp (LinearMap.mem_ker.mp hmem)
  have hall : ∀ θ : ℝ, projMat b (rotPoints U u θ X) = 0 :=
    projMat_eq_zero_of_eventually_zero hev
  intro θ
  have hc := (compress_eq_zero_iff_projMat_eq_zero (hfull θ) b).mpr (hall θ)
  have hmem : b ∈ (compress (rotPoints U u θ X)).ker := LinearMap.mem_ker.mpr hc
  rw [compress_ker_eq_gramTangent _ (hfull θ)] at hmem
  exact hmem

end Sphere.Proofs.M858Work
