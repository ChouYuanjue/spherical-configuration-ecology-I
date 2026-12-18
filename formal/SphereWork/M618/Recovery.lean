import SphereWork.M618.StableEnergy

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Set
open scoped Topology RealInnerProductSpace

lemma mode_tangent (z : Param) : Tangent bipyramid (criticalMode z) := by
  intro i
  by_cases h : i.val < 2
  · simp [criticalMode,h]
  · have e : i = pentRingIndex (i.val-2) := by
      apply Fin.ext; change i.val = 2 + (i.val-2)%5; omega
    rw [e,ringPoint,modePoint]
    simp [dotCoordinates,xyz]

lemma chart_unit (hc : Configuration bipyramid) (z : Param) {w : Points 7}
    (hw : Tangent bipyramid w) (i : Fin 7) : ‖pentChart z w i‖ = 1 := by
  let u := criticalMode z i + w i
  have he : ⟪bipyramid i,u⟫ = 0 := by simp [u,inner_add_right,mode_tangent z i,hw i]
  have hn : ‖(1-‖u‖^2) • bipyramid i + (2:ℝ) • u‖ = 1+‖u‖^2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,he,
      norm_smul,norm_smul,hc.2,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [mul_one,sq_abs,mul_pow,sq_abs]
    ring
  change ‖(1+‖u‖^2)⁻¹ • ((1-‖u‖^2) • bipyramid i + (2:ℝ) • u)‖ = 1
  rw [norm_smul,hn,norm_inv,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

lemma coord_config (hc : Configuration bipyramid) :
    ∀ᶠ x in 𝓝 (0:Dom), Configuration (coord x) := by
  have h (i j : Fin 7) : ∀ᶠ x in 𝓝 (0:Dom), i ≠ j → coord x i ≠ coord x j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    · have ne : coord 0 i ≠ coord 0 j := by rw [coord_zero]; exact hc.1.ne he
      exact (((coord_an i).continuousAt.ne_iff_eventually_ne
        (coord_an j).continuousAt).mp ne).mono fun _ hn _ => hn
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with x hx
  exact ⟨fun i j e => Classical.byContradiction fun hi => hx i j hi e,
    chart_unit hc _ (show inStableBlock x.2.val from x.2.property).1.1⟩

lemma origin_excluded {X : Points 7} (hx : Configuration X) (ht : HasType X C2 [1,2,2,2])
    (hs : SlicePoint X 0 0) : False := by
  obtain ⟨_,F,Q,e⟩ := hs
  obtain ⟨a⟩ := F.axis hx ht
  have h (i) : X (F.σ i) = Q (bipyramid i) := by
    rw [e,show ((0,0):Param) = 0 from rfl,chart_origin]
  let U := Q.symm.trans (spinIso.trans Q)
  have hu (i : Fin 7) : U (X (F.σ (spinIndex i))) = X (F.σ i) := by
    rw [h,h]
    have eq : spinIso (bipyramid (spinIndex i)) = bipyramid i := congrFun spinFix i
    simp [U,eq]
  have hp : Preserves X U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      obtain ⟨k,rfl⟩ := F.σ.surjective j
      obtain ⟨i,rfl⟩ := spinIndex.surjective k
      exact ⟨_,(hu i).symm⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := F.σ.surjective j
      exact ⟨_,Set.mem_range_self _,hu i⟩
  rcases a.cases U hp with e0|e1
  · have bad := F.σ.injective (hx.1 ((e0 _).symm.trans (hu 2)))
    exact (by decide : spinIndex 2 ≠ 2) bad
  · have bad := F.σ.injective (hx.1 ((F.acts (spinIndex 0)).symm.trans
      ((e1 _).symm.trans (hu 0))))
    exact (by decide : flip7 (spinIndex 0) ≠ 0) bad

theorem recover {W : Family} (hw : Reduced W) (h6 : M606) (h10 : M610) :
    StableRecovery W := by
  have hc := h6.2.1.1
  obtain ⟨A,ha⟩ := stable_projection
  obtain ⟨s,hs,hi⟩ := grad_unique (en_an hc) (en_positive hc h10)
  let u : Param → block := fun p => A (resp W p)
  have ht : Tendsto (fun p : Param => (p,u p)) (𝓝 0) (𝓝 (0:Dom)) := by
    have h := (analyticAt_id.prod ((A.analyticAt _).comp (resp_an hw))).continuousAt.tendsto
    simpa [u,Function.comp_def,resp_zero hw] using! h
  have zeroes : ∀ᶠ p in 𝓝 (0:Param), W p.1 0 = 0 := by
    filter_upwards [(continuous_fst.tendsto (0:Param)).eventually hw.2] with p hp
    obtain ⟨_,h⟩ := hp
    exact h.1
  have ev : ∀ᶠ x in 𝓝 (0:Dom), W x.1.1 0 = 0 ∧ x ∈ s ∧ (x.1,u x.1) ∈ s ∧
      (u x.1).val = resp W x.1 ∧ grad en (x.1,u x.1) = 0 ∧
      ∀ᶠ w in 𝓝 x.2, Configuration (coord (x.1,w)) := by
    have hf := continuous_fst.tendsto (0:Dom)
    filter_upwards [hf.eventually zeroes,hs,hf.eventually (ht.eventually (show ∀ᶠ y in 𝓝 (0:Dom), y ∈ s from hs)),
      hf.eventually (resp_stationary hw hc A ha), (coord_config hc).eventually_nhds] with x hz h1 h2 h3 h4
    have hh : Tendsto (fun w : block => (x.1,w)) (𝓝 x.2) (𝓝 x) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ⟨hz,h1,h2,h3.1,h3.2,hh.eventually h4⟩
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hd,?_⟩
  intro q hq hq' X hx htX r w hr hr' hb hsl hm
  let v : block := ⟨w,hsl.1⟩
  let p := (q,r)
  have hn : dist (p,v) (0:Dom) < δ := by
    rw [dist_zero_right,Prod.norm_def,max_lt_iff,Prod.norm_def,max_lt_iff]
    exact ⟨⟨by simpa [p,Real.norm_eq_abs,abs_of_pos hq] using hq',
      by simpa [p,Real.norm_eq_abs,abs_of_nonneg hr] using hr'⟩,hb⟩
  obtain ⟨hz,h1,h2,h3,h4,h5⟩ := h hn
  have hmin : IsLocalMin (fun y => en (p,y)) v := by
    filter_upwards [h5] with y hy
    exact hm.2 _ hy
  have eq : (p,v) = (p,u p) := hi h1 h2 (Prod.ext rfl (hmin.fderiv_eq_zero.trans h4.symm))
  have he : w = W q (0,r) := (congrArg (fun x : Dom => x.2.val) eq).trans h3
  refine ⟨hr.lt_of_ne ?_,he⟩
  intro e
  subst r
  have hw0 : w = 0 := he.trans hz
  rw [hw0] at hsl
  exact origin_excluded hx htX hsl

end Sphere.Proofs.M618Work
