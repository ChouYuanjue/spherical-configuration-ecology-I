import SphereWork.M625.Vertical

/-! # Uniform strict minima in a family of finite dimensional fibres -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


variable {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {f : A × X → ℝ}

theorem positive_near (hf : AnalyticAt ℝ f 0) (hp : Positive f 0) :
    ∀ᶠ p in 𝓝 0, Positive f p := by
  have hu : ∀ᶠ p in 𝓝 0, ∀ v ∈ Metric.sphere (0:X) 1, 0 < hessian f p v v := by
    apply (isCompact_sphere (0:X) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hne : v ≠ 0 := fun he => by simp [he] at hv
    have ht : ContinuousAt (fun y : (A × X) × X => hessian f y.1 y.2 y.2) (0,v) := by
      let T := fderiv ℝ (grad f)
      have hd : ContinuousAt T 0 := (grad_analytic hf).fderiv.continuousAt
      have ht₁ : ContinuousAt (fun y : (A × X) × X => T y.1) (0,v) := by
        change Tendsto (T ∘ Prod.fst) (𝓝 (0,v)) (𝓝 (T 0))
        exact hd.tendsto.comp (continuous_fst.tendsto _)
      have ht₂ : ContinuousAt (fun y : (A × X) × X => ((0:A),y.2)) (0,v) :=
        continuousAt_const.prodMk continuous_snd.continuousAt
      exact (ht₁.clm_apply ht₂).clm_apply continuous_snd.continuousAt
    exact ht.eventually (lt_mem_nhds (hp v hne))
  filter_upwards [hu] with p h v hne
  have hv : ‖v‖⁻¹ • v ∈ Metric.sphere (0:X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have h' := h _ hv
  unfold hessian at h'
  rw [show ((0:A),‖v‖⁻¹ • v) = ‖v‖⁻¹ • ((0:A),v) by simp,map_smul,
    map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at h'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h' (by positivity)) (by positivity)

private theorem increasing {g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ g t)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (deriv g) t ∧ 0 < deriv (deriv g) t)
    (hz : deriv g 0 = 0) : g 0 < g 1 := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope g zero_lt_one
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (Ioo_subset_Icc_self h)).differentiableWithinAt)
  have hsub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2.le
  obtain ⟨u,hu,he'⟩ := exists_deriv_eq_slope (deriv g) ht.1
    (fun u h => (hh u (hsub h)).1.continuousAt.continuousWithinAt)
    (fun u h => (hh u (hsub (Ioo_subset_Icc_self h))).1.differentiableWithinAt)
  have hp := (hh u (hsub (Ioo_subset_Icc_self hu))).2
  rw [he',hz,sub_zero,sub_zero,he,sub_zero,div_one] at hp
  exact sub_pos.mp (by simpa using (lt_div_iff₀ ht.1).mp hp)

def StrictNeighborhood (f : A × X → ℝ) (δ : ℝ) : Prop :=
  ∀ (a : A) (x : X), ‖a‖ < δ → ‖x‖ < δ →
    AnalyticAt ℝ f (a,x) ∧ Positive f (a,x) ∧
    (grad f (a,x) = 0 → ∀ y : X, ‖y‖ < δ → y ≠ x → f (a,x) < f (a,y))

theorem strict_near (hf : AnalyticAt ℝ f 0) (hp : Positive f 0) :
    ∃ δ > 0, StrictNeighborhood f δ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (positive_near hf hp))
  refine ⟨δ,hδ,fun a x ha hx => ?_⟩
  have hb (z : X) (hz : ‖z‖ < δ) := hball (y := (a,z))
    (by rw [dist_zero_right,Prod.norm_def]; exact max_lt ha hz)
  refine ⟨(hb x hx).1,(hb x hx).2,fun hg y hy hne => ?_⟩
  let u := fun t : ℝ => x+t • (y-x)
  let g := fun t : ℝ => f (a,u t)
  have hu (t : ℝ) : AnalyticAt ℝ u t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖u t‖ < δ := by
    rw [← dist_zero_right,← Metric.mem_ball]
    apply (convex_ball (0:X) δ).add_smul_sub_mem _ _ ht <;> simpa [Metric.mem_ball]
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    grad_path (u := u) (hb _ (hr t ht)).1 (hu t)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ (deriv g) t ∧ 0 < deriv (deriv g) t := by
    have hs := hb _ (hr t ht)
    have hd : HasDerivAt (deriv g) (hessian f (a,u t) (y-x) (y-x)) t :=
      hessian_line (v := y-x) (x := x) (t := t) hs.1
    rw [hd.deriv]
    exact ⟨hd.differentiableAt,hs.2 _ (sub_ne_zero.mpr hne)⟩
  have hz : deriv g 0 = 0 := by
    have hd := (h₁ 0 (left_mem_Icc.mpr zero_le_one)).deriv
    rw [show u 0 = x by simp [u],hg] at hd
    exact hd
  have h := increasing (fun t ht => (h₁ t ht).differentiableAt) h₂ hz
  simpa [g,u] using h

end
end Sphere.Proofs.M625
