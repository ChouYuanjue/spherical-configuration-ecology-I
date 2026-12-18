import SphereWork.M549.Optimal

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

private lemma strict_slope {f : Coord → ℝ} {r : ℝ} {p x y : Coord}
    (hx : x ∈ Metric.ball p r) (hy : y ∈ Metric.ball p r)
    (c : ∀ z ∈ Metric.ball p r, ContDiffAt ℝ 2 f z)
    (h : ∀ z ∈ Metric.ball p r, 0 < hessAt f z (y-x)) :
    fderiv ℝ f x (y-x) < fderiv ℝ f y (y-x) := by
  have b : ContDiffOn ℝ 2 f (Metric.ball p r) := fun z hz => (c z hz).contDiffWithinAt
  have s (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (convex_ball p r).add_smul_sub_mem hx hy ht
  have t : StrictMonoOn (fun t : ℝ => fderiv ℝ f (x+t•(y-x)) (y-x)) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · intro v hv
      exact (line_hasDerivAt2 b Metric.isOpen_ball (s v hv)).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have he := s v (Ioo_subset_Icc_self hv)
      rw [(line_hasDerivAt2 b Metric.isOpen_ball he).deriv]
      exact h _ he
  simpa using t (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

namespace Family
variable {ℓ : ℝ} {P : Family ℓ}

namespace Chart
variable (C : P.Chart)

lemma unique_rect (h : P.strict) :
    ∃ r > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x y,
      dist x P.center < r → dist y P.center < r →
      C.minAt δ x → C.minAt δ y → x = y := by
  let ok := fun δ y => ContDiffAt ℝ 2 (C.cost δ) y ∧
    (∀ w, w ≠ 0 → P.free w → 0 < hessAt (C.cost δ) y w) ∧
    (0 < δ → C.minAt δ y → C.Critical δ y)
  have e : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), ok p.1 p.2 := by
    filter_upwards [C.cost_C2.eventually (by norm_num),C.near_positive h,C.critical_near h]
      with p hp u v
    exact ⟨fixed_smooth hp,u,v⟩
  obtain ⟨r,hr,b⟩ := uniform_at (P := ok) e
  refine ⟨r,hr,?_⟩
  filter_upwards [self_mem_nhdsWithin,b.filter_mono nhdsWithin_le_nhds]
    with δ hd t x y hx hy mx my
  have a := (t _ hx).2.2 hd mx
  have b := (t _ hy).2.2 hd my
  have w : P.free (y-x) :=
    ⟨fun i => by simp [a.tight.1 i,b.tight.1 i],fun j => by simp [a.tight.2 j,b.tight.2 j]⟩
  by_contra n
  have s := strict_slope (f := C.cost δ) (Metric.mem_ball.mpr hx) (Metric.mem_ball.mpr hy)
    (fun z hz => (t _ hz).1) (fun z hz => (t _ hz).2.1 _ (sub_ne_zero.mpr (Ne.symm n)) w)
  exact (a.flat _ w).not_lt (s.trans_eq (b.flat _ w))

include C in
lemma unique_raw (h : P.strict) :
    ∃ r > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x y,
      dist x P.center < r → dist y P.center < r →
      P.wins δ x → P.wins δ y → x = y := by
  obtain ⟨r,hr,e⟩ := C.unique_rect h
  have b : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), C.inv p.1 (P.rect p.1 p.2) = p.2 ∧
      dist (P.rect p.1 p.2) P.center < r := by
    have t := (continuous_snd.tendsto ((0:ℝ),P.center)).comp P.rect_tendsto
    exact C.left.and (t.eventually (Metric.ball_mem_nhds P.center hr))
  obtain ⟨u,hu,a⟩ := uniform_at (P := fun δ x => C.inv δ (P.rect δ x) = x ∧
    dist (P.rect δ x) P.center < r) b
  refine ⟨u,hu,?_⟩
  filter_upwards [e,a.filter_mono nhdsWithin_le_nhds] with δ d j x y hx hy mx my
  obtain ⟨fx,ax⟩ := j x hx
  obtain ⟨fy,ay⟩ := j y hy
  have eq := d _ _ ax ay (by rwa [minAt,fx]) (by rwa [minAt,fy])
  exact fx.symm.trans ((congrArg (C.inv δ) eq).trans fy)

end Chart
end Family

end Sphere.Proofs.M549Work
