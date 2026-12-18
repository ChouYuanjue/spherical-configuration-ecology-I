import SphereWork.M549.Curvature

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-- A homogeneous test persists in all directions if it persists locally
at each nonzero vector. -/
lemma persist_directions {V T : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace T] {t : T} {F : T → V → Prop}
    (h : ∀ v, v ≠ 0 → ∀ᶠ p in 𝓝 (t,v), F p.1 p.2)
    (s : ∀ t v (r : ℝ), 0 < r → F t (r • v) → F t v) :
    ∀ᶠ x in 𝓝 t, ∀ v, v ≠ 0 → F x v := by
  have e : ∀ᶠ x in 𝓝 t, ∀ v ∈ Metric.sphere (0:V) 1, F x v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    apply h
    intro vv
    simp [vv] at hv
  filter_upwards [e] with x hx v hv
  refine s x v ‖v‖⁻¹ (by positivity) (hx _ ?_)
  simp [norm_smul,hv]

lemma open_test {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {x : U} {y : V}
    {f : U → V → Prop} (h : ∀ᶠ p in 𝓝 (x,y), f p.1 p.2) :
    ∀ᶠ v in 𝓝 y, f x v :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

namespace Family
variable {ℓ : ℝ} {P : Family ℓ}

lemma free_closed (P : Family ℓ) : IsClosed {w | P.free w} := by
  simp only [free,ofPred_and,ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_eq continuous_fst continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq continuous_snd.fst continuous_const)

namespace Chart
variable (C : P.Chart)

lemma cost_C2 : ContDiffAt ℝ 2 (Function.uncurry C.cost) (0,P.center) :=
  C.cost_smooth.of_le (by norm_num)

lemma first_cont (w : Coord) :
    ContinuousAt (fun p : ℝ × Coord => fderiv ℝ (C.cost p.1) p.2 w) (0,P.center) :=
  (joint_fderiv C.cost_C2 (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const

lemma near_descent (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center),
      (P.p = 1 → fderiv ℝ (C.cost p.1) p.2 eX < 0) ∧
      (P.q = 1 → fderiv ℝ (C.cost p.1) p.2 eY < 0) := by
  obtain ⟨x,y⟩ := P.descent h
  rw [← C.cost_zero.fderiv_eq] at x y
  refine Eventually.and ?_ ?_
  · by_cases a : P.p = 1
    · exact ((C.first_cont eX).eventually_lt continuousAt_const (x a)).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ u => (a u).elim
  · by_cases a : P.q = 1
    · exact ((C.first_cont eY).eventually_lt continuousAt_const (y a)).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ u => (a u).elim

private lemma moving_hessian {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V → ℝ} {x : V}
    (c : ContDiffAt ℝ 2 (Function.uncurry f) (0,x)) (w : V) :
    ContinuousAt (fun z : (ℝ × V) × V => hessAt (f z.1.1) z.1.2 z.2) ((0,x),w) := by
  have h : ContinuousAt (fun z : (ℝ × V) × V => fderiv ℝ (fderiv ℝ (f z.1.1)) z.1.2)
      ((0,x),w) := (joint_hess c).comp (f := Prod.fst) (x := ((0,x),w)) continuousAt_fst
  exact (h.clm_apply continuousAt_snd).clm_apply continuousAt_snd

lemma near_positive (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), ∀ w, w ≠ 0 → P.free w → 0 < hessAt (C.cost p.1) p.2 w := by
  apply persist_directions
  · intro w hw
    by_cases f : P.free w
    · have d := P.curvature h w f hw
      unfold hessAt at d
      rw [← C.cost_zero.fderiv.fderiv_eq] at d
      have c := moving_hessian C.cost_C2 w
      exact (continuousAt_const.eventually_lt c d).mono fun _ e _ => e
    · have a : {w | P.free w}ᶜ ∈ 𝓝 w := P.free_closed.isOpen_compl.mem_nhds f
      filter_upwards [(continuous_snd.tendsto (((0:ℝ),P.center),w)) a] with z hz u
      exact (hz u).elim
  · intro p v r hr t hv
    have e := t ⟨fun u => by simp [hv.1 u],fun u => by simp [hv.2 u]⟩
    simp only [hessAt,map_smul,smul_apply,smul_eq_mul] at e
    exact pos_of_mul_pos_right (pos_of_mul_pos_right e hr.le) hr.le

end Chart
end Family

end Sphere.Proofs.M549Work
