import SphereWork.M618.Implicit
import SphereWork.M618.Hessian
import SphereWork.M618.Reduction

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Set
open scoped Topology RealInnerProductSpace

def block : Submodule ℝ (Points 7) where
  carrier := {v | inStableBlock v}
  zero_mem' := by simp [inStableBlock,inPentSlice,Tangent]
  add_mem' := by
    intro x y hx hy
    change inStableBlock x at hx
    change inStableBlock y at hy
    exact ⟨⟨fun i => by simp [inner_add_right,hx.1.1 i,hy.1.1 i],
      fun v hv => by simp [inner_add_left,Finset.sum_add_distrib,hx.1.2 v hv,hy.1.2 v hv]⟩,
      fun z => by simp [inner_add_left,Finset.sum_add_distrib,hx.2 z,hy.2 z]⟩
  smul_mem' := by
    intro c x hx
    change inStableBlock x at hx
    exact ⟨⟨fun i => by simp [real_inner_smul_right,hx.1.1 i],
      fun v hv => by simp [real_inner_smul_left,← Finset.mul_sum,hx.1.2 v hv]⟩,
      fun z => by simp [real_inner_smul_left,← Finset.mul_sum,hx.2 z]⟩

abbrev Dom := Param × ↥block

def coord (x : Dom) := pentChart (0,x.1.2) x.2.val

def en (x : Dom) := Energy (dot (halfBranch x.1.1)) (coord x)

lemma coord_zero : coord 0 = bipyramid := chart_origin

lemma coord_an (i : Fin 7) : AnalyticAt ℝ (fun x : Dom => coord x i) 0 := by
  let u := fun x : Dom => criticalMode (0,x.1.2) i + x.2.val i
  have e : (fun x : Dom => criticalMode (0,x.1.2) i) =
      fun x => x.1.2 • criticalMode (0,1) i := by
    funext x; unfold criticalMode; split
    · simp
    · apply PiLp.ext; intro j; fin_cases j <;> simp [xyz]
  have m : AnalyticAt ℝ (fun x : Dom => criticalMode (0,x.1.2) i) 0 := by
    rw [e]; exact (analyticAt_snd.comp analyticAt_fst).smul analyticAt_const
  have au : AnalyticAt ℝ u 0 := m.add (((pointCLM i).analyticAt _).comp
    ((block.subtypeL.analyticAt _).comp analyticAt_snd))
  have d : AnalyticAt ℝ (fun x => ‖u x‖^2) 0 := by
    simpa only [real_inner_self_eq_norm_sq] using dot_analytic au au
  have p : AnalyticAt ℝ (fun x => 1+‖u x‖^2) 0 := analyticAt_const.add d
  have n : AnalyticAt ℝ (fun x => 1-‖u x‖^2) 0 := analyticAt_const.sub d
  exact (p.inv (by dsimp; positivity)).smul
    ((n.smul (analyticAt_const (v := bipyramid i))).add
      ((analyticAt_const (v := (2 : ℝ))).smul au))

lemma en_an (hc : Configuration bipyramid) : AnalyticAt ℝ en 0 := by
  unfold en Energy
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j hj
  have h := dot_analytic (coord_an i) (coord_an j)
  have n : AnalyticAt ℝ (fun x => 1 - ⟪coord x i,coord x j⟫) 0 := analyticAt_const.sub h
  have hn : 1 - ⟪coord 0 i,coord 0 j⟫ ≠ 0 := by
    rw [coord_zero]; exact sub_ne_zero.mpr (inner_lt hc (Finset.mem_filter.mp hj).2.ne).ne'
  unfold dot halfBranch invOne
  simp only [one_div]
  exact (n.inv hn).add ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_rexp.comp h))

lemma en_positive (hc : Configuration bipyramid) (h10 : M610) (v : block) (hne : v ≠ 0) :
    0 < deriv (deriv (fun t : ℝ => en (0,t • v))) 0 := by
  have e : (fun t : ℝ => en (0,t • v)) =
      (fun t : ℝ => Energy (dot invOne) (pentChart 0 (t • v.val))) := by
    funext t
    change Energy (dot (halfBranch 0)) _ = _
    rw [show halfBranch 0 = invOne by ext; simp [halfBranch]]
    rfl
  rw [e,chart_hessian hc]
  exact mul_pos (by norm_num) (h10.2.2.1 v.val v.property (fun h => hne (Subtype.ext h)))

lemma stable_projection : ∃ A : Points 7 →L[ℝ] block, ∀ v : block, A v.val = v := by
  obtain ⟨A,ha⟩ := block.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr block.subtype_injective)
  exact ⟨A.toContinuousLinearMap,fun v => DFunLike.congr_fun ha v⟩

def resp (W : Family) (p : Param) := W p.1 (0,p.2)

lemma resp_zero {W : Family} (hw : Reduced W) : resp W 0 = 0 := by
  obtain ⟨_,h⟩ := hw.2.self_of_nhds
  exact h.1

lemma resp_an {W : Family} (hw : Reduced W) : AnalyticAt ℝ (resp W) 0 :=
  hw.1.comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl

/-- Transfer the fibrewise minimizing property to joint stationary equations. -/
lemma resp_stationary {W : Family} (hw : Reduced W) (hc : Configuration bipyramid)
    (A : Points 7 →L[ℝ] block) (ha : ∀ v : block, A v.val = v) :
    ∀ᶠ p in 𝓝 (0:Param), (A (resp W p)).val = resp W p ∧ grad en (p,A (resp W p)) = 0 := by
  let u := fun p => A (resp W p)
  let H := fun p => ((u p).val - resp W p,grad en (p,u p))
  have au : AnalyticAt ℝ u 0 := (A.analyticAt _).comp (resp_an hw)
  have ah : AnalyticAt ℝ H 0 :=
    (((block.subtypeL.analyticAt _).comp au).sub (resp_an hw)).prod
      ((grad_analytic (en_an hc)).comp_of_eq (analyticAt_id.prod au)
        (by simp [u,resp_zero hw]))
  suffices hf : ∀ᶠ p in 𝓝 (0:Param), H p = 0 by
    filter_upwards [hf] with p hp
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hp),congrArg Prod.snd hp⟩
  apply uniform_germ ah
  filter_upwards [hw.2] with q hq
  obtain ⟨P,_,_,_,δ,hδ,hmin⟩ := hq
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with r hr
  have hn : ‖((0,r):Param)‖ < δ := by simpa [Metric.mem_ball,Prod.norm_def] using hr
  obtain ⟨hs,hb,he,hl⟩ := hmin (0,r) hn
  let v : block := ⟨W q (0,r),hs⟩
  have hv : u (q,r) = v := ha v
  have hm : IsLocalMin (fun w : block => en ((q,r),w)) v := by
    have hball : ∀ᶠ w : block in 𝓝 v, ‖w‖ < δ :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖v‖ < δ from hb))
    filter_upwards [hball] with w hw'
    by_cases eq : w = v
    · rw [eq]
    · exact le_of_lt (he.symm.trans_lt (hl w.val w.property hw'
        (fun e => eq (Subtype.ext e))))
  unfold H
  rw [hv]
  exact Prod.ext (sub_self _) hm.fderiv_eq_zero

end Sphere.Proofs.M618Work
