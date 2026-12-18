import SphereWork.M545.InHalf

/-!
# M545：`inHalf` 参数映射在编码处的 Lipschitz 界

参数映射 `(M, u, v, ψ) ↦ inHalf M u v ψ` 在 `(q, 0, 0, 0)` 处连续可微（高度平方小于一），
故在一个邻域内 `dist (inHalf M u v ψ) optEight ≤ C · dist ((M, u, v, ψ), (q, 0, 0, 0))`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section cdat
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p0 : F}

theorem cdAt_xyz {a b c : F → ℝ} (ha : ContDiffAt ℝ 1 a p0) (hb : ContDiffAt ℝ 1 b p0)
    (hc : ContDiffAt ℝ 1 c p0) : ContDiffAt ℝ 1 (fun x => xyz (a x) (b x) (c x)) p0 := by
  have e : (fun x => xyz (a x) (b x) (c x)) =
      fun x => a x • xyz 1 0 0 + b x • xyz 0 1 0 + c x • xyz 0 0 1 :=
    funext fun x => xyz_split _ _ _
  rw [e]
  exact ((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add
    (hc.smul contDiffAt_const)

theorem cdAt_R {g : F → ℝ} (hg : ContDiffAt ℝ 1 g p0) (h1 : g p0 ^ 2 < 1) :
    ContDiffAt ℝ 1 (fun x => R (g x)) p0 := by
  unfold R
  exact (contDiffAt_const.sub (hg.pow 2)).sqrt (by linarith)

theorem cdAt_ring8 {a b h e c s : F → ℝ} (ha : ContDiffAt ℝ 1 a p0) (hb : ContDiffAt ℝ 1 b p0)
    (hh : ContDiffAt ℝ 1 h p0) (he : ContDiffAt ℝ 1 e p0) (hc : ContDiffAt ℝ 1 c p0)
    (hs : ContDiffAt ℝ 1 s p0) (ha1 : a p0 ^ 2 < 1) (hb1 : b p0 ^ 2 < 1) (hh1 : h p0 ^ 2 < 1)
    (he1 : e p0 ^ 2 < 1) :
    ContDiffAt ℝ 1 (fun x => ring8 (a x) (b x) (h x) (e x) (c x) (s x)) p0 := by
  have Ra := cdAt_R ha ha1; have Rb := cdAt_R hb hb1
  have Rh := cdAt_R hh hh1; have Re := cdAt_R he he1
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact cdAt_xyz Ra contDiffAt_const ha
  · exact cdAt_xyz (Rb.mul hc) (Rb.mul hs) hb.neg
  · exact cdAt_xyz contDiffAt_const Rh hh
  · exact cdAt_xyz (Re.mul hs).neg (Re.mul hc) he.neg
  · exact cdAt_xyz Ra.neg contDiffAt_const ha
  · exact cdAt_xyz (Rb.mul hc).neg (Rb.mul hs).neg hb.neg
  · exact cdAt_xyz contDiffAt_const Rh.neg hh
  · exact cdAt_xyz (Re.mul hs) (Re.mul hc).neg he.neg

end cdat

abbrev P4 := ℝ × ℝ × ℝ × ℝ

def qbase : P4 := (codeQ, 0, 0, 0)

theorem inHalf_cd : ContDiffAt ℝ 1 (fun p : P4 => inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) qbase := by
  have hq := q_bounds
  have e : (fun p : P4 => inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) = fun p : P4 =>
      ring8 (Real.sqrt p.1 * Real.exp p.2.1) (Real.sqrt p.1 * Real.exp p.2.2.1)
        (Real.sqrt p.1 * Real.exp (-p.2.1)) (Real.sqrt p.1 * Real.exp (-p.2.2.1))
        (Real.cos (Real.pi / 4 + p.2.2.2)) (Real.sin (Real.pi / 4 + p.2.2.2)) :=
    funext fun p => inHalf_ring8 _ _ _ _
  rw [e]
  have hM : ContDiffAt ℝ 1 (fun p : P4 => Real.sqrt p.1) qbase :=
    contDiffAt_fst.sqrt (by simp [qbase]; linarith)
  have hu : ContDiffAt ℝ 1 (fun p : P4 => p.2.1) qbase := contDiffAt_snd.fst
  have hv : ContDiffAt ℝ 1 (fun p : P4 => p.2.2.1) qbase := contDiffAt_snd.snd.fst
  have hψ : ContDiffAt ℝ 1 (fun p : P4 => p.2.2.2) qbase := contDiffAt_snd.snd.snd
  have h2 : (Real.sqrt codeQ) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  apply cdAt_ring8
  · exact hM.mul (Real.contDiff_exp.contDiffAt.comp _ hu)
  · exact hM.mul (Real.contDiff_exp.contDiffAt.comp _ hv)
  · exact hM.mul (Real.contDiff_exp.contDiffAt.comp _ hu.neg)
  · exact hM.mul (Real.contDiff_exp.contDiffAt.comp _ hv.neg)
  · exact Real.contDiff_cos.contDiffAt.comp _ (contDiffAt_const.add hψ)
  · exact Real.contDiff_sin.contDiffAt.comp _ (contDiffAt_const.add hψ)
  · show (Real.sqrt codeQ * Real.exp 0) ^ 2 < 1
    rw [Real.exp_zero, mul_one]; exact h2
  · show (Real.sqrt codeQ * Real.exp 0) ^ 2 < 1
    rw [Real.exp_zero, mul_one]; exact h2
  · show (Real.sqrt codeQ * Real.exp (-0)) ^ 2 < 1
    rw [neg_zero, Real.exp_zero, mul_one]; exact h2
  · show (Real.sqrt codeQ * Real.exp (-0)) ^ 2 < 1
    rw [neg_zero, Real.exp_zero, mul_one]; exact h2

theorem inHalf_lip : ∃ C1 ρ1 : ℝ, 0 ≤ C1 ∧ 0 < ρ1 ∧ ∀ p : P4, dist p qbase < ρ1 →
    dist (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) optEight ≤ C1 * dist p qbase := by
  obtain ⟨K, t, ht, hlip⟩ := inHalf_cd.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K, ρ, K.2, hρ, fun p hp => ?_⟩
  have h : dist (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2)
      (inHalf qbase.1 qbase.2.1 qbase.2.2.1 qbase.2.2.2) ≤ K * dist p qbase :=
    hlip.dist_le_mul p (hball hp) qbase (hball (Metric.mem_ball_self hρ))
  have e : inHalf qbase.1 qbase.2.1 qbase.2.2.1 qbase.2.2.2 = optEight := optEight_inHalf.symm
  rw [e] at h
  exact h

theorem dist_qbase_le (δ u v ψ : ℝ) :
    dist ((codeQ + δ, u, v, ψ) : P4) qbase ≤ |δ| + |u| + |v| + |ψ| := by
  simp only [qbase, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero]
  refine max_le (by linarith [abs_nonneg u, abs_nonneg v, abs_nonneg ψ]) (max_le ?_ (max_le ?_ ?_))
  · linarith [abs_nonneg δ, abs_nonneg v, abs_nonneg ψ]
  · linarith [abs_nonneg δ, abs_nonneg u, abs_nonneg ψ]
  · linarith [abs_nonneg δ, abs_nonneg u, abs_nonneg v]

end Sphere.Work.M545
