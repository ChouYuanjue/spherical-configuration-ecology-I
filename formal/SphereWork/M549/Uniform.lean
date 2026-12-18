import SphereWork.M549.Joint
import SphereWork.M549.HalfStep

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

lemma psi_continuous (k : ℝ × ℝ) :
    ContinuousAt (fun z : (ℝ × Points 8) × (ℝ × ℝ) =>
      Psi (P.g z.1.1) z.2.1 z.2.2 z.1.2) ((0,optEight),k) := by
  simp only [Psi_eq]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have cx : ContinuousAt (fun z : (ℝ × Points 8) × (ℝ × ℝ) => (z.1.1,⟪z.1.2 i,z.1.2 j⟫)) ((0,optEight),k) := by
    fun_prop
  have cy : ContinuousAt (fun z : (ℝ × Points 8) × (ℝ × ℝ) => (z.1.2,z.2)) ((0,optEight),k) := by fun_prop
  have d := (cont_Dk i j).continuousAt.comp cy
  have dd := (cont_DDk i j).continuousAt.comp cy
  have c := (P.deriv_joint ⟪optEight i,optEight j⟫).comp
    (f := fun z : (ℝ × Points 8) × (ℝ × ℝ) => (z.1.1,⟪z.1.2 i,z.1.2 j⟫)) cx
  have b := (P.deriv2_joint ⟪optEight i,optEight j⟫).comp
    (f := fun z : (ℝ × Points 8) × (ℝ × ℝ) => (z.1.1,⟪z.1.2 i,z.1.2 j⟫)) cx
  exact ((b.mul (d.pow 2)).add (c.mul dd)).tendsto

lemma uniform_near (hM535 : M535) (hM519 : M519) :
    ∃ m > 0, ∃ r > 0, ∀ᶠ δ in 𝓝 (0:ℝ), ∀ W, dist W optEight < r → NearO (P.g δ) m W := by
  obtain ⟨_,hk,w,l,c,hw,h⟩ := P.spectrum.self_of_nhds
  obtain ⟨m,hm,e⟩ := Psi_unif hM535 hM519 h hw hk
  have joint : ∀ᶠ z in 𝓝 ((0:ℝ),optEight), ∀ k ∈ circ, m < Psi (P.g z.1) k.1 k.2 z.2 := by
    apply circ_compact.eventually_forall_of_forall_eventually
    intro k hk
    exact (P.psi_continuous k).eventually (lt_mem_nhds (e.self_of_nhds k.1 k.2 hk))
  refine ⟨m,hm,uniform_at (P := fun δ W => NearO (P.g δ) m W) ?_⟩
  have snd := continuous_snd.tendsto ((0:ℝ),optEight)
  filter_upwards [joint,snd.eventually near_lt1,snd.eventually near_odd] with z hz hu ho
  exact ⟨hu,fun a b hab => hz (a,b) hab,ho⟩

lemma first_transfer (X : Points 8)
    (h : ∀ i, firstVar (P.g 0) X (vf i X) < 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),X), ∀ i, firstVar (P.g z.1) z.2 (vf i z.2) < 0 := by
  refine eventually_all.mpr fun i => ?_
  have hc := P.first_joint (θ := Prod.fst) (X := Prod.snd) (v := fun z => vf i z.2)
    (p := ((0:ℝ),X)) continuousAt_fst rfl continuousAt_snd
    ((cont_vf i).continuousAt.comp continuousAt_snd)
  exact hc.eventually_lt continuousAt_const (h i)

lemma uniform_edges (hM535 : M535) (hM519 : M519) :
    ∀ᶠ z in 𝓝 ((0:ℝ),optEight), ∀ M, codeQ ≤ M → M < 1 → capMin (P.g z.1) M z.2 →
      ∀ i, ⟪z.2 i,z.2 (i+2)⟫ = M := by
  obtain ⟨_,hk,w,l,c,hw,h⟩ := P.spectrum.self_of_nhds
  have base_sign := near_signs hM535 hM519 h hw hk
  have change_sign := P.first_transfer optEight (fun i => (base_sign.self_of_nhds i).2.2)
  have snd := continuous_snd.tendsto ((0:ℝ),optEight)
  filter_upwards [change_sign,snd.eventually base_sign,snd.eventually near_far] with z e b s
  exact eq_A_of_signs (f := P.g z.1) (X := z.2) (fun i => ⟨(b i).1,(b i).2.1,e i⟩) s
    (fun _ _ => (P.whole z.1).differentiable (by simp) _)

lemma energy_reg :
    ContDiffAt ℝ ∞ (fun z : ℝ × P4 => F (P.g z.1) z.2) (0,base) := by
  have c : Jet.Smooth (fun p : ℝ × ℝ => halfFn (P.g p.1) p.2) (0,codeQ) := by
    refine halfFn_smooth (f := fun p : ℝ × ℝ => P.g p.1) (M := Prod.snd)
      contDiffAt_snd q_pos q_lt_one ?_
    intro t
    exact (P.smooth t).comp
      (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) ((0,codeQ),t) (by fun_prop)
  exact ContDiffAt.comp (f := fun z : ℝ × P4 => ((z.1,z.2.1),z.2.2)) (0,base) c (by fun_prop)

private lemma normBound {E V : Type} [TopologicalSpace E] [NormedAddCommGroup V]
    {f : E → V} {x : E} (h : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 :=
  h.norm.eventually_lt continuousAt_const (lt_add_one _)

lemma uniform_energy :
    ∃ ε > 0, ∃ K ≥ 0,
      (∀ x, dist x base < ε → Good (hA x) (hB x) (hH x) (hE x) (hC x) (hS x)) ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), ContDiffOn ℝ 2 (F (P.g δ)) (Metric.ball base ε) ∧
        ∀ x ∈ Metric.closedBall base (ε/2), ‖fderiv ℝ (fderiv ℝ (F (P.g δ))) x‖ ≤ K := by
  let G := fun δ => F (P.g δ)
  let L := fun z : ℝ × P4 => fderiv ℝ (fderiv ℝ (G z.1)) z.2
  let K := ‖L (0,base)‖ + 1
  have c : ContDiffAt ℝ 2 (Function.uncurry G) (0,base) := P.energy_reg.of_le (by norm_num)
  have h : ∀ᶠ z in 𝓝 ((0:ℝ),base), ContDiffAt ℝ 2 (G z.1) z.2 ∧ ‖L z‖ < K := by
    have b : ContinuousAt L (0,base) := joint_hess c
    have be : ∀ᶠ z in 𝓝 ((0:ℝ),base), ‖L z‖ < K :=
      normBound (V := P4 →L[ℝ] P4 →L[ℝ] ℝ) (f := L) b
    filter_upwards [c.eventually (by norm_num),be] with z cz hz
    exact ⟨fixed_smooth cz,hz⟩
  obtain ⟨r,hr,ev⟩ := uniform_at (P := fun t x => ContDiffAt ℝ 2 (G t) x ∧ ‖L (t,x)‖ < K) h
  obtain ⟨a,ha,hg⟩ := good_ball
  refine ⟨min a r,lt_min ha hr,K,by unfold K; positivity,
    fun x hx => hg x (lt_min_iff.mp hx).1,?_⟩
  filter_upwards [ev] with δ hd
  refine ⟨fun x hx => (hd x (lt_min_iff.mp (Metric.mem_ball.mp hx)).2).1.contDiffWithinAt,?_⟩
  intro x hx
  have xx := Metric.mem_closedBall.mp hx
  exact (hd x (by linarith [min_le_right a r])).2.le

end Family

end Sphere.Proofs.M549Work
