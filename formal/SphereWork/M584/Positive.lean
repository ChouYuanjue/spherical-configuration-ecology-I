import SphereWork.M584.Rotation
import SphereWork.M584.Tube

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal ContDiff

variable {n : ℕ} {X : Points n} {f g : ℝ → ℝ} {D : ℝ}

private lemma joint_deriv {m k : ℕ∞ω} {a : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ m (Function.uncurry a)) (hm : k + 1 ≤ m) :
    ContDiff ℝ k (Function.uncurry (fun h => deriv (a h))) := by
  have c : ContDiff ℝ m (Function.uncurry (fun p : ℝ × ℝ => a p.1)) :=
    ha.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact c.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) hm

set_option maxHeartbeats 600000 in
lemma joint_second (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (D : ℝ) :
    Continuous (fun p : (ℝ × Points n) × Points n =>
      secondVar (adjusted f g D p.1.1) p.1.2 p.2) := by
  have d := joint_deriv (k := 2) (adjusted_reg hf hg D) (by decide)
  have dd := joint_deriv (k := 1) d (by decide)
  have c (i j : Fin n) : Continuous (fun p : (ℝ × Points n) × Points n =>
      (p.1.1,⟪p.1.2 i,p.1.2 j⟫)) := by fun_prop
  have d' (i j : Fin n) := d.continuous.comp (c i j)
  have dd' (i j : Fin n) := dd.continuous.comp (c i j)
  simp only [Function.comp_def, Function.uncurry] at d' dd'
  simp only [secondVar,edgeD,iteratedDeriv_succ,iteratedDeriv_zero]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((dd' i j).mul (by fun_prop)).add ((d' i j).mul (by fun_prop))

/-- Uniform positivity on the normal spaces of moving configurations. -/
lemma positive_near (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (h : ∀ v, normalSlice X v → v ≠ 0 → 0 < secondVar (addLine f D) X v) :
    ∀ᶠ p in 𝓝 ((0:ℝ),X), ∀ v, normalSlice p.2 v → v ≠ 0 →
      0 < secondVar (adjusted f g D p.1) p.2 v := by
  have ev : ∀ᶠ p in 𝓝 ((0:ℝ),X), ∀ v ∈ sphere (0 : Points n) 1,
      normalSlice p.2 v → 0 < secondVar (adjusted f g D p.1) p.2 v := by
    apply tube (isCompact_sphere _ _)
    intro v hv
    by_cases nv : normalSlice X v
    · have ne : v ≠ 0 := by intro e; simp [e] at hv
      have q : 0 < secondVar (adjusted f g D 0) X v := by
        rw [adjusted_zero]
        exact h _ nv ne
      have hp : ∀ᶠ z : (ℝ × Points n) × Points n in 𝓝 ((0,X),v),
          0 < secondVar (adjusted f g D z.1.1) z.1.2 z.2 :=
        (joint_second hf hg D).continuousAt.eventually (lt_mem_nhds q)
      filter_upwards [hp] with z hz using fun _ => hz
    · have c : Continuous (fun z : (ℝ × Points n) × Points n => (z.1.2,z.2)) :=
        continuous_fst.snd.prodMk continuous_snd
      have he : ∀ᶠ z : (ℝ × Points n) × Points n in 𝓝 ((0,X),v),
          ¬ normalSlice z.1.2 z.2 :=
        c.continuousAt.eventually (normal_closed.isOpen_compl.mem_nhds nv)
      filter_upwards [he] with z hz using fun hn => (hz hn).elim
  filter_upwards [ev] with p hp using pos_by_scaling _ _ hp

theorem transfer_positive (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t)
    {B : ℝ} (b : 0 < B) (bd : D ≤ B)
    (m : Minimum (dot (third f B)) X) (sx : Centered X)
    (hp : ∀ v, normalSlice X v → v ≠ 0 → 0 < secondVar (adjusted f g D B⁻¹) X v) :
    Nondegenerate (third f B) X := by
  apply lift_positive (third_reg hf B) m
  intro w hw ne
  rw [third_second eg b]
  exact (hp w hw ne).trans_le
    (shift_second (smooth_reg hf hg _) m.1.2 sx D B w bd)

end Sphere.Proofs.M584Work
