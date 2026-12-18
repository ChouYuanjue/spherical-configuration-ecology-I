import SphereWork.M577.Tail

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

private lemma split_derivative {f g E : ℝ → ℝ} {a c θ : ℝ}
    (hf : ContDiffAt ℝ 2 f θ) (hg : ContDiffAt ℝ 2 g θ)
    (e : E =ᶠ[𝓝 θ] fun t => c + a * f t + g t) :
    iteratedDeriv 2 E θ = a * iteratedDeriv 2 f θ + iteratedDeriv 2 g θ := by
  have de : deriv E =ᶠ[𝓝 θ] fun t => a * deriv f t + deriv g t := by
    filter_upwards [e.deriv,hf.eventually (by norm_num),hg.eventually (by norm_num)]
      with t ht ft gt
    have df := ((ft.differentiableAt (by norm_num)).hasDerivAt.const_mul a).const_add c
    exact ht.trans (df.add (gt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have df := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have dg := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  exact de.deriv.eq_of_nhds.trans ((df.const_mul a).add dg).deriv

namespace Branch
variable (B : Branch)

def energy (s : ℝ) (p : Param) := Energy (dot (thresholdPot s)) (B.curve p)
def principal (p : Param) (s : ℝ) := coefficient (cap p.1) s * curvature B.prodA p

/-- The limiting second derivative of the scaled angular energy. -/
lemma principal_zero : B.principal 0 0 = 2592 := by
  rw [principal,B.curvature_zero]
  norm_num [coefficient,divisor,cap]

lemma principal_cont :
    ContinuousAt (fun z : Param × ℝ × ℝ => B.principal z.1 z.2.1) 0 := by
  have c : Continuous (fun z : Param × ℝ × ℝ => coefficient (cap z.1.1) z.2.1) := by
    unfold coefficient divisor cap
    fun_prop (disch := intros; positivity)
  have a : ContinuousAt (fun z : Param × ℝ × ℝ => curvature B.prodA z.1) 0 :=
    (curvature_continuous B.prodA_smooth).tendsto.comp (continuous_fst.tendsto _)
  exact c.continuousAt.mul a

lemma reduction : ∀ᶠ p in 𝓝 (0:Param), ∀ s : ℝ,
    curvature (B.energy s) p = B.principal p s * p.1^6 +
      iteratedDeriv 2 (fun t => tail s (B.curve (p.1,t))) p.2 := by
  filter_upwards [B.curve_smooth.eventually (by norm_num),B.prodA_smooth.eventually (by norm_num),
    (B.pair.and B.w_pos).eventually_nhds] with p hg hf h
  intro s
  have c : Continuous (fun t : ℝ => (p.1,t)) := by fun_prop
  have eq : (fun t => B.energy s (p.1,t)) =ᶠ[𝓝 p.2] fun t =>
      constantEnergy (cap p.1) s + (coefficient (cap p.1) s * p.1^6) * B.prodA (p.1,t) +
      tail s (B.curve (p.1,t)) := by
    filter_upwards [(c.tendsto p.2).eventually h] with t ht
    exact B.exact_energy ht.1 ht.2 _
  have gh : ContDiffAt ℝ 2 (fun t => tail s (B.curve (p.1,t))) p.2 :=
    (tail_smooth s).contDiffAt.comp p.2 (slice_smooth hg)
  rw [curvature,split_derivative (slice_smooth hf) gh eq,principal,curvature]
  ring

def Good (p : Param) (s : ℝ) : Prop :=
  ContDiffAt ℝ 2 B.curve p ∧ Pair (B.U p) (B.V p) (cap p.1) ∧
    0 < B.w p ∧ 0 < curvature (B.energy s) p

/-- Use the normalized tail size as a separate parameter. This gives a
single neighborhood and does not require the exponent to stay positive. -/
lemma positive_near (hM124 : M124) :
    ∀ᶠ z in 𝓝 (0 : Param × ℝ × ℝ), 0 < z.1.1 → z.2.2 * z.1.1^6 = z.2.1^2 →
      B.Good z.1 z.2.1 := by
  obtain ⟨a,b,bound⟩ := tail_bound hM124 B
  have ct : ContinuousAt (fun z : Param × ℝ × ℝ => tailFactor B a b z.1) 0 :=
    (tailFactor_cont B a b).tendsto.comp (continuous_fst.tendsto _)
  have cr : ContinuousAt (fun z : Param × ℝ × ℝ => tailFactor B a b z.1 * z.2.2) 0 :=
    ct.mul (by fun_prop : ContinuousAt (fun z : Param × ℝ × ℝ => z.2.2) 0)
  have lt : ∀ᶠ z in 𝓝 (0 : Param × ℝ × ℝ),
      tailFactor B a b z.1 * z.2.2 < B.principal z.1 z.2.1 := by
    apply cr.tendsto.eventually_lt B.principal_cont.tendsto
    change tailFactor B a b 0 * 0 < B.principal 0 0
    rw [B.principal_zero,mul_zero]
    norm_num
  have fst : Tendsto (fun z : Param × ℝ × ℝ => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have small : ∀ᶠ z in 𝓝 (0 : Param × ℝ × ℝ), |z.2.1| < 1 :=
    (show Continuous (fun z : Param × ℝ × ℝ => |z.2.1|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [fst.eventually B.pair,fst.eventually B.w_pos,
    fst.eventually (B.curve_smooth.eventually (by norm_num)),fst.eventually B.reduction,
    small,lt] with z hp hw hc hr hs hlt
  intro hx he
  refine ⟨hc,hp,hw,?_⟩
  have lower := (abs_le.mp (bound z.1 hc hp.unit z.2.1 hs.le)).1
  have strict := mul_lt_mul_of_pos_right hlt (pow_pos hx 6)
  rw [mul_assoc,he] at strict
  rw [hr]
  linarith only [strict,lower]

end Branch

end Sphere.Proofs.M577Work
