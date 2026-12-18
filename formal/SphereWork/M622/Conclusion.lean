import SphereWork.M622.Reduction
import SphereWork.M622.RingUniform
import SphereWork.M622.Uniform

/-! # Uniform estimates for the tuned family -/

namespace Sphere.Proofs.M622
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem kappa_negative (hs : M615) : pentKappa < 0 := by
  have h : pentAmp 1 < 0 := by linarith [hs.1]
  have h₅ : pentAmp 1 ^ 5 < 0 := by
    rw [show 5 = 4+1 by rfl,pow_succ]
    have h₂ := sq_pos_of_ne_zero h.ne
    exact mul_neg_of_pos_of_neg (by rw [show 4 = 2*2 by rfl,pow_mul]; exact sq_pos_of_pos h₂) h
  unfold pentKappa
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h₅) (by positivity)

theorem phase_limit (hm : M610) (hae : M612) (hbase : M614) (hs : M615) (hM : M621) :
    Sphere.Tasks.M622 := by
  intro W₀ P₀ hw
  let c₀ := -phaseDer P₀ 1 / pentKappa
  have h₀ : 0 < c₀ := by
    have h₁ : 0 < phaseDer P₀ 1 := by linarith [(hbase.1 W₀ P₀ hw).1]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos h₁) (kappa_negative hs)
  refine ⟨h₀,fun ε hε => ?_⟩
  let a := c₀/2
  let b := 3*c₀/2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨T,hT⟩ := exists_germs hm hae hM (b := b) ha
  have hδ : 0 < min ε (ε/(b+1)) := by positivity
  have hnear := (ready_near hm).and
    ((rate_control hm hs hw hδ).and (ring_control hm hs hw hε))
  have ht : Tendsto (fun L : ℝ => (Real.sqrt L)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (uniform_param hnear b))
  refine ⟨max 0 (max R T),fun L hL => ?_⟩
  have hl : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hlarge := lt_of_le_of_lt (le_max_right _ _) hL
  have hr := hR L (le_trans (le_max_left _ _) hlarge.le)
  have hg := hT L (lt_of_le_of_lt (le_max_right _ _) hlarge)
  let h := (Real.sqrt L)⁻¹
  have hh : h ≠ 0 := by unfold h; positivity
  have he : (h^2)⁻¹ = L := by unfold h; rw [inv_pow,inv_inv,Real.sq_sqrt hl.le]
  let B := coefficient hm h
  have hB (x : ℝ) (hx : x ∈ Icc 0 b) : DifferentiableAt ℝ B x ∧
      |deriv B x - pentKappa| < min ε (ε/(b+1)) := by
    have h₁ := (hr x hx).2.1
    have h₂ := coefficient_deriv hm hh h₁.1
    refine ⟨h₂.differentiableAt,?_⟩
    unfold B
    rw [h₂.deriv]
    exact h₁.2
  have hz : B 0 = phaseDer P₀ 1 :=
    coefficient_eq hm hh (hr 0 ⟨le_rfl,hb.le⟩).1 (W := W₀) (by rw [no_tuning]; exact hw)
  refine ⟨B,fun c hc => ?_⟩
  have hcp := ha.trans_le hc.1
  have hc' : c ∈ Icc 0 b := ⟨hcp.le,hc.2⟩
  have hval := value_estimate hcp (b := b) hc.2 hε (B := B)
    (fun x hx => ⟨(hB x hx).1,lt_of_lt_of_le (hB x hx).2 (min_le_right _ _)⟩)
  rw [hz] at hval
  obtain ⟨W,P,hred⟩ := hg c hc
  have hu : reducedPent (tunedPent (h^2)⁻¹ c 0) W P := by rw [he]; exact hred
  exact ⟨(hB c hc').1,hval,lt_of_lt_of_le (hB c hc').2 (min_le_left _ _),
    W,P,hred,coefficient_eq hm hh (hr c hc').1 hu,
    (hr c hc').2.2 h c hh rfl W P hu⟩

end
end Sphere.Proofs.M622
