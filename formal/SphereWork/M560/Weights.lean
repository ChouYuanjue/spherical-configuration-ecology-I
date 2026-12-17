import SphereWork.M560.Derivatives
import SphereWork.M560.Interior
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter Set
open scoped Topology
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

def angSlope (g : ℝ → ℝ) (q : ℝ) : ℝ :=
  g (c₁ q) + g (c₂ q) - (1+Real.sqrt 2/2)*g (c₃ q) - (1-Real.sqrt 2/2)*g (c₄ q)

lemma orderBounds : 0 < codeQ ∧ codeQ < logHeight ∧ logHeight < 1/3 := by
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ 58 by norm_num)
  have hb := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hsn := Real.sqrt_nonneg (58:ℝ)
  have htn := Real.sqrt_nonneg (2:ℝ)
  have ha' : (761:ℝ)/100 < Real.sqrt 58 := by nlinarith
  have ha'' : Real.sqrt 58 < (762:ℝ)/100 := by nlinarith
  have hb' : (14:ℝ)/10 < Real.sqrt 2 := by nlinarith
  have hc : 0 < 1+2*Real.sqrt 2 := by positivity
  unfold codeQ logHeight
  refine ⟨by positivity, ?_, by linarith⟩
  apply (div_lt_iff₀ hc).2
  nlinarith [mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb')]

lemma slope_strict {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Iio 1)) :
    StrictMonoOn (angSlope g) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hpos : 0 < Real.sqrt 2/2 := by positivity
  have hlt : Real.sqrt 2/2 < 1 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := c_lt_one hx.1 hx.2
  obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := c_lt_one hy.1 hy.2
  unfold angSlope
  apply sub_lt_sub
  · apply sub_lt_sub
    · apply add_lt_add (hg hx₁ hy₁ hxy)
      apply hg hx₂ hy₂
      change 2*x-1 < 2*y-1; linarith
    · apply mul_lt_mul_of_pos_left _ (by linarith)
      apply hg hy₃ hx₃
      change -y+(1-y)*(Real.sqrt 2/2) < -x+(1-x)*(Real.sqrt 2/2); nlinarith [mul_pos (sub_pos.mpr hxy) hpos]
  · apply mul_lt_mul_of_pos_left _ (by linarith)
    apply hg hy₄ hx₄
    change -y-(1-y)*(Real.sqrt 2/2) < -x-(1-x)*(Real.sqrt 2/2); nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hlt)]

private lemma pieces_deriv {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (f g : ℝ → ℝ)
    (hf : ∀ t < 1, HasDerivAt f (g t) t) :
    HasDerivAt (fun h => 8*f (c₁ h)+4*f (c₂ h)+8*f (c₃ h)+8*f (c₄ h)) (8*angSlope g q) q := by
  obtain ⟨a,b,c,d⟩ := c_lt_one hq.1.le hq.2
  have d₁ : HasDerivAt c₁ 1 q := hasDerivAt_id q
  have d₂ : HasDerivAt c₂ 2 q := by unfold c₂; simpa using ((hasDerivAt_id' q).const_mul 2).sub_const 1
  have d₃ : HasDerivAt c₃ (-1-Real.sqrt 2/2) q := by
    unfold c₃
    convert (hasDerivAt_id' q).neg.add (((hasDerivAt_id' q).const_sub 1).mul_const (Real.sqrt 2/2)) using 1 <;> ring
  have d₄ : HasDerivAt c₄ (-1+Real.sqrt 2/2) q := by
    unfold c₄
    convert (hasDerivAt_id' q).neg.sub (((hasDerivAt_id' q).const_sub 1).mul_const (Real.sqrt 2/2)) using 1 <;> ring
  convert (((((hf _ a).comp q d₁).const_mul 8).add (((hf _ b).comp q d₂).const_mul 4)).add
    (((hf _ c).comp q d₃).const_mul 8)).add (((hf _ d).comp q d₄).const_mul 8) using 1
  · rfl
  · unfold angSlope; ring

lemma vanishing_slope {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (f g : ℝ → ℝ)
    (hf : ∀ t < 1, HasDerivAt f (g t) t) (hm : bestPrismHeight f q) : angSlope g q = 0 := by
  have hl : IsLocalMin (fun h => 8*f (c₁ h)+4*f (c₂ h)+8*f (c₃ h)+8*f (c₄ h)) q := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with h hh
    have e := hm.2 h ⟨hh.1.le,hh.2⟩
    rw [antiprism_pairs hq.1.le hq.2.le,antiprism_pairs hh.1.le hh.2.le] at e
    exact e
  have := hl.hasDerivAt_eq_zero (pieces_deriv hq f g hf)
  linarith

lemma exp_witness (h556 : M556) :
    ∃ s : ℝ, 0 < s ∧ angSlope (fun t => s*expPot s t) logHeight < 0 := by
  obtain ⟨hr,hc,hlog⟩ := orderBounds
  let target : ℝ := (logHeight+1/3)/2
  have htarget : target ∈ Set.Ioo codeQ (1/3) := ⟨by dsimp [target]; linarith, by dsimp [target]; linarith⟩
  obtain ⟨H,_,_,hi,hm⟩ := h556
  rw [←hi] at htarget
  obtain ⟨s,hs,he⟩ := htarget
  have hmin : bestPrismHeight (expPot s) target := (hm s hs target).mpr he.symm
  have htar : target ∈ Set.Ioo (0:ℝ) 1 := ⟨by dsimp [target]; linarith,by dsimp [target]; linarith⟩
  have hder (t : ℝ) (_ : t<1) : HasDerivAt (expPot s) (s*expPot s t) t := by
    unfold expPot; convert (((hasDerivAt_id' t).const_mul s).exp) using 1 <;> ring
  have hz := vanishing_slope htar _ _ hder hmin
  refine ⟨s,hs,lt_of_lt_of_le ?_ hz.le⟩
  apply slope_strict (a:=logHeight) (b:=target)
  · intro x hx y hy hxy
    apply mul_lt_mul_of_pos_left _ hs
    unfold expPot; exact Real.exp_strictMono (mul_lt_mul_of_pos_left hxy hs)
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨htar.1.le,htar.2⟩
  · dsimp [target];linarith

end Sphere.Work.M560
