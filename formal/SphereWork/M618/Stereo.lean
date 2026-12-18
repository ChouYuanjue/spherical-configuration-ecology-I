import SphereWork.M618.Slice
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real
open scoped Topology RealInnerProductSpace

def stereo (b x : E) := (1+⟪b,x⟫)⁻¹ • (x - ⟪b,x⟫ • b)
def coords (Y : Points 7) : Points 7 := fun i => stereo (bipyramid i) (Y i)
def Good (Y : Points 7) : Prop := ∀ i, 0 < 1 + ⟪bipyramid i,Y i⟫

lemma stereo_tan {b : E} (hb : ‖b‖ = 1) (x : E) : ⟪b,stereo b x⟫ = 0 := by
  simp [stereo,real_inner_smul_right,inner_sub_right,hb]

lemma stereo_inv {b x : E} (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (h : 0 < 1+⟪b,x⟫) :
    (1+‖stereo b x‖^2)⁻¹ • ((1-‖stereo b x‖^2) • b + (2:ℝ) • stereo b x) = x := by
  let d := ⟪b,x⟫
  have hd : 1+d ≠ 0 := h.ne'
  have hn : ‖stereo b x‖^2 = (1-d)/(1+d) := by
    unfold stereo
    rw [norm_smul,mul_pow,norm_inv,Real.norm_eq_abs,inv_pow,sq_abs,norm_sub_sq_real,
      real_inner_smul_right,real_inner_comm b x,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hb,hx]
    change ((1+d)^2)⁻¹ * (1^2-2*(d*d)+d^2*1^2) = _
    field_simp; ring
  rw [hn,show 1+(1-d)/(1+d) = 2/(1+d) by field_simp; ring,
    show 1-(1-d)/(1+d) = 2*d/(1+d) by field_simp; ring,inv_div]
  apply PiLp.ext; intro i
  unfold stereo
  simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  change (1+d)/2 * (2*d/(1+d)*b i + 2*((1+d)⁻¹*(x i-d*b i))) = _
  field_simp; ring

lemma coords_aligned {Y : Points 7} (hy : Aligned Y) : Aligned (coords Y) := by
  intro i
  unfold coords stereo
  rw [← b_aligned i,← hy i,H.inner_map_map,map_smul,map_sub,map_smul]

lemma coords_chart (hc : Configuration bipyramid) {Y : Points 7}
    (hy : Configuration Y) (hg : Good Y) :
    pentChart (0,coeff (coords Y)) (rest (coords Y)) = Y := by
  funext i
  have e : criticalMode (0,coeff (coords Y)) i + rest (coords Y) i = coords Y i := by
    rw [decompose_mode]
    simp [rest,add_sub_cancel]
  unfold pentChart
  rw [e]
  exact stereo_inv (hc.2 i) (hy.2 i) (hg i)

lemma aligned_ready (hc : Configuration bipyramid) (ε : ℝ) {Y : Points 7}
    (hy : Configuration Y) (hg : Good Y) (ha : Aligned Y) (hm : moment (coords Y) = 0)
    (hr : |coeff (coords Y)| < ε) (hw : ‖rest (coords Y)‖ < ε) : Ready ε Y := by
  let r := coeff (coords Y)
  let w := rest (coords Y)
  have hs : inStableBlock w :=
    rest_stable (fun i => stereo_tan (hc.2 i) _) (coords_aligned ha) hm
  have he : pentChart (0,r) w = Y := coords_chart hc hy hg
  rcases le_total 0 r with h|h
  · exact ⟨r,w,h,(le_abs_self r).trans_lt hr,hw,hs,
      ⟨Equiv.refl _,H,H_twice,ha⟩,LinearIsometryEquiv.refl ℝ E,fun i => (congrFun he i).symm⟩
  · let S := diagonalAction reflectIso reflectIndex
    have ha' : Aligned (S Y) := by
      intro i
      have hcomm : reflectIndex (flip7 i) = flip7 (reflectIndex i) := by fin_cases i <;> rfl
      change H (reflectIso (Y (reflectIndex i))) = reflectIso (Y (reflectIndex (flip7 i)))
      rw [hcomm,← ha]
      apply PiLp.ext; intro k; fin_cases k <;> simp [H_apply,turn,xyz]
    have he' : S Y = pentChart (0,-r) (S w) := by
      have a := actionChart phaseNeg reflectFix reflectCritical (0,r) w
      rw [he] at a
      simpa [S,phaseNeg] using a
    apply Ready.back (Q := reflectIso) (τ := reflectIndex)
    exact ⟨-r,S w,neg_nonneg.mpr h,(neg_le_abs r).trans_lt hr,
      (diagonalAction_norm _ _ _).trans_lt hw,
      (actionStable phaseNeg reflectFix reflectCritical w).mpr hs,
      ⟨Equiv.refl _,H,H_twice,ha'⟩,LinearIsometryEquiv.refl ℝ E,fun i => congrFun he' i⟩

lemma coords_origin (hc : Configuration bipyramid) : coords bipyramid = 0 := by
  funext i; simp [coords,stereo,hc.2]

lemma coords_cont {Y : Points 7} (hg : Good Y) : ContinuousAt coords Y := by
  rw [continuousAt_pi]
  intro i
  have h : ContinuousAt (fun X : Points 7 => X i) Y := (continuous_apply i).continuousAt
  have a : ContinuousAt (fun X : Points 7 => ⟪bipyramid i,X i⟫) Y :=
    ((innerSL ℝ (bipyramid i)).continuous.comp (continuous_apply i)).continuousAt
  exact (((continuousAt_const (y := (1:ℝ))).add a).inv₀ (hg i).ne').smul (h.sub (a.smul (continuousAt_const (y := bipyramid i))))

lemma near_coords (hc : Configuration bipyramid) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y in 𝓝 bipyramid, Good Y ∧ |coeff (coords Y)| < ε ∧ ‖rest (coords Y)‖ < ε := by
  have hg : ∀ᶠ Y in 𝓝 bipyramid, Good Y := by
    unfold Good
    apply eventually_all.mpr
    intro i
    have h : ContinuousAt (fun Y : Points 7 => 1+⟪bipyramid i,Y i⟫) bipyramid :=
      (continuousAt_const (y := (1:ℝ))).add
        ((innerSL ℝ (bipyramid i)).continuous.comp (continuous_apply i)).continuousAt
    exact h.eventually (lt_mem_nhds (show 0 < 1 + ⟪bipyramid i,bipyramid i⟫ by simp [hc.2]))
  have ht : Tendsto coords (𝓝 bipyramid) (𝓝 0) := by
    simpa only [coords_origin hc] using (coords_cont hg.self_of_nhds).tendsto
  have c : Continuous coeff := by
    unfold coeff pairing
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).inner continuous_const
  have d : Continuous rest := continuous_id.sub (c.smul continuous_const)
  have e : coeff 0 = 0 := by simp [coeff,pairing]
  have f : rest 0 = 0 := by simp [rest,e]
  exact hg.and (ht.eventually ((c.abs.continuousAt.eventually
    (gt_mem_nhds (show |coeff 0| < ε by simpa [e] using hε))).and
    (d.norm.continuousAt.eventually (gt_mem_nhds (show ‖rest 0‖ < ε by simpa [f] using hε)))))

end Sphere.Proofs.M618Work
