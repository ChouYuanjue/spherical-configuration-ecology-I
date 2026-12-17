import SphereWork.M434.Count
import SphereWork.M434.Squares
import SphereWork.M434.Slack
import SphereWork.M434.CircleGap

namespace Sphere.M434Gap
open Sphere.Tasks Sphere.M434Plane Sphere.M434Geometry Sphere.M434Fourier
open Sphere.M434Scalar Sphere.M434Count Real
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem ordered {Y : Points 7} (hy : Configuration Y) {e : E} (he : ‖e‖=1)
    (hEq : ∀ i : Fin 5, ⟪e,Y (eqIndex i)⟫=0)
    (H : M433) (H' : M407) {s : ℝ} (hs : 0 < s) :
    Energy (dot (expPot s)) bipyramid ≤ Energy (dot (expPot s)) Y ∧
    (Energy (dot (expPot s)) bipyramid = Energy (dot (expPot s)) Y →
      shape Y=shape bipyramid) := by
  obtain ⟨r,θ,hr,hr',hrp,hcircle,hmid⟩ := planarize hy e he hEq
  obtain ⟨c,a,b,d,ha,hb,hd,hpoly⟩ := H s hs
  let p := ⟪Y 0,Y 1⟫
  let x := fun i => ⟪Y 0,Y (eqIndex i)⟫
  let y := fun i => ⟪Y 1,Y (eqIndex i)⟫
  let t := fun i => r*cos (θ i)
  let D := fun i => exp (s*x i)+exp (s*y i)-2*(1+s*t i+κ s*(t i)^2)
  let B := exp (s*p)-exp (-s)-2*s*exp (-s)*r^2
  let G := a*M θ 1+b*M θ 2+d*M θ 3+2*s*r*C θ 1+κ s*r^2*(5+C θ 2)+2*s*exp (-s)*r^2
  have hD (i : Fin 5) : 0≤D i ∧ (D i=0 → x i=y i) := by
    have hx := lower_inner hy 0 (eqIndex i)
    have hy' := lower_inner hy 1 (eqIndex i)
    have h : -1 ≤ t i := by dsimp [t]; linarith [hmid i]
    exact M434Slack.mixed hs h (hmid i).symm
  have hB : 0≤B ∧ (B=0 → r=0 → p= -1) := M434Slack.pole hs hrp
  have hG : 0≤G ∧ (G=0 → r=0) := squares hs hr hr' ha hb hd.le
  obtain ⟨hW,hW0⟩ := circle_slack H' hs θ
  have hT : 0 ≤ ∑ i,D i := Finset.sum_nonneg fun i _ => (hD i).1
  have hm : (∑ i,D i) = (∑ i, (exp (s*x i)+exp (s*y i))) -
      (10+2*s*r*C θ 1+κ s*r^2*(5+C θ 2)) := by
    rw [←sum_model s (κ s) r θ]
    unfold D t
    rw [Finset.sum_sub_distrib]
  have hc : edges (fun i j => expPot s ⟪Y (eqIndex i),Y (eqIndex j)⟫) =
      circleEnergy (expPot s) θ := by simp only [hcircle,circleEnergy]
  have hgap : Energy (dot (expPot s)) Y-Energy (dot (expPot s)) bipyramid =
      circSlack s θ+(∑ i,D i)+B+G := by
    rw [bip,reg_energy _ _ _ _ _ hpoly,split,hc,hm]
    unfold circSlack
    rw [interp (cubicAt (expPot s) far near) θ c a b d hpoly]
    change exp (s*p)+(∑ i,(exp (s*x i)+exp (s*y i)))+_ - _ = _
    dsimp only [B,G]
    ring
  constructor
  · linarith only [hgap,hW,hT,hB.1,hG.1]
  · intro eq
    have allzero : circSlack s θ=0 ∧ (∑ i,D i)=0 ∧ B=0 ∧ G=0 := by
      constructor <;> [skip;constructor <;> [skip;constructor]] <;> linarith only [hgap,hW,hT,hB.1,hG.1,eq]
    obtain ⟨hcc,hsum,hb0,hg0⟩ := allzero
    have h0 := hG.2 hg0
    apply shape_eq_bipyramid_of_pentData01 hy
    refine ⟨hB.2 hb0 h0,?_,?_⟩
    · intro k hk0 hk1
      obtain ⟨i,rfl⟩ := eqIndex_surj k hk0 hk1
      have di := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hD j).1)).mp hsum i (Finset.mem_univ i)
      have hxy := (hD i).2 di
      have hmi := hmid i
      rw [h0,zero_mul] at hmi
      change x i=0 ∧ y i=0
      change (x i+y i)/2=0 at hmi
      constructor <;> linarith
    · intro k l hk0 hk1 hl0 hl1 hkl
      obtain ⟨i,rfl⟩ := eqIndex_surj k hk0 hk1
      obtain ⟨j,rfl⟩ := eqIndex_surj l hl0 hl1
      rw [hcircle]
      apply neardata
      apply hW0 hcc i j
      change i.val+2 < j.val+2 at hkl
      omega

theorem fixed {X : Points 7} (hx : Configuration X) (hc : fiveCircle X)
    (H : M433) (H' : M407) {s : ℝ} (hs : 0<s) :
    Energy (dot (expPot s)) bipyramid ≤ Energy (dot (expPot s)) X ∧
    (Energy (dot (expPot s)) bipyramid=Energy (dot (expPot s)) X → shape X=shape bipyramid) := by
  obtain ⟨σ,e,he,hE⟩ := arrange hc
  have hy : Configuration (X ∘ σ) := ⟨hx.1.comp σ.injective,fun i => hx.2 _⟩
  have h := ordered hy he hE H H' hs
  rwa [energy_perm,shape_comp_perm] at h

end
end Sphere.M434Gap
