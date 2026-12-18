import SphereWork.M629.RingNormal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Exact Gram table of the two three-rings. The double-counting and relabel
identities are adapted from accepted M442 (Runcheng Zhang, ba43ecc), CC BY-NC 4.0. -/
noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks Real
open scoped RealInnerProductSpace BigOperators

private lemma ordered {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2 * Energy (dot f) X = ∑ i, ((∑ j, f ⟪X i,X j⟫)-f ⟪X i,X i⟫) := by
  let g := fun i j : Fin n => if i < j then f ⟪X i,X j⟫ else 0
  have e : Energy (dot f) X = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) X = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs;rw [e]
  conv_lhs => rhs;rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  have eq : f ⟪X i,X i⟫ = ∑ j, if i=j then f ⟪X i,X j⟫ else 0 := by simp
  conv_rhs => rhs;rw [eq]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

lemma energy_of_shape {n : ℕ} {X Y : Points n} (e : shape X=shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp e
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin n) : ∑ j, f ⟪Y (σ i),Y (σ j)⟫ =
      ∑ j, f ⟪Y (σ i),Y j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪Y (σ i),Y j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪Y i,Y j⟫)-f ⟪Y i,Y i⟫)

lemma cap_of_shape {n : ℕ} {X Y : Points n} {v : ℝ} (he : shape X=shape Y)
    (hx : MaxLt X v) : MaxLt Y v := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp he.symm
  intro i j hij
  rw [hσ i,hσ j,Q.inner_map_map]
  rcases lt_trichotomy (σ i) (σ j) with h|h|h
  · exact hx _ _ h
  · exact (hij.ne (σ.injective h)).elim
  · rw [real_inner_comm]
    exact hx _ _ h

private def delta : ℝ := 2*π/3

private lemma polarDot (a b x y : ℝ) :
    ⟪polar a x,polar b y⟫ = a*b+√(1-a^2)*√(1-b^2)*cos (y-x) := by
  rw [coord_inner, cos_sub]
  simp [polar,xyz]
  ring

private lemma polarUnit {a : ℝ} (ha : |a|<1) (x : ℝ) :
    ‖polar a x‖ = 1 := by
  have hs : a^2 ≤ 1 := by
    obtain ⟨h1,h2⟩ := abs_lt.mp ha
    have hm := mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ 1+a by linarith)
    nlinarith only [hm]
  have ht : √(1-a^2)*√(1-a^2) = 1-a^2 := by
    rw [← pow_two,Real.sq_sqrt (sub_nonneg.mpr hs)]
  have h : ‖polar a x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,polarDot,sub_self,cos_zero,mul_one,ht]
    ring
  nlinarith [norm_nonneg (polar a x)]

private lemma lowArg : cos delta = -(1/2 : ℝ) := by
  rw [delta,show 2*π/3=π-π/3 by ring,cos_sub,cos_pi,sin_pi,cos_pi_div_three]
  ring

private lemma highArg : cos (2*delta) = -(1/2 : ℝ) := by
  rw [show 2*delta=2*π-delta by unfold delta; ring,show 2*π-delta=(-delta)+2*π by ring,
    Real.cos_add_two_pi,cos_neg,lowArg]

private def innerRing (a : ℝ) : ℝ := a^2-(1-a^2)/2

private lemma sameRing {a : ℝ} (ha : |a|<1) (θ : ℝ) (i j : Fin 3) (hne : i≠j) :
    ⟪polar a (i.val*delta+θ),polar a (j.val*delta+θ)⟫ = innerRing a := by
  have hs : a^2 ≤ 1 := by
    obtain ⟨h1,h2⟩ := abs_lt.mp ha
    have hm := mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ 1+a by linarith)
    nlinarith only [hm]
  have ht : √(1-a^2)*√(1-a^2) = 1-a^2 := by
    rw [← pow_two,Real.sq_sqrt (sub_nonneg.mpr hs)]
  rw [polarDot,ht,← pow_two a]
  have e : (j.val:ℝ)*delta+θ-(i.val*delta+θ) = (j.val-i.val:ℝ)*delta := by ring
  rw [e]
  fin_cases i <;> fin_cases j <;> norm_num at hne
  all_goals
    norm_num
    simp only [neg_mul,one_mul,cos_neg,lowArg,highArg]
    unfold innerRing
    ring

private lemma acrossRing (a b θ : ℝ) (i j : Fin 3) :
    ⟪polar a (i.val*delta),polar b (j.val*delta+θ)⟫ = crossRing 3 a b θ (j-i) := by
  rw [polarDot]
  unfold crossRing
  apply congrArg (fun u : ℝ => a*b+√(1-a^2)*√(1-b^2)*u)
  fin_cases i <;> fin_cases j <;>
    norm_num [delta, Fin.sub_def, Fin.val_add, Fin.val_neg] <;>
    first
    | solve | congr 1 <;> ring
    | rw [← Real.cos_add_two_pi]
      congr 1 <;> ring

private def triangularEntry (a b θ : ℝ) : Fin 7 → Fin 7 → ℝ :=
  let u := innerRing a
  let v := innerRing b
  let c := crossRing 3 a b θ
  ![![0,a,a,a,b,b,b],
    ![0,0,u,u,c 0,c 1,c 2],
    ![0,0,0,u,c 2,c 0,c 1],
    ![0,0,0,0,c 1,c 2,c 0],
    ![0,0,0,0,0,v,v],
    ![0,0,0,0,0,0,v],
    ![0,0,0,0,0,0,0]]

private lemma point0 (a b θ : ℝ) : triangles7 a b θ 0 = north := by
  rfl

private lemma pointLow (a b θ : ℝ) (i : Fin 3) :
    triangles7 a b θ (⟨i.val+1,by omega⟩ : Fin 7) = polar a (i.val*delta) := by
  simp [triangles7,delta,show i.val+1 ≤ 3 by omega]

private lemma pointHigh (a b θ : ℝ) (i : Fin 3) :
    triangles7 a b θ (⟨i.val+4,by omega⟩ : Fin 7) = polar b (i.val*delta+θ) := by
  simp [triangles7,delta,show ¬i.val+4 ≤ 3 by omega]

private lemma entries {a b : ℝ} (ha : |a|<1) (hb : |b|<1) (θ : ℝ)
    (i j : Fin 7) (h : i<j) : ⟪triangles7 a b θ i, triangles7 a b θ j⟫ = triangularEntry a b θ i j := by
  have l0 := pointLow a b θ 0
  have l1 := pointLow a b θ 1
  have l2 := pointLow a b θ 2
  have r0 := pointHigh a b θ 0
  have r1 := pointHigh a b θ 1
  have r2 := pointHigh a b θ 2
  change triangles7 a b θ 1=polar a ((0:Fin 3).val*delta) at l0
  change triangles7 a b θ 2=polar a ((1:Fin 3).val*delta) at l1
  change triangles7 a b θ 3=polar a ((2:Fin 3).val*delta) at l2
  change triangles7 a b θ 4=polar b ((0:Fin 3).val*delta+θ) at r0
  change triangles7 a b θ 5=polar b ((1:Fin 3).val*delta+θ) at r1
  change triangles7 a b θ 6=polar b ((2:Fin 3).val*delta+θ) at r2
  have L (i j : Fin 3) (h : i≠j) :
      ⟪polar a (i.val*delta),polar a (j.val*delta)⟫=innerRing a := by
    simpa only [add_zero] using sameRing ha 0 i j h
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
  · change ⟪triangles7 a b θ 0,triangles7 a b θ 1⟫ = a
    rw [point0,l0,real_inner_comm,inner_north] <;> rfl
  · change ⟪triangles7 a b θ 0,triangles7 a b θ 2⟫ = a
    rw [point0,l1,real_inner_comm,inner_north] <;> rfl
  · change ⟪triangles7 a b θ 0,triangles7 a b θ 3⟫ = a
    rw [point0,l2,real_inner_comm,inner_north] <;> rfl
  · change ⟪triangles7 a b θ 0,triangles7 a b θ 4⟫ = b
    rw [point0,r0,real_inner_comm,inner_north] <;> rfl
  · change ⟪triangles7 a b θ 0,triangles7 a b θ 5⟫ = b
    rw [point0,r1,real_inner_comm,inner_north] <;> rfl
  · change ⟪triangles7 a b θ 0,triangles7 a b θ 6⟫ = b
    rw [point0,r2,real_inner_comm,inner_north] <;> rfl
  · change ⟪triangles7 a b θ 1,triangles7 a b θ 2⟫ = innerRing a
    rw [l0,l1]; exact L 0 1 (by decide)
  · change ⟪triangles7 a b θ 1,triangles7 a b θ 3⟫ = innerRing a
    rw [l0,l2]; exact L 0 2 (by decide)
  · change ⟪triangles7 a b θ 1,triangles7 a b θ 4⟫ = crossRing 3 a b θ 0
    rw [l0,r0]; exact acrossRing a b θ 0 0
  · change ⟪triangles7 a b θ 1,triangles7 a b θ 5⟫ = crossRing 3 a b θ 1
    rw [l0,r1]; exact acrossRing a b θ 0 1
  · change ⟪triangles7 a b θ 1,triangles7 a b θ 6⟫ = crossRing 3 a b θ 2
    rw [l0,r2]; exact acrossRing a b θ 0 2
  · change ⟪triangles7 a b θ 2,triangles7 a b θ 3⟫ = innerRing a
    rw [l1,l2]; exact L 1 2 (by decide)
  · change ⟪triangles7 a b θ 2,triangles7 a b θ 4⟫ = crossRing 3 a b θ 2
    rw [l1,r0]; exact acrossRing a b θ 1 0
  · change ⟪triangles7 a b θ 2,triangles7 a b θ 5⟫ = crossRing 3 a b θ 0
    rw [l1,r1]; exact acrossRing a b θ 1 1
  · change ⟪triangles7 a b θ 2,triangles7 a b θ 6⟫ = crossRing 3 a b θ 1
    rw [l1,r2]; exact acrossRing a b θ 1 2
  · change ⟪triangles7 a b θ 3,triangles7 a b θ 4⟫ = crossRing 3 a b θ 1
    rw [l2,r0]; exact acrossRing a b θ 2 0
  · change ⟪triangles7 a b θ 3,triangles7 a b θ 5⟫ = crossRing 3 a b θ 2
    rw [l2,r1]; exact acrossRing a b θ 2 1
  · change ⟪triangles7 a b θ 3,triangles7 a b θ 6⟫ = crossRing 3 a b θ 0
    rw [l2,r2]; exact acrossRing a b θ 2 2
  · change ⟪triangles7 a b θ 4,triangles7 a b θ 5⟫ = innerRing b
    rw [r0,r1]; exact sameRing hb θ 0 1 (by decide)
  · change ⟪triangles7 a b θ 4,triangles7 a b θ 6⟫ = innerRing b
    rw [r0,r2]; exact sameRing hb θ 0 2 (by decide)
  · change ⟪triangles7 a b θ 5,triangles7 a b θ 6⟫ = innerRing b
    rw [r1,r2]; exact sameRing hb θ 1 2 (by decide)

private lemma triangleEnergy {a b : ℝ} (ha : |a|<1) (hb : |b|<1) (θ : ℝ)
    (f : ℝ → ℝ) :
    Energy (dot f) (triangles7 a b θ) =
      3*(f a+f b+f (innerRing a)+f (innerRing b)+∑ j, f (crossRing 3 a b θ j)) := by
  classical
  simp only [Energy,dot,Finset.sum_filter,Fin.sum_univ_seven,Fin.lt_def]
  norm_num
  simp (disch := decide) only [entries ha hb θ, triangularEntry, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val,Fin.isValue,Fin.sum_univ_three]
  ring

private lemma crossCap {a b θ q : ℝ} (ha : |a|<1) (hb : |b|<1)
    (hc : MaxLt (triangles7 a b θ) q) (j : Fin 3) : crossRing 3 a b θ j < q := by
  fin_cases j
  · have H := hc 1 4 (by decide)
    rwa [entries ha hb θ 1 4 (by decide)] at H
  · have H := hc 1 5 (by decide)
    rwa [entries ha hb θ 1 5 (by decide)] at H
  · have H := hc 1 6 (by decide)
    rwa [entries ha hb θ 1 6 (by decide)] at H

private lemma triangleUnits {a b θ : ℝ} (ha : |a|<1) (hb : |b|<1) :
    UnitPoints (triangles7 a b θ) := by
  intro i
  fin_cases i
  · exact norm_north
  · exact polarUnit ha _
  · exact polarUnit ha _
  · exact polarUnit ha _
  · exact polarUnit hb _
  · exact polarUnit hb _
  · exact polarUnit hb _

private lemma reflectY (x : E) :
    reflection (coordBasis 1) x = xyz (x 0) (-(x 1)) (x 2) := by
  have hin : ⟪x,coordBasis (1:Fin 3)⟫=x 1 := by
    rw [coord_inner]
    change x 0*0+x 1*1+x 2*0=_
    ring
  rw [reflection,hin]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [xyz,coordBasis] <;> ring

private lemma reflectPolar (a x : ℝ) :
    reflection (coordBasis 1) (polar a x) = polar a (-x) := by
  rw [reflectY]
  simp [polar,xyz,cos_neg,sin_neg] <;> ring

private lemma fullPeriod (a x : ℝ) : polar a (x+2*π)=polar a x := by
  rw [polar,polar,Real.cos_add_two_pi,Real.sin_add_two_pi]

private lemma staggerMirror {a b : ℝ}
    (hx : Configuration (triangles7 a b (π/3))) : sevenThree (triangles7 a b (π/3)) := by
  let X := triangles7 a b (π/3)
  let u := coordBasis (1:Fin 3)
  let σ : Equiv.Perm (Fin 7) := Equiv.swap 2 3 * Equiv.swap 4 6
  have hu : ‖u‖=1 := by
    have hsq : ‖u‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,coord_inner]
      change (0:ℝ)*0+1*1+0*0=1
      norm_num
    nlinarith [norm_nonneg u]
  have hl : ∀ i, reflection u (X i)=X (σ i) := by
    have h1 := pointLow a b (π/3) 0
    change X 1 = polar a ((0:Fin 3).val*delta) at h1
    have h2 := pointLow a b (π/3) 1
    change X 2 = polar a ((1:Fin 3).val*delta) at h2
    have h3 := pointLow a b (π/3) 2
    change X 3 = polar a ((2:Fin 3).val*delta) at h3
    have h4 := pointHigh a b (π/3) 0
    change X 4 = polar b ((0:Fin 3).val*delta+(π/3)) at h4
    have h5 := pointHigh a b (π/3) 1
    change X 5 = polar b ((1:Fin 3).val*delta+(π/3)) at h5
    have h6 := pointHigh a b (π/3) 2
    change X 6 = polar b ((2:Fin 3).val*delta+(π/3)) at h6
    intro i
    fin_cases i
    · change reflection u (X 0)=X (σ 0)
      rw [show σ 0 = 0 by decide]
      change reflection (coordBasis 1) north = north
      rw [reflectY]
      simp [north,xyz]
    · change reflection u (X 1)=X (σ 1)
      rw [show σ 1 = 1 by decide,h1,reflectPolar]
      congr 1 <;> norm_num [delta] <;> ring
    · change reflection u (X 2)=X (σ 2)
      rw [show σ 2 = 3 by decide,h2,h3,reflectPolar,←fullPeriod]
      congr 1 <;> norm_num [delta] <;> ring
    · change reflection u (X 3)=X (σ 3)
      rw [show σ 3 = 2 by decide,h3,h2,reflectPolar,←fullPeriod]
      congr 1 <;> norm_num [delta] <;> ring
    · change reflection u (X 4)=X (σ 4)
      rw [show σ 4 = 6 by decide,h4,h6,reflectPolar,←fullPeriod]
      congr 1 <;> norm_num [delta] <;> ring
    · change reflection u (X 5)=X (σ 5)
      rw [show σ 5 = 5 by decide,h5,reflectPolar,←fullPeriod]
      congr 1 <;> norm_num [delta] <;> ring
    · change reflection u (X 6)=X (σ 6)
      rw [show σ 6 = 4 by decide,h6,h4,reflectPolar,←fullPeriod]
      congr 1 <;> norm_num [delta] <;> ring
  have hm : Mirror X u := ⟨hu,preserves_of_labels X (reflection u) σ hl⟩
  refine ⟨u,hm,?_⟩
  rw [mirror_fixed_ncard_eq_height hx hm]
  have he (i : Fin 7) : ⟪X i,u⟫=0 ↔ σ i=i := by
    constructor
    · intro h
      apply hx.1
      change X (σ i)=X i
      rw [← hl i]
      simp [reflection,h]
    · intro h
      have hs := mirrorLabel_height hm (fun j => (hl j).symm) i
      rw [h] at hs
      linarith
  rw [show {i | ⟪X i,u⟫=0} = (↑({0,1,5} : Finset (Fin 7)) : Set (Fin 7)) by
    ext i
    change (⟪X i,u⟫=0) ↔ i ∈ ({0,1,5} : Finset (Fin 7))
    rw [he]
    fin_cases i <;> decide, Set.ncard_coe_finset]
  decide

lemma order_three_competitor (h628 : M628) (h444 : M444) {X : Points 7}
    (hx : Configuration X) (hc : MaxLt X sevenCut)
    (hb : Energy (dot explicitSeven) X ≤ sevenBudget)
    (f : O) (σ : Equiv.Perm (Fin 7)) (hf : f ≠ 1) (hf3 : f^3=1)
    (hσ : ∀ i, f (X i)=X (σ i)) :
    ∃ Y : Points 7, Configuration Y ∧ MaxLt Y sevenCut ∧ sevenThree Y ∧
      Energy (dot explicitSeven) Y ≤ Energy (dot explicitSeven) X := by
  obtain ⟨a,b,θ,ha,h_b,hθ,he⟩ := RingNormal.shape_of_order_three X hx f σ hf hf3 hσ
  have hcap := cap_of_shape he hc
  have henergy := energy_of_shape he explicitSeven
  let Y := triangles7 a b (π/3)
  have hle : Energy (dot explicitSeven) Y ≤ Energy (dot explicitSeven) X := by
    rw [henergy]
    change Energy (dot explicitSeven) (triangles7 a b (π/3)) ≤ _
    rcases hθ.2.eq_or_lt with e|e
    · rw [e]
    · have hcl (j : Fin 3) : crossRing 3 a b θ j < 1 :=
        (crossCap ha h_b hcap j).trans (by norm_num [sevenCut])
      have hh := (h444 3 a b θ explicitSeven (by decide) ha h_b hθ.1 e hcl explicit_spectrum).1
      rw [triangleEnergy ha h_b,triangleEnergy ha h_b]
      linarith only [hh]
  have hy := h628.2 Y (triangleUnits ha h_b) (hle.trans hb)
  exact ⟨Y,hy.1,hy.2,staggerMirror hy.1,hle⟩

end Sphere.Proofs.M629Work
