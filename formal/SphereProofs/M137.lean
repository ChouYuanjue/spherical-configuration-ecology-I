import SphereTasks.Part1B
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped RealInnerProductSpace

namespace M137
open Filter Topology
open scoped RealInnerProductSpace

/-- Separate the simultaneous descent cone from the image of the tangent space. -/
private theorem alternative {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (I : ι → Prop) (D : V →ₗ[ℝ] (ι → ℝ))
    (hd : ¬ ∃ v, ∀ i, I i → D v i < 0) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i ∧ (0 < c i → I i)) ∧
    ∑ i, c i = 1 ∧ ∀ v, ∑ i, c i * D v i = 0 := by
  classical
  let A := {x : ι → ℝ | ∀ i, I i → x i < 0}
  have hc : Convex ℝ A := by
    intro x hx y hy a b ha hb h i hi
    simpa using (convex_Iio (0:ℝ)) (hx i hi) (hy i hi) ha hb h
  have ho : IsOpen A := by
    change IsOpen {x : ι → ℝ | ∀ i, I i → x i < 0}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply i) continuous_const
  have hj : Disjoint A (D.range : Set (ι → ℝ)) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨v,rfl⟩
    exact hd ⟨v,hx⟩
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_open hc ho D.range.convex hj
  have h0 : b ≤ 0 := by simpa using hb 0 D.range.zero_mem
  have hz (v : V) : f (D v) = 0 := by
    by_contra h
    have h' := hb _ (D.range.smul_mem ((b-1)/f (D v)) (LinearMap.mem_range_self D v))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at h'
    linarith
  let e := fun i : ι => (Pi.single i 1 : ι → ℝ)
  have rep (x : ι → ℝ) : ∑ i, f (e i) * x i = f x := by
    have he : ∑ i, x i • e i = x := by
      funext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    conv_rhs => rw [← he,map_sum]
    simp [mul_comm]
  let t := fun _ : ι => (1:ℝ)
  have ht : 0 < f t := by
    have h := hf (-t) (by intro i _; simp [t])
    rw [map_neg] at h
    linarith
  have hn (i : ι) (a : ℝ) (ha : I i → a ≤ 0) : a*f (e i) < f t := by
    have h : a • e i - t ∈ A := by
      intro j hj
      by_cases hij : j = i
      · subst j
        simp [e,t]
        linarith [ha hj]
      · simp [e,t,hij]
    have h' := hf _ h
    rw [map_sub,map_smul,smul_eq_mul] at h'
    linarith
  refine ⟨fun i => f (e i) / f t,?_,?_,?_⟩
  · intro i
    have he : 0 ≤ f (e i) := by
      by_contra! h
      have g := hn i (f t / f (e i)) (fun _ => (div_neg_of_pos_of_neg ht h).le)
      rw [div_mul_cancel₀ _ h.ne] at g
      exact lt_irrefl _ g
    refine ⟨div_nonneg he ht.le,?_⟩
    intro hp
    by_contra hni
    have hi : f (e i) ≠ 0 := fun h => by simp [h] at hp
    have g := hn i (f t / f (e i)) (fun h => (hni h).elim)
    rw [div_mul_cancel₀ _ hi] at g
    exact lt_irrefl _ g
  · rw [← Finset.sum_div]
    have h := rep t
    simp only [t,mul_one] at h
    exact (congrArg (· / f t) h).trans (div_self ht.ne')
  · intro v
    simp only [div_mul_eq_mul_div,← Finset.sum_div,rep,hz,zero_div]

variable {n : ℕ}
noncomputable section
private def cross (x y : E) : E :=
  xyz (x 1 * y 2 - x 2 * y 1) (x 2 * y 0 - x 0 * y 2) (x 0 * y 1 - x 1 * y 0)
private theorem cross_self (x : E) : cross x x = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [cross,xyz,mul_comm]
private theorem continuous_cross : Continuous (fun p : E × E => cross p.1 p.2) := by
  unfold cross xyz
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi_iff.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

private def ratio (x y : E) := ‖cross x y‖^2 / ‖x-y‖^2
private def step (x y : E) (r : ℝ) :=
  (1+r^2*ratio x y)⁻¹ • (cross x y - (r*ratio x y) • (x-y))

/-- A rational rotation of a pair about its sum. It keeps the sum fixed,
    and its initial velocity is the pair generator. -/
private theorem step_unit {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (r : ℝ) : ‖x+r • step x y r‖ = 1 ∧ ‖y-r • step x y r‖ = 1 := by
  let z := r • step x y r
  let d := x-y
  let w := cross x y
  let k := ratio x y
  have hk : 0 ≤ k := by unfold k ratio; positivity
  have hk' : k * ⟪d,d⟫ = ⟪w,w⟫ := by
    by_cases h : x = y
    · subst y
      simp [d,w,cross_self]
    · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  have hwx : ⟪w,x⟫ = 0 := by simp [w,cross,xyz,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  have hwy : ⟪w,y⟫ = 0 := by simp [w,cross,xyz,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  have hw : ⟪w,d⟫ = 0 := by rw [show d = x-y from rfl,inner_sub_right,hwx,hwy,sub_self]
  have hden : 1+r^2*k ≠ 0 := by positivity
  have hz : (1+r^2*k) • z = r • w - (r^2*k) • d := by
    change (1+r^2*k) • (r • ((1+r^2*k)⁻¹ • (w - (r*k) • d))) = _
    rw [smul_comm (1+r^2*k),smul_inv_smul₀ hden,smul_sub,smul_smul,pow_two]
    rw [mul_assoc]
  have hp : ⟪z,z+d⟫ = 0 := by
    have h : (1+r^2*k) • (z+d) = r • w + d := by
      rw [smul_add,hz,add_smul,one_smul]
      abel
    apply mul_left_cancel₀ hden
    apply mul_left_cancel₀ hden
    rw [mul_zero,mul_zero,← real_inner_smul_left,← real_inner_smul_right,hz,h]
    simp only [inner_add_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm w d,hw,← hk']
    ring
  have hs : ⟪z,x+y⟫ = 0 := by
    apply mul_left_cancel₀ hden
    rw [mul_zero,← real_inner_smul_left,hz]
    simp only [d,inner_sub_left,inner_add_right,real_inner_smul_left,hwx,hwy,
      real_inner_self_eq_norm_sq,hx,hy,real_inner_comm y x]
    ring
  rw [inner_add_right,show d = x-y from rfl,inner_sub_right] at hp
  rw [inner_add_right] at hs
  constructor
  · change ‖x+z‖ = 1
    have he : ‖x+z‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
        real_inner_self_eq_norm_sq,hx,real_inner_comm z x]
      linarith
    nlinarith [norm_nonneg (x+z)]
  · change ‖y-z‖ = 1
    have he : ‖y-z‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_self_eq_norm_sq,hy,real_inner_comm z y]
      linarith
    nlinarith [norm_nonneg (y-z)]

private theorem has_step {x y : ℝ → E} (hx : ContinuousAt x 0) (hy : ContinuousAt y 0)
    (hne : x 0 ≠ y 0) (a : ℝ) :
    HasDerivAt (fun t => (a*t) • step (x t) (y t) (a*t)) (a • cross (x 0) (y 0)) 0 := by
  have hw := continuous_cross.continuousAt.comp (hx.prodMk_nhds hy)
  change ContinuousAt (fun t => cross (x t) (y t)) 0 at hw
  have hk : ContinuousAt (fun t => ratio (x t) (y t)) 0 :=
    (hw.norm.pow 2).div ((hx.sub hy).norm.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  have hr : ContinuousAt (fun t : ℝ => a*t) 0 := continuousAt_const.mul continuousAt_id
  have hs : ContinuousAt (fun t => step (x t) (y t) (a*t)) 0 := by
    exact (((continuousAt_const (y := (1:ℝ))).add ((hr.pow 2).mul hk)).inv₀ (by simp)).smul
      (hw.sub ((hr.mul hk).smul (hx.sub hy)))
  have ht := (continuousAt_const (y:=a) |>.smul hs).continuousWithinAt (s:={0}ᶜ)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  change Tendsto (fun t => a • step (x t) (y t) (a*t)) (𝓝[≠] 0)
    (𝓝 (a • step (x 0) (y 0) (a*0))) at ht
  simp only [mul_zero,show ∀ x y, step x y 0 = cross x y by
    intro x y; simp [step]] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne' : t ≠ 0 := ht
  simp [smul_smul, ← mul_assoc,inv_mul_cancel₀ hne',mul_comm a t]

private def PathAt (X v : Points n) (Y : ℝ → Points n) : Prop :=
  Y 0 = X ∧ (∀ i, HasDerivAt (fun t => Y t i) (v i) 0) ∧
    ∀ t, UnitPoints (Y t) ∧ Centered (Y t)

private def Generates (X v : Points n) : Prop :=
  ∀ a : ℝ, ∀ u Y, PathAt X u Y → ∃ Z, PathAt X (u + a • v) Z

private theorem pair_gen {X : Points n} (hx : Configuration X) (i j : Fin n) :
    Generates X (pairVelocity X i j) := by
  intro a u Y hy
  by_cases he : i = j
  · subst j
    have hself : pairVelocity X i i = 0 := by
      funext l
      change (if i = l then cross (X i) (X i) else if i = l then -cross (X i) (X i) else 0) = 0
      simp [cross_self]
    exact ⟨Y,by simpa only [hself,smul_zero,add_zero] using hy⟩
  let z := fun t => (a*t) • step (Y t i) (Y t j) (a*t)
  have hz : HasDerivAt z (a • cross (X i) (X j)) 0 := by
    rw [← hy.1]
    exact has_step (hy.2.1 i).continuousAt (hy.2.1 j).continuousAt
      (by rw [hy.1]; exact hx.1.ne he) a
  let Z := fun t l => Y t l + (if i = l then z t else 0) - (if j = l then z t else 0)
  refine ⟨Z,?_,?_,?_⟩
  · funext l
    simp [Z,z,hy.1]
  · intro l
    by_cases hil : i = l
    · subst l
      simpa [Z,pairVelocity,cross,Ne.symm he] using
        (hy.2.1 i).fun_add hz
    by_cases hjl : j = l
    · subst l
      simpa [Z,pairVelocity,he,cross,sub_eq_add_neg] using (hy.2.1 j).fun_sub hz
    simpa [Z,pairVelocity,hil,hjl] using hy.2.1 l
  · intro t
    obtain ⟨hunit,hcen⟩ := hy.2.2 t
    obtain ⟨hi,hj⟩ := step_unit (hunit i) (hunit j) (a*t)
    constructor
    · intro l
      by_cases hil : i = l
      · subst l; simpa [Z,z,Ne.symm he] using hi
      by_cases hjl : j = l
      · subst l; simpa [Z,z,he] using hj
      simpa [Z,hil,hjl] using hunit l
    · unfold Centered at *
      simp [Z,Finset.sum_sub_distrib,Finset.sum_add_distrib,hcen]

private theorem tangent_path (hM136 : M136) {X v : Points n}
    (hx : Configuration X) (hr : FullRank X) (hc : Centered X)
    (ht : Tangent X v) (hv : Centered v) : ∃ Y, PathAt X v Y := by
  have hm := (hM136 n X hx hr hc v).mp ⟨ht,hv⟩
  have hg : Generates X v := by
    clear ht hv
    induction hm using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨p,rfl⟩ := hx'
      exact pair_gen hx p.1 p.2
    | zero => exact fun _ _ Y hy => ⟨Y,by simpa using hy⟩
    | add x y _ _ ih ik =>
      intro a u Y hy
      obtain ⟨Z,hz⟩ := ih a u Y hy
      simpa [smul_add,add_assoc] using ik a _ Z hz
    | smul r x _ ih =>
      intro a u Y hy
      simpa [mul_smul] using ih (a*r) u Y hy
  have h0 : PathAt X 0 (fun _ => X) :=
    ⟨rfl,fun i => hasDerivAt_const _ _,fun _ => ⟨hx.2,hc⟩⟩
  simpa using hg 1 0 _ h0


private theorem along_edge {X v : Points n} {Y : ℝ → Points n} (h : PathAt X v Y)
    (i j : Fin n) : HasDerivAt (fun t => ⟪Y t i,Y t j⟫) (edgeD X v i j) 0 := by
  simpa only [h.1,edgeD,add_comm] using HasDerivAt.inner ℝ (h.2.1 i) (h.2.1 j)

private theorem along_moment {X v : Points n} {Y : ℝ → Points n} (h : PathAt X v Y) :
    HasDerivAt (fun t => moment (Y t) 2) (firstVar (fun u => u^2) X v) 0 := by
  let a := fun (i j : Fin n) (t : ℝ) => ⟪Y t i,Y t j⟫^2
  let b := fun (i j : Fin n) => deriv (fun u : ℝ => u^2) ⟪X i,X j⟫ * edgeD X v i j
  have hd (i j : Fin n) : HasDerivAt (a i j) (b i j) 0 := by
    have h2 := (hasDerivAt_pow 2 ⟪X i,X j⟫).deriv
    unfold a b
    rw [h2]
    simpa only [h.1] using (along_edge h i j).fun_pow 2
  let s := fun i : Fin n => Finset.univ.filter (i < ·)
  have hh (i : Fin n) : HasDerivAt (fun t => ∑ j ∈ s i, a i j t) (∑ j ∈ s i,b i j) 0 :=
    HasDerivAt.fun_sum (u := s i) (A:=a i) (A':=b i) (fun j _ => hd i j)
  exact HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i t => ∑ j ∈ s i,a i j t)
    (A':=fun i => ∑ j ∈ s i,b i j) (fun i _ => hh i)

private theorem descent {f : ℝ → ℝ} {b : ℝ} (h : HasDerivAt f b 0) (hb : b < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f 0 := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (gt_mem_nhds hb),
    self_mem_nhdsWithin] with t ht hpos
  have hpos' : 0 < t := hpos
  change t⁻¹ • (f (0+t) - f 0) < 0 at ht
  rw [smul_eq_mul,zero_add] at ht
  by_contra! hf
  exact ht.not_ge (mul_nonneg (inv_pos.mpr hpos').le (sub_nonneg.mpr hf))

private def dirs (X : Points n) : Submodule ℝ (Points n) where
  carrier := {v | Tangent X v ∧ Centered v}
  zero_mem' := by simp [Tangent,Centered]
  add_mem' := by
    intro u v hu hv
    refine ⟨fun i => ?_,?_⟩
    · simp [inner_add_right,hu.1 i,hv.1 i]
    · simp [Centered,Finset.sum_add_distrib,show ∑ i,u i = 0 from hu.2,
        show ∑ i,v i = 0 from hv.2]
  smul_mem' := by
    intro a v hv
    refine ⟨fun i => ?_,?_⟩
    · simp [real_inner_smul_right,hv.1 i]
    · simp [Centered,← Finset.smul_sum,show ∑ i,v i = 0 from hv.2]

private def edgeL (X : Points n) (i j : Fin n) : Points n →ₗ[ℝ] ℝ where
  toFun v := edgeD X v i j
  map_add' v w := by simp [edgeD,inner_add_left,inner_add_right]; ring
  map_smul' a v := by simp [edgeD,real_inner_smul_left,real_inner_smul_right]; ring

private abbrev Index (n : ℕ) := Option (Fin n × Fin n)
private def active (X : Points n) (q : ℝ) : Index n → Prop
  | none => True
  | some (i,j) => i < j ∧ ⟪X i,X j⟫ = q

private def col (X : Points n) : Index n → Points n →ₗ[ℝ] ℝ
  | none => ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      (deriv (fun t : ℝ => t^2) ⟪X i,X j⟫) • edgeL X i j
  | some (i,j) => edgeL X i j

private theorem col_none (X v : Points n) : col X none v = firstVar (fun t => t^2) X v := by
  simp [col,LinearMap.sum_apply,firstVar,edgeL]

end

end M137

theorem verifiedM137 (hM136 : M136) : M137 := by
  intro n X q hx hr hc hq hmin
  let D : M137.dirs X →ₗ[ℝ] (M137.Index n → ℝ) :=
    LinearMap.pi (fun i => (M137.col X i).domRestrict (M137.dirs X))
  have hd : ¬ ∃ v, ∀ i, M137.active X q i → D v i < 0 := by
    rintro ⟨v,hv⟩
    obtain ⟨Y,hy⟩ := M137.tangent_path hM136 hx hr hc v.property.1 v.property.2
    have hm : M137.col X none v.val < 0 := hv none trivial
    rw [M137.col_none] at hm
    have hlt := M137.descent (M137.along_moment hy) hm
    have hinj : ∀ᶠ t in 𝓝 (0:ℝ), Function.Injective (Y t) := by
      suffices ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, i ≠ j → Y t i ≠ Y t j from
        this.mono fun t h i j h' => Classical.byContradiction fun hn => h i j hn h'
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases he : i = j
      · exact Eventually.of_forall fun _ h => (h he).elim
      have hn : Y 0 i - Y 0 j ≠ 0 := by rw [hy.1]; exact sub_ne_zero.mpr (hx.1.ne he)
      have ht := ((hy.2.1 i).continuousAt.sub (hy.2.1 j).continuousAt).eventually
        (eventually_ne_nhds hn)
      exact ht.mono fun _ h _ => sub_ne_zero.mp h
    have hcap : ∀ᶠ t in 𝓝[>] (0:ℝ), MaxLe (Y t) q := by
      unfold MaxLe
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i < j
      · rcases (hq i j hij).eq_or_lt with he|hl
        · have hd' : edgeD X v.val i j < 0 := hv (some (i,j)) ⟨hij,he⟩
          have hle := M137.descent (M137.along_edge hy i j) hd'
          simp only [hy.1,he] at hle
          exact hle.mono fun _ h _ => h.le
        · have hl' : ⟪Y 0 i,Y 0 j⟫ < q := by rwa [hy.1]
          have ht := (M137.along_edge hy i j).continuousAt.eventually (gt_mem_nhds hl')
          exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => le_of_lt h
      · exact Eventually.of_forall fun _ h => (hij h).elim
    obtain ⟨t,hlt',hi,hc'⟩ :=
      (hlt.and ((hinj.filter_mono nhdsWithin_le_nhds).and hcap)).exists
    rw [hy.1] at hlt'
    exact hlt'.not_ge (hmin (Y t) ⟨hi,(hy.2.2 t).1⟩ (hy.2.2 t).2 hc')
  obtain ⟨c,hc',hs,hz⟩ := M137.alternative (M137.active X q) D hd
  refine ⟨c none,Matrix.of fun i j => c (some (i,j)),(hc' none).1,
    fun i j => hc' (some (i,j)),?_,?_⟩
  · rw [Fintype.sum_option,Fintype.sum_prod_type] at hs
    exact hs
  · intro v ht hv
    have hd' := hz ⟨v,ht,hv⟩
    rw [Fintype.sum_option,Fintype.sum_prod_type] at hd'
    rw [← M137.col_none]
    exact hd'

end Sphere.Proofs
