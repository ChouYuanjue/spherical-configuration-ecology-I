import SphereTasks.Part1B
import SphereTasks.Part7
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M709Work
noncomputable section
variable {X Y : Points 8} {a b c d : ℝ}


private def pm (t : Bool) (x : ℝ) := if t then -x else x
private def pt (p : Bool) (z : ℝ) (s : Bool) :=
  if p then xyz 0 (pm s (rimRadius z)) z else xyz (pm s (rimRadius z)) 0 z

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]


private lemma radius_sq (z : ℝ) (h : z^2 < 1) : rimRadius z^2=1-z^2 :=
  Real.sq_sqrt (sub_nonneg.mpr h.le)

private lemma radius_pos (z : ℝ) (h : z^2 < 1) : 0 < rimRadius z :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

private lemma radius_neg (z : ℝ) : rimRadius (-z) = rimRadius z := by simp [rimRadius]


private def ix : Bool → Bool → Bool → Fin 8
  | false,false,false => 0
  | false,false,true => 1
  | false,true,false => 2
  | false,true,true => 3
  | true,false,false => 4
  | true,false,true => 5
  | true,true,false => 6
  | true,true,true => 7

private def mag (a b c d : ℝ) (p t : Bool) :=
  if p then (if t then d else c) else (if t then b else a)

private lemma indexed (a b c d : ℝ) (p t s : Bool) :
    signedHeights a b c d (ix p t s) = pt p (pm t (mag a b c d p t)) s := by
  cases p <;> cases t <;> cases s <;> rfl

private lemma labels (i : Fin 8) : ∃ p t s, i=ix p t s := by
  fin_cases i
  · exact ⟨false,false,false,rfl⟩
  · exact ⟨false,false,true,rfl⟩
  · exact ⟨false,true,false,rfl⟩
  · exact ⟨false,true,true,rfl⟩
  · exact ⟨true,false,false,rfl⟩
  · exact ⟨true,false,true,rfl⟩
  · exact ⟨true,true,false,rfl⟩
  · exact ⟨true,true,true,rfl⟩

private def tags (w : E) : Bool × Bool × Bool :=
  (decide (w 0=0), decide (w 2<0), decide (w 0+w 1<0))

private lemma tags_pt {a : ℝ} (ha : 0 < a) (he : a < 1) (p t s : Bool) :
    tags (pt p (pm t a) s) = (p,t,s) := by
  have hr := radius_pos a (by nlinarith)
  cases p <;> cases t <;> cases s <;>
    simp [tags,pt,pm,xyz,radius_neg,hr.ne',ha.not_gt,hr.not_gt,hr,ha]

private lemma unit_pt (p s : Bool) {z : ℝ} (hz : z^2 < 1) : ‖pt p z s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,ip]
  cases p <;> cases s <;> simp [pt,pm,xyz] <;> linarith [radius_sq z hz]



private lemma range_mag (h : heightBox a b c d) (p t : Bool) :
    0 < mag a b c d p t ∧ mag a b c d p t < 1 := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  cases p <;> cases t <;> simp [mag, *]

private lemma config (h : heightBox a b c d) : Configuration (signedHeights a b c d) := by
  have ht (p t s : Bool) : tags (signedHeights a b c d (ix p t s)) = (p,t,s) := by
    rw [indexed]
    exact tags_pt (range_mag h p t).1 (range_mag h p t).2 _ _ _
  constructor
  · intro i j e
    obtain ⟨p,t,s,rfl⟩ := labels i
    obtain ⟨p',t',s',rfl⟩ := labels j
    have k := congrArg tags e
    rw [ht,ht] at k
    exact congrArg (fun z => ix z.1 z.2.1 z.2.2) k
  · intro i
    obtain ⟨p,t,s,rfl⟩ := labels i
    rw [indexed]
    apply unit_pt
    obtain ⟨h₁,h₂⟩ := range_mag h p t
    cases t <;> simp only [pm,Bool.false_eq_true,↓reduceIte,neg_sq] <;> nlinarith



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

private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring

private lemma transport (hx : Realizable X) (h : shape X=shape Y) : Realizable Y := by
  obtain ⟨V,hv,⟨hi,hu⟩,hm⟩ := hx
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp h.symm
  have h₁ : Function.Injective Y := by
    intro i j e
    rw [hσ,hσ] at e
    exact σ.injective (hi (Q.injective e))
  have h₂ : UnitPoints Y := by
    intro i
    rw [hσ,Q.norm_map,hu]
  refine ⟨V,hv,⟨h₁,h₂⟩,fun Z hz => le_trans (le_of_eq ?_) (hm Z hz)⟩
  rw [chord_eq V h₂,chord_eq V hu]
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin 8) : ∑ j, kernel V ⟪X (σ i),X (σ j)⟫ =
      ∑ j, kernel V ⟪X (σ i),X j⟫ :=
    Equiv.sum_comp σ (fun j => kernel V ⟪X (σ i),X j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, kernel V ⟪X i,X j⟫)-kernel V ⟪X i,X i⟫)



private lemma max_eq {n : ℕ} {X Y : Points n} {q : ℝ} (e : shape X=shape Y) (h : MaxLe X q) :
    MaxLe Y q := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp e.symm
  intro i j hij
  rw [hσ,hσ,Q.inner_map_map]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with k|k
  · exact h _ _ k
  · rw [real_inner_comm]
    exact h _ _ k

private lemma nearby {a : ℝ} (ha : 0 < a) (hb : a < 1) (A : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), a+t*A ∈ Set.Ioo (0:ℝ) 1 := by
  have hc : ContinuousAt (fun t => a+t*A) (0:ℝ) := by fun_prop
  exact hc.eventually (isOpen_Ioo.mem_nhds (by simpa using And.intro ha hb))

private lemma radial {a : ℝ} (ha : 0 < a) (hb : a < 1) (A : ℝ) :
    DifferentiableAt ℝ (fun t => rimRadius (a+t*A)) 0 := by
  have e : DifferentiableAt ℝ (fun t => 1-(a+t*A)^2) 0 := by fun_prop
  exact e.sqrt (by simp; nlinarith)

private lemma motion (h : heightBox a b c d) (A B C D : ℝ) (i : Fin 8) (j : Fin 3) :
    DifferentiableAt ℝ (fun t =>
      signedHeights (a+t*A) (b+t*B) (c+t*C) (d+t*D) i j) 0 := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  have h₁ := radial ha ha' A
  have h₂ := radial hb hb' B
  have h₃ := radial hc hc' C
  have h₄ := radial hd hd' D
  fin_cases i <;> fin_cases j <;>
    simp [signedHeights,fourHeights,xyz,radius_neg,-neg_add_rev] <;> fun_prop

private lemma compose {V g : ℝ → ℝ} (hv : Admissible V) (hp : 0 < g 0)
    (dg : DifferentiableAt ℝ g 0) : DifferentiableAt ℝ (fun t => V (g t)) 0 := by
  have hx : DifferentiableAt ℝ V (g 0) := (hv.2 0 _ hp).1
  exact hx.comp 0 dg

private lemma along {V : ℝ → ℝ} (hv : Admissible V) {γ : ℝ → Points 8}
    (hm : MaxLe (γ 0) (2/5)) (dr : ∀ i j, DifferentiableAt ℝ (fun t => γ t i j) 0) :
    DifferentiableAt ℝ (fun t => Energy (dot (kernel V)) (γ t)) 0 := by
  have dh (i j : Fin 8) : DifferentiableAt ℝ (fun t => ⟪γ t i,γ t j⟫) 0 := by
    simp_rw [ip]
    exact (((dr i 0).mul (dr j 0)).add ((dr i 1).mul (dr j 1))).add ((dr i 2).mul (dr j 2))
  have dv (i j : Fin 8) (hij : i < j) :
      DifferentiableAt ℝ (fun t => kernel V ⟪γ t i,γ t j⟫) 0 := by
    have hp : 0 < 2-2*⟪γ 0 i,γ 0 j⟫ := by linarith [hm i j hij]
    have e : DifferentiableAt ℝ (fun t => 2-2*⟪γ t i,γ t j⟫) 0 :=
      ((dh i j).const_mul (2:ℝ)).const_sub (2:ℝ)
    exact compose (g:=fun t => 2-2*⟪γ t i,γ t j⟫) hv hp e
  unfold Energy dot
  apply DifferentiableAt.fun_sum
  intro i _
  exact DifferentiableAt.fun_sum fun j hj => dv i j (Finset.mem_filter.mp hj).2

private lemma stationary (h : heightBox a b c d) (hr : Realizable (signedHeights a b c d))
    (hm : MaxLe (signedHeights a b c d) (2/5)) :
    ∃ f, Spectrum f ∧ fourStationary f a b c d := by
  obtain ⟨V,hv,hu,hmin⟩ := hr
  refine ⟨kernel V,⟨V,hv,0,fun t _ => (add_zero _).symm⟩,?_⟩
  intro A B C D
  let γ := fun t => signedHeights (a+t*A) (b+t*B) (c+t*C) (d+t*D)
  have h₀ : γ 0=signedHeights a b c d := by simp [γ]
  let g := fun t => Energy (dot (kernel V)) (γ t)
  have dg : DifferentiableAt ℝ g 0 :=
    along (γ:=γ) hv (by rw [h₀];exact hm) (motion h A B C D)
  have hl : IsLocalMin g 0 := by
    obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
    filter_upwards [nearby ha ha' A,nearby hb hb' B,nearby hc hc' C,nearby hd hd' D]
      with t h₁ h₂ h₃ h₄
    have hc' : Configuration (γ t) :=
      config ⟨h₁.1,h₂.1,h₃.1,h₄.1,h₁.2,h₂.2,h₃.2,h₄.2⟩
    unfold g
    rw [h₀,←chord_eq V hu.2,←chord_eq V hc'.2]
    exact hmin _ hc'
  exact dg.hasDerivAt.congr_deriv hl.deriv_eq_zero

private lemma lift (Q : O) (hy : ∀ i, Q (X i)=Y i) (g : E → E)
    (hg : g ∈ FullGroup X) :
    ∃ G ∈ FullGroup Y, ∀ w : E, G (Q w) = Q (g w) := by
  obtain ⟨⟨U,rfl⟩,h⟩ := hg
  let T := (Q.symm.trans U).trans Q
  have eq (w : E) : T (Q w) = Q (U w) := by simp [T]
  have e : Set.range Y = Q '' Set.range X := by
    rw [←Set.range_comp]
    exact congrArg Set.range (funext fun i => (hy i).symm)
  refine ⟨T,⟨⟨T,rfl⟩,?_⟩,eq⟩
  unfold Preserves
  rw [e,Set.image_image]
  simp_rw [eq]
  rw [←Set.image_image]
  exact congrArg (Set.image Q) h

private def rot : E →ₗ[ℝ] E where
  toFun x := xyz (-x 1) (x 0) (-x 2)
  map_add' x y := by apply PiLp.ext;intro i;fin_cases i <;> simp [xyz,add_comm]
  map_smul' r x := by apply PiLp.ext;intro i;fin_cases i <;> simp [xyz]

private def extra : O :=
  let T : E →ₗᵢ[ℝ] E := ⟨rot,fun w => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
    simp [rot,xyz,add_comm]⟩
  T.toLinearIsometryEquiv rfl

private lemma invol {g : E → E} (hg : g ∈ C2v) (x : E) : g (g x)=x := by
  obtain ⟨j,s,hs,rfl⟩ := hg
  apply PiLp.ext
  intro i
  fin_cases j <;> rcases hs with rfl|rfl <;> fin_cases i <;> simp [turn,xyz]

private lemma exclude (ht : HasType X C2v [2,2,2,2]) (he : shape X=shape Y)
    (hp : Preserves Y (turn (π/2) 1 (-1))) : False := by
  obtain ⟨⟨P,hP⟩,_⟩ := ht
  obtain ⟨R,σ,hσ⟩ := (shape_eq_iff X Y).mp he
  let Q := R.trans P
  let Z : Points 8 := fun i => Q (Y i)
  have eq : Set.range (fun i => P (X i)) = Set.range Z := by
    have hh : (fun i => P (X i)) = Z ∘ σ := by funext i;rw [hσ];rfl
    rw [hh,Function.Surjective.range_comp σ.surjective]
  have hg : FullGroup Z=C2v := by
    unfold FullGroup Preserves at hP ⊢
    rwa [eq] at hP
  have em : (extra : E → E) = turn (π/2) 1 (-1) := by
    funext x
    change xyz (-x 1) (x 0) (-x 2) = _
    simp [turn]
  have hc : (extra : E → E) ∈ FullGroup Y := ⟨⟨extra,rfl⟩,by rwa [em]⟩
  obtain ⟨G,hG,e⟩ := lift Q (show ∀ i, Q (Y i)=Z i from fun _ => rfl) extra hc
  rw [hg] at hG
  let u := xyz 1 0 0
  have h := invol hG (Q u)
  rw [e,e] at h
  have ee := congrArg (fun v : E => v 0) (Q.injective h)
  change (-1:ℝ) = 1 at ee
  norm_num at ee

end
end M709Work
open M709Work

theorem verifiedM709 (hM704 : M704) (hM708 : M708) (hM126 : M126) : M709 := by
  intro X hx ht
  obtain ⟨hm,a,b,c,d,hbox,_,_,_,he⟩ := hM704 X hx ht
  have hl : MaxLe (signedHeights a b c d) (2/5) :=
    max_eq he (fun i j h => (hm i j h).le)
  obtain ⟨f,hf,hs⟩ := stationary hbox (transport hx he) hl
  exact exclude ht he (hM708 f a b c d hf hbox hl hs).2.2

end Sphere.Proofs
