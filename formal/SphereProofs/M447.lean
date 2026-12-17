import SphereTasks.Part1A
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M447Work
noncomputable section
variable {n : ℕ} {X Y : Points n} {h : ℝ}

private lemma identify (h : ℝ) : antiprism h = squarePair h (Real.pi/4) := by
  funext i
  unfold antiprism squarePair
  split_ifs with hi
  · rfl
  · rw [Nat.cast_sub (le_of_not_gt hi),Nat.cast_ofNat]

private lemma polar_dot (h a b : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ⟪polar (Real.sqrt h) a, polar (-Real.sqrt h) b⟫ = (1-h)*Real.cos (a-b)-h := by
  have e (x y z p q r : ℝ) : ⟪xyz x y z,xyz p q r⟫ = x*p + y*q + z*r := by
    simp only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial]
    change p*x + q*y + r*z = _
    ring
  rw [polar,polar,e,neg_sq,Real.sq_sqrt h0.le,Real.cos_sub]
  have ht := Real.sq_sqrt (sub_nonneg.mpr h1.le)
  have hs := Real.sq_sqrt h0.le
  linear_combination (Real.cos a*Real.cos b+Real.sin a*Real.sin b)*ht - hs

/-- Doubling any cross-layer angle gives an odd multiple of π/2. -/
private lemma cross (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (hl : sqMin < h) :
    crossBelow h (Real.pi/4) := by
  intro i j hi hj
  let a := (i.val : ℝ) * (Real.pi/2)
  let b := ((j.val : ℝ)-4) * (Real.pi/2) + Real.pi/4
  have hcos : Real.cos (2*(a-b)) = 0 := by
    let k : ℤ := (i.val : ℤ) - j.val + 4
    have e : 2*(a-b) = k*Real.pi-Real.pi/2 := by
      dsimp [a,b,k]
      push_cast
      ring
    rw [e, Real.cos_int_mul_pi_sub, Real.cos_pi_div_two, mul_zero]
  rw [Real.cos_two_mul] at hcos
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr := Real.sqrt_nonneg 2
  have bound : Real.cos (a-b) ≤ Real.sqrt 2 / 2 := by
    nlinarith
  unfold dGram squarePair
  rw [ite_eq_left hi,ite_eq_right (not_lt.mpr hj)]
  change ⟪polar (Real.sqrt h) a,polar (-Real.sqrt h) b⟫ < h
  rw [polar_dot h a b h0 h1]
  rw [sqMin,div_lt_iff₀ (by positivity)] at hl
  have ht := mul_lt_mul_of_pos_right hl (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  have hm := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr h1.le)
  linarith only [ht,hm,congrArg (fun t : ℝ => h*t) hs]

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

/- The eight vertices in azimuth order. Incrementing the natural
   index by one simultaneously advances by π/4 and exchanges levels. -/
private def α (j : ℕ) := j*(π/4)
private def vert (h : ℝ) (j : ℕ) : E :=
  xyz (√(1-h)*cos (α j)) (√(1-h)*sin (α j)) ((-1)^j*√h)

private lemma even (hh : 0 ≤ h) (j : Fin 4) :
    antiprism h (Fin.castAdd 4 j)=vert h (2*j.val) := by
  have e : α (2*j.val) = j.val*(π/2) := by unfold α;push_cast;ring
  have h₁ : (-1:ℝ)^(2*j.val)=1 := by rw [pow_mul];norm_num
  rw [antiprism,Fin.val_castAdd,ite_eq_left j.isLt,vert,e,h₁,one_mul,polar,Real.sq_sqrt hh]

private lemma odd (hh : 0 ≤ h) (j : Fin 4) :
    antiprism h (Fin.natAdd 4 j)=vert h (2*j.val+1) := by
  have e : α (2*j.val+1) = j.val*(π/2)+π/4 := by unfold α;push_cast;ring
  have h₁ : (-1:ℝ)^(2*j.val+1) = -1 := by rw [pow_succ,pow_mul];norm_num
  rw [antiprism,ite_eq_right (show ¬ (Fin.natAdd 4 j).val < 4 by simp),
    vert,e,h₁,neg_one_mul,polar,neg_sq,Real.sq_sqrt hh]
  simp

private lemma obtain_index (hh : 0 ≤ h) {x : E} (hx : x ∈ Set.range (antiprism h)) :
    ∃ j : Fin 8, x=vert h j.val := by
  obtain ⟨i,rfl⟩ := hx
  by_cases he : i.val<4
  · let j : Fin 4 := ⟨i.val,he⟩
    exact ⟨⟨2*j.val,by omega⟩,even hh j⟩
  · let j : Fin 4 := ⟨i.val-4,by omega⟩
    have hi : i=Fin.natAdd 4 j := Fin.ext (by simp [j];omega)
    exact ⟨⟨2*j.val+1,by omega⟩,(congrArg (antiprism h) hi).trans (odd hh j)⟩

private lemma periodic (h : ℝ) (j : ℕ) : vert h (j+8)=vert h j := by
  have e : α (j+8)=α j+2*π := by unfold α;push_cast;ring
  norm_num [vert,e,pow_add]

private lemma mem (hh : 0 ≤ h) (j : ℕ) : vert h j ∈ Set.range (antiprism h) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hu : j < 8
    · let i : Fin 4 := ⟨j/2,by omega⟩
      rcases show j=2*i.val ∨ j=2*i.val+1 by simp only [i];omega with e|e
      · exact ⟨Fin.castAdd 4 i,(even hh i).trans (congrArg (vert h) e.symm)⟩
      · exact ⟨Fin.natAdd 4 i,(odd hh i).trans (congrArg (vert h) e.symm)⟩
    · have e : j-8+8=j := by omega
      have he : vert h j=vert h (j-8) := (congrArg (vert h) e.symm).trans (periodic h (j-8))
      rw [he];exact ih _ (by omega)

private def gen (j : ℕ) (s : ℝ) := turn (α j) s ((-1)^j)

private lemma advance (j k : ℕ) (h : ℝ) :
    gen j 1 (vert h k)=vert h (j+k) := by
  have he : α (j+k)=α j+α k := by unfold α;push_cast;ring
  rw [gen,turn,vert,vert,he,cos_add,sin_add,pow_add]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [xyz] <;> ring

private lemma mirror (j : ℕ) (hj : j ≤ 8) (h : ℝ) :
    turn 0 (-1) 1 (vert h j) = vert h (8-j) := by
  have e : α (8-j) = 2*π-α j := by unfold α;rw [Nat.cast_sub hj];push_cast;ring
  have hs : (-1:ℝ)^(8-j) = (-1)^j := by
    apply mul_right_cancel₀ (show (-1:ℝ)^j ≠ 0 by simp)
    rw [←pow_add,Nat.sub_add_cancel hj,←sq,←pow_mul,(show j*2=2*j by ring),pow_mul]
    norm_num
  rw [turn,vert,vert,e,hs]
  simp [xyz,cos_sub,sin_sub]

private lemma reflected (j : ℕ) (x : E) :
    gen j (-1) x=gen j 1 (turn 0 (-1) 1 x) := by
  simp [gen,turn,xyz]

private def linear (a s b : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s b
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring

private lemma turnO {s b : ℝ} (a : ℝ) (hs : Sign s) (hb : b^2=1) :
    ∃ U : O, (U : E → E)=turn a s b := by
  have l (x : E) : ‖linear a s b x‖=‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
    change (cos a*x 0-sin a*(s*x 1))*(cos a*x 0-sin a*(s*x 1))+
      (sin a*x 0+cos a*(s*x 1))*(sin a*x 0+cos a*(s*x 1))+b*x 2*(b*x 2)=_
    rcases hs with rfl|rfl <;>
      linear_combination (x 0^2+x 1^2)*(Real.cos_sq_add_sin_sq a) + (x 2^2)*hb
  let L : E →ₗᵢ[ℝ] E := ⟨linear a s b,l⟩
  exact ⟨L.toLinearIsometryEquiv rfl,rfl⟩

private lemma member (hh : 0 ≤ h) (j : ℕ) {s : ℝ} (hs : Sign s) :
    gen j s ∈ FullGroup (antiprism h) := by
  obtain ⟨U,he⟩ := turnO (α j) hs (show ((-1:ℝ)^j)^2=1 by
    rw [←pow_mul,mul_comm,pow_mul];norm_num)
  have eu : (U : E → E) = gen j s := he
  refine ⟨⟨U,eu⟩,?_⟩
  unfold Preserves
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,rfl⟩ := obtain_index hh hx
    rcases hs with rfl|rfl
    · rw [advance]
      exact mem hh _
    · rw [reflected,mirror _ k.isLt.le,advance]
      exact mem hh _
  · rw [←eu,Set.ncard_image_of_injective _ U.injective]
  · exact Set.finite_range _

private lemma p₀ (hh : 0 ≤ h) : antiprism h 0 = xyz (√(1-h)) 0 (√h) := by
  simp [antiprism,polar,Real.sq_sqrt hh]
private lemma p₁ (hh : 0 ≤ h) : antiprism h 1 = xyz 0 (√(1-h)) (√h) := by
  simp [antiprism,polar,Real.sq_sqrt hh]
private lemma p₂ (hh : 0 ≤ h) : antiprism h 2 = xyz (-√(1-h)) 0 (√h) := by
  change polar (√h) ((2:ℝ)*(π/2)) = _
  rw [show 2*(π/2)=π by ring]
  simp [polar,Real.sq_sqrt hh]
private lemma p₃ (hh : 0 ≤ h) : antiprism h 3 = xyz 0 (-√(1-h)) (√h) := by
  change polar (√h) ((3:ℝ)*(π/2)) = _
  rw [show 3*(π/2)=π+π/2 by ring]
  simp [polar,cos_add,sin_add,Real.sq_sqrt hh]

private lemma rotate_choice (hh : 0 ≤ h) (j : ℕ) :
    gen j 1 (antiprism h 0)=vert h j ∧
      gen j (-1) (antiprism h 0)=vert h j ∧
      gen j 1 (antiprism h 3)=gen j (-1) (antiprism h 1) := by
  have e : antiprism h 0=vert h 0 := even hh 0
  constructor
  · rw [e,advance,Nat.add_zero]
  · constructor
    · rw [reflected,p₀ hh]
      have hf (x z : ℝ) : turn 0 (-1) 1 (xyz x 0 z) = xyz x 0 z := by simp [turn,xyz]
      rw [hf,←p₀ hh,e,advance,Nat.add_zero]
    · rw [reflected,p₁ hh,p₃ hh]
      simp [turn,xyz]

private lemma neighbours (hp : 0<h) (hu : h<1) (hl : sqMin < h) :
    let X := antiprism h
    (⟪X 0,X 1⟫=h ∧ ⟪X 1,X 2⟫=h) ∧
    (∀ y ∈ Set.range X, ⟪X 0,y⟫=h → y=X 1 ∨ y=X 3) ∧
    (∀ y ∈ Set.range X, ⟪X 1,y⟫=h → y=X 0 ∨ y=X 2) := by
  intro X
  have hs : (√h)^2 = h := Real.sq_sqrt hp.le
  have hr : (√(1-h))^2 = 1-h := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have cr (i j : Fin 8) (hi : i.val<4) (hj : 4≤j.val) : ⟪X i,X j⟫ < h := by
    unfold X
    rw [identify]
    exact cross _ hp hu hl i j hi hj
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp [X,p₀ hp.le,p₁ hp.le,ip,xyz];linarith only [hs]
  · simp [X,p₁ hp.le,p₂ hp.le,ip,xyz];linarith only [hs]
  · rintro _ ⟨j,rfl⟩ e
    have ht : j.val<4 := lt_of_not_ge fun he => (cr 0 j (by decide) he).ne e
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj with rfl|rfl|rfl|rfl
    · rw [ip] at e;simp [X,p₀ hp.le,xyz] at e;exfalso;linarith only [hs,hr,hu,e]
    · exact Or.inl rfl
    · simp [X,p₀ hp.le,p₂ hp.le,ip,xyz] at e;exfalso;linarith only [hs,hr,hu,e]
    · exact Or.inr rfl
  · rintro _ ⟨j,rfl⟩ e
    have ht : j.val<4 := lt_of_not_ge fun he => (cr 1 j (by decide) he).ne e
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · rw [ip] at e;simp [X,p₁ hp.le,xyz] at e;exfalso;linarith only [hs,hr,hu,e]
    · exact Or.inr rfl
    · simp [X,p₁ hp.le,p₃ hp.le,ip,xyz] at e;exfalso;linarith only [hs,hr,hu,e]

private lemma mapped {X : Points n} {g : E → E} (hg : Preserves X g)
    (i : Fin n) : g (X i) ∈ Set.range X := by
  exact hg ▸ (show g (X i) ∈ g '' Set.range X from ⟨X i,⟨i,rfl⟩,rfl⟩)

private lemma vertex_test (hp : 0<h) (hu : h<1) (x y : E)
    (e : ∀ i : Fin 8, i.val<3 → ⟪antiprism h i,x⟫=⟪antiprism h i,y⟫) : x=y := by
  have e₀ := e 0 (by decide)
  have e₁ := e 1 (by decide)
  have e₂ := e 2 (by decide)
  simp [p₀ hp.le,p₁ hp.le,p₂ hp.le,ip,xyz] at e₀ e₁ e₂
  have hr : √(1-h) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne'
  have hz : √h ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  apply PiLp.ext
  intro i
  fin_cases i
  · apply mul_left_cancel₀ hr
    change √(1-h)*x 0=√(1-h)*y 0
    linarith only [e₀,e₂]
  · apply mul_left_cancel₀ hr
    change √(1-h)*x 1=√(1-h)*y 1
    linarith only [e₀,e₁,e₂]
  · apply mul_left_cancel₀ hz
    change √h*x 2=√h*y 2
    linarith only [e₀,e₂]

private lemma stabilizer (hp : 0<h) (hu : h<1) (hl : sqMin<h)
    (hc : Configuration (antiprism h)) (Q : O) (hq : Preserves (antiprism h) Q)
    (h₀ : Q (antiprism h 0)=antiprism h 0)
    (h₁ : Q (antiprism h 1)=antiprism h 1) (x : E) : Q x=x := by
  let X := antiprism h
  obtain ⟨⟨_,h12⟩,_,hn⟩ := neighbours hp hu hl
  have h₂ : Q (X 2)=X 2 := by
    have eh : ⟪X 1,Q (X 2)⟫=h := by
      rw [show X 1=Q (X 1) from h₁.symm,Q.inner_map_map,h12]
    exact (hn _ (mapped hq 2) eh).resolve_left fun he =>
      absurd (hc.1 (Q.injective (he.trans h₀.symm))) (by decide)
  apply vertex_test hp hu
  intro i hi
  have he : Q (X i)=X i := by
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
  exact (congrArg (fun y => ⟪y,Q x⟫) he.symm).trans (Q.inner_map_map _ _)

private lemma relative {P Q : O} (hp : Preserves X P) (hq : Preserves X Q) :
    Preserves X (Q.trans P.symm) := by
  change (P.symm ∘ Q) '' Set.range X = _
  rw [Set.image_comp,hq]
  calc
    _ = P.symm '' (P '' Set.range X) := congrArg (fun A => P.symm '' A) hp.symm
    _ = _ := by rw [Set.image_image];simp

private lemma symmetry (hp : 0<h) (hu : h<1) (hl : sqMin<h)
    (hc : Configuration (antiprism h)) :
    FullGroup (antiprism h)=D4d := by
  let X := antiprism h
  ext g
  constructor
  · rintro ⟨⟨Q,rfl⟩,hq⟩
    obtain ⟨j,hj⟩ := obtain_index hp.le (mapped hq 0)
    obtain ⟨⟨P,he⟩,hP⟩ := member hp.le j.val (Or.inl rfl : Sign 1)
    obtain ⟨⟨R,hr⟩,hR⟩ := member hp.le j.val (Or.inr rfl : Sign (-1))
    have p : Preserves X P := by rw [he];exact hP
    have r : Preserves X R := by rw [hr];exact hR
    obtain ⟨u,v,w⟩ := rotate_choice hp.le j.val
    rw [←he] at u w
    rw [←hr] at v w
    have p₀ : Q (X 0)=P (X 0) := hj.trans u.symm
    have r₀ : Q (X 0)=R (X 0) := hj.trans v.symm
    have fix (A : O) (e : Q (X 0)=A (X 0)) :
        (Q.trans A.symm) (X 0)=X 0 := by
      change A.symm (Q (X 0))=_
      rw [e,A.symm_apply_apply]
    have agree (A : O) (ha : Preserves X A) (e : Q (X 0)=A (X 0))
        (f : Q (X 1)=A (X 1)) : (Q : E → E)=A := by
      have i₁ : (Q.trans A.symm) (X 1)=X 1 := by
        change A.symm (Q (X 1))=_
        rw [f,A.symm_apply_apply]
      funext x
      have eq := stabilizer hp hu hl hc _ (relative ha hq) (fix A e) i₁ x
      exact A.symm_apply_eq.mp eq
    obtain ⟨⟨h01,_⟩,hn,_⟩ := neighbours hp hu hl
    let B := Q.trans P.symm
    have eb : ⟪X 0,B (X 1)⟫=h :=
      (congrArg (fun y => ⟪y,B (X 1)⟫) (fix P p₀).symm).trans
        ((B.inner_map_map _ _).trans h01)
    refine ⟨j,?_⟩
    rcases hn _ (mapped (relative p hq) 1) eb with f|f
    · exact ⟨1,Or.inl rfl,(agree P p p₀ (P.symm_apply_eq.mp f)).trans he⟩
    · exact ⟨-1,Or.inr rfl,(agree R r r₀ ((P.symm_apply_eq.mp f).trans w)).trans hr⟩
  · rintro ⟨j,s,hs,rfl⟩
    exact member hp.le j.val hs

private lemma classification (hp : 0<h) (hu : h<1) (hl : sqMin<h)
    (hc : Configuration (antiprism h)) : HasType (antiprism h) D4d [8] := by
  let X := antiprism h
  have hO : orbit (FullGroup X) (X 0)=Set.range X := by
    ext y
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact mapped hg.2 0
    · intro hy
      obtain ⟨j,rfl⟩ := obtain_index hp.le hy
      exact ⟨gen j.val 1,member hp.le _ (Or.inl rfl), (rotate_choice hp.le _).1⟩
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E,symmetry hp hu hl hc⟩,fun _ => X 0,?_,?_⟩
  · rintro i
    refine ⟨⟨0,rfl⟩,?_⟩
    change (orbit (FullGroup X) (X 0)).ncard=_
    rw [hO,Set.ncard_range_of_injective hc.1,Nat.card_eq_fintype_card,Fintype.card_fin]
    change Fin 1 at i
    fin_cases i
    rfl
  · intro y hy
    refine ⟨⟨0,by decide⟩,hO.symm ▸ hy,?_⟩
    intro i _
    change Fin 1 at i
    exact Subsingleton.elim (α:=Fin 1) _ _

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

private lemma energy_eq {n : ℕ} {X Y : Points n} (e : shape X=shape Y) (f : ℝ → ℝ) :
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

private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring


private lemma minimum {V : ℝ → ℝ} (h : Minimum (chord V) X) (e : shape X=shape Y) :
    Minimum (dot (kernel V)) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp e.symm
  constructor
  · constructor
    · intro i j he
      rw [hσ,hσ] at he
      exact σ.injective (h.1.1 (Q.injective he))
    · intro i
      rw [hσ,Q.norm_map,h.1.2]
  · intro Z hz
    rw [←energy_eq e,←chord_eq V h.1.2,←chord_eq V hz.2]
    exact h.2 Z hz

/- At height zero the positive-height hypothesis of M405 is unavailable.
   Specialize the cyclic row decomposition of M445 directly instead. -/
variable {a b : ℝ}

private def lo (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
private def hi (i : Fin 4) : Fin 8 := Fin.natAdd 4 i
private def angle (i : Fin 4) : ℝ := i.val*(π/2)
private def ringPt (a θ : ℝ) (i : Fin 4) := polar a (θ+angle i)
private def cost (f : ℝ → ℝ) (a b θ : ℝ) := ∑ j, f (crossRing 4 a b θ j)
private def within (f : ℝ → ℝ) (a : ℝ) := 2*f (a^2)+f (2*a^2-1)

private lemma low (a b θ : ℝ) (i : Fin 4) :
    doubleSquares a b θ (lo i) = ringPt a 0 i := by
  change (if i.val < 4 then polar a (i.val*(π/2)) else _) = _
  rw [ite_eq_left i.isLt,ringPt,zero_add];rfl
private lemma high (a b θ : ℝ) (i : Fin 4) :
    doubleSquares a b θ (hi i) = ringPt b θ i := by
  simp [doubleSquares,hi,ringPt,angle,add_comm]

private lemma cyclic (i j : Fin 4) (θ : ℝ) :
    cos (θ+angle (i+j)-angle i) = cos (θ+angle j) := by
  have e : (i+j).val=i.val+j.val ∨ (i+j).val+4=i.val+j.val := by
    rw [Fin.val_add];omega
  rcases e with h|h
  · unfold angle
    rw [h,Nat.cast_add]
    congr 1;ring
  · have he : ((i+j).val : ℝ)+4=i.val+j.val := by exact_mod_cast h
    rw [show θ+angle (i+j)-angle i=θ+angle j-2*π by
      unfold angle
      linear_combination (π/2)*he]
    exact Real.cos_sub_two_pi _

private lemma pair_dot (a b α β : ℝ) : ⟪polar a α,polar b β⟫ =
    a*b + √(1-a^2)*√(1-b^2)*cos (β-α) := by
  rw [ip,cos_sub]
  simp [polar,xyz]
  ring

private lemma mixed (a b θ : ℝ) (i j : Fin 4) :
    ⟪ringPt a 0 i,ringPt b θ (i+j)⟫ = crossRing 4 a b θ j := by
  rw [ringPt,ringPt,pair_dot,zero_add,cyclic]
  unfold crossRing angle
  rw [Nat.cast_ofNat,show 2*π*j.val/4=(j.val:ℝ)*(π/2) by ring]

private lemma internal (ha : a^2 < 1) (θ : ℝ) (i j : Fin 4) :
    ⟪ringPt a θ i,ringPt a θ (i+j)⟫ = a^2+(1-a^2)*cos (angle j) := by
  rw [ringPt,ringPt,pair_dot,add_sub_add_left_eq_sub,←sq,←sq,
    Real.sq_sqrt (sub_nonneg.mpr ha.le)]
  have e := cyclic i j 0
  simp only [zero_add] at e
  rw [e]

private lemma row (ha : a^2 < 1) (θ : ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪ringPt a θ i,ringPt a θ j⟫ = f 1 + within f a := by
  rw [←Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a θ i,ringPt a θ j⟫)]
  have h₀ : cos (angle 0)=1 := by simp [angle]
  have h₁ : cos (angle 1)=0 := by simp [angle]
  have h₂ : cos (angle 2) = -1 := by rw [show angle 2=π by norm_num [angle];ring,cos_pi]
  have h₃ : cos (angle 3)=0 := by
    rw [show angle 3=π+π/2 by norm_num [angle];ring,cos_add]
    simp
  change (∑ j, f ⟪ringPt a θ i,ringPt a θ (i+j)⟫) = _
  simp only [internal ha,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  simp [within]
  ring

private lemma across (a b θ : ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪ringPt a 0 i,ringPt b θ j⟫ = cost f a b θ := by
  rw [←Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a 0 i,ringPt b θ j⟫)]
  change (∑ j, f ⟪ringPt a 0 i,ringPt b θ (i+j)⟫) = _
  simp only [mixed,cost]

private lemma total (ha : a^2 < 1) (hb : b^2 < 1) (θ : ℝ) (f : ℝ → ℝ) :
    Energy (dot f) (doubleSquares a b θ) =
      2*(within f a+within f b)+4*cost f a b θ := by
  let W := doubleSquares a b θ
  have diag (z t : ℝ) (h : z^2 < 1) (i : Fin 4) :
      ⟪ringPt z t i,ringPt z t i⟫ = 1 := by
    simpa [angle] using internal h t i 0
  have h₁ (i : Fin 4) :
      (∑ j, f ⟪W (lo i),W j⟫)-f ⟪W (lo i),W (lo i)⟫=within f a+cost f a b θ := by
    rw [Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [W,←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,
      low,high,diag _ _ ha,row ha,across]
    ring
  have h₂ (i : Fin 4) :
      (∑ j, f ⟪W (hi i),W j⟫)-f ⟪W (hi i),W (hi i)⟫ =
        within f b+∑ j, f ⟪ringPt a 0 j,ringPt b θ i⟫ := by
    rw [Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [W,←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,
      low,high,diag _ _ hb,row hb,real_inner_comm (ringPt a 0 _) (ringPt b θ i)]
    ring
  have he := ordered W f
  rw [Fin.sum_univ_add (a:=4) (b:=4)] at he
  simp only [←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,h₁,h₂,
    Finset.sum_add_distrib] at he
  rw [Finset.sum_comm] at he
  simp only [across,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  change Energy _ W = _
  linarith only [he]

private lemma identifyRing (h : ℝ) :
    antiprism h = doubleSquares (√h) (-√h) (π/4) := by
  funext i
  unfold antiprism doubleSquares
  split_ifs with hi
  · rfl
  · rw [Nat.cast_sub (le_of_not_gt hi),Nat.cast_ofNat]

private lemma flat (f : ℝ → ℝ) : Energy (dot f) (antiprism 0)=squareEnergy f 0 := by
  have t : √2/2=1/√2 := by
    have hp : √2 ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have c₀ : crossRing 4 0 0 (π/4) 0 = 1/√2 := by
    norm_num [crossRing,cos_pi_div_four,t]
  have c₁ : crossRing 4 0 0 (π/4) 1 = -(1/√2) := by
    norm_num [crossRing]
    rw [show π/4+2*π/4=π-π/4 by ring,cos_pi_sub,cos_pi_div_four,t,one_div]
  have c₂ : crossRing 4 0 0 (π/4) 2 = -(1/√2) := by
    norm_num [crossRing]
    rw [show π/4+2*π*2/4=π/4+π by ring,cos_add_pi,cos_pi_div_four,t,one_div]
  have c₃ : crossRing 4 0 0 (π/4) 3 = 1/√2 := by
    norm_num [crossRing]
    rw [show π/4+2*π*3/4=2*π-π/4 by ring,cos_two_pi_sub,cos_pi_div_four,t,one_div]
  rw [identifyRing,Real.sqrt_zero,neg_zero,total (by norm_num) (by norm_num),cost,
    Fin.sum_univ_four,c₀,c₁,c₂,c₃]
  simp [within,squareEnergy]
  ring

end
end M447Work
open M447Work

theorem verifiedM447 (hM445 : M445) (hM446 : M446) (hM405 : M405) (hM102 : M102) : M447 := by
  intro X hx hh
  obtain ⟨u,hu,hu',he⟩ := hM445 X hx hh
  obtain ⟨V,hv,hm⟩ := hx
  have hf : Spectrum (kernel V) := ⟨V,hv,0,fun _ _ => (add_zero _).symm⟩
  obtain ⟨h,hl,hr,_,uniq⟩ := hM446 _ hf
  have hp : 0 < h := lt_trans (by unfold sqMin;positivity) hl
  have ht : h < 1 := by linarith
  obtain ⟨hc,ec,_⟩ := hM405.2.2.2.2 h hp ht
  have eu : Energy (dot (kernel V)) (antiprism u)=squareEnergy (kernel V) u := by
    rcases hu.eq_or_lt with rfl|hu
    · exact flat _
    · exact (hM405.2.2.2.2 u hu hu').2.1 _
  have eq : u=h := by
    by_contra hn
    have le := (minimum hm he).2 _ hc
    rw [eu,ec] at le
    exact (uniq u hu hu' hn).not_ge le
  subst u
  exact ⟨(hM102.1 8 _ _ he _ _).mpr (classification hp ht hl hc),h,hl,hr,he⟩

end Sphere.Proofs
