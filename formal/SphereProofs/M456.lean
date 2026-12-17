import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

namespace M456Work
noncomputable section
private abbrev J : Set ℝ := Set.Ico (-1) 1
private abbrev F (f : ℝ → ℝ) := iteratedDeriv 2 f
private abbrev G (f : ℝ → ℝ) := iteratedDeriv 3 f

variable {f : ℝ → ℝ} {u v c d r s : ℝ}

private lemma dg (hf : validS4 f) (hu : u ∈ J) : HasDerivAt (deriv f) (F f u) u := by
  have h := (hf.2 u hu).1
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at h
  unfold F
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt

private lemma dF (hf : validS4 f) (hu : u ∈ J) : HasDerivAt (F f) (G f u) u := by
  have h := (hf.2 u hu).2.1
  rw [show (3:ℕ) = 2+1 by rfl,iteratedDeriv_succ] at h
  unfold G
  rw [show (3:ℕ) = 2+1 by rfl,iteratedDeriv_succ]
  exact (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt

private lemma dG (hf : validS4 f) (hu : u ∈ J) :
    HasDerivAt (G f) (iteratedDeriv 4 f u) u := by
  have h := (hf.2 u hu).2.2
  rw [show (4:ℕ) = 3+1 by rfl,iteratedDeriv_succ] at h
  rw [show (4:ℕ) = 3+1 by rfl,iteratedDeriv_succ]
  exact (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt

private lemma mvt {g h : ℝ → ℝ} (hd : ∀ {t}, t ∈ J → HasDerivAt g (h t) t)
    (hu : -1 ≤ u) (hv : v < 1) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, g v - g u = (v-u)*h t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g h huv
    (fun x hx => (hd ⟨hu.trans hx.1,hx.2.trans_lt hv⟩).continuousAt.continuousWithinAt)
    (fun x hx => hd ⟨hu.trans hx.1.le,hx.2.trans hv⟩)
  exact ⟨t,ht,by rw [mul_comm,←div_eq_iff (sub_pos.mpr huv).ne',he]⟩

private lemma inc {g h : ℝ → ℝ} (hd : ∀ {t}, t ∈ J → HasDerivAt g (h t) t)
    (hp : ∀ t ∈ J, 0 < h t) : StrictMonoOn g J := by
  intro x hx y hy hxy
  obtain ⟨t,ht,he⟩ := mvt hd hx.1 hy.2 hxy
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hxy)
    (hp t ⟨hx.1.trans ht.1.le,ht.2.trans hy.2⟩))

private lemma Ginc (hf : validS4 f) : StrictMonoOn (G f) J :=
  inc (dG hf) (fun _ hx => (hf.2 _ hx).2.2)
private lemma Finc (hf : validS4 f) : StrictMonoOn (F f) J :=
  inc (dF hf) (fun _ hx => (hf.2 _ hx).2.1)

private def H (z t : ℝ) := max 0 (t-z)
private def primitive (z t : ℝ) := H z t^2 / 2

private lemma int_H (z t : ℝ) : HasDerivAt (primitive z) (H z t) t := by
  have left (h : t ≤ z) : HasDerivWithinAt (primitive z) (H z t) (Set.Iic z) t := by
    rw [H,max_eq_left (sub_nonpos.mpr h)]
    apply (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
    · intro x hx
      simp [primitive,H,max_eq_left (sub_nonpos.mpr (show x ≤ z from hx))]
    · simp [primitive,H,max_eq_left (sub_nonpos.mpr h)]
  have right (h : z ≤ t) : HasDerivWithinAt (primitive z) (H z t) (Set.Ici z) t := by
    have hd : HasDerivAt (fun x => (x-z)^2/2) (H z t) t := by
      apply ((((hasDerivAt_id' t).sub_const z).pow 2).div_const (2:ℝ)).congr_deriv
      norm_num [H,max_eq_right (sub_nonneg.mpr h)]
    apply hd.hasDerivWithinAt.congr
    · intro x hx
      simp [primitive,H,max_eq_right (sub_nonneg.mpr (show z ≤ x from hx))]
    · simp [primitive,H,max_eq_right (sub_nonneg.mpr h)]
  rcases lt_trichotomy t z with h|h|h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · have hh := (left h.le).union (right h.ge)
    rwa [Set.Iic_union_Ici,hasDerivWithinAt_univ] at hh
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

private lemma chord (hf : validS4 f) (hu : u ∈ J) (hv : v ∈ J) (huv : u < v)
    (he : F f v-F f u = (v-u)*s) {x : ℝ} (h₁ : u ≤ x) (h₂ : x ≤ v) :
    F f x ≤ F f u + (x-u)*s := by
  rcases h₁.eq_or_lt with rfl|hx
  · simp
  rcases h₂.eq_or_lt with rfl|hy
  · linarith
  obtain ⟨i,hi,ei⟩ := mvt (dF hf) hu.1 (hy.trans hv.2) hx
  obtain ⟨j,hj,ej⟩ := mvt (dF hf) (hu.1.trans hx.le) hv.2 hy
  have hij := Ginc hf ⟨hu.1.trans hi.1.le,(hi.2.trans hy).trans hv.2⟩
    ⟨hu.1.trans (hx.trans hj.1).le,hj.2.trans hv.2⟩ (hi.2.trans hj.1)
  rcases le_or_gt (G f i) s with h|h
  · linarith only [ei,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.le)]
  · linarith only [ej,he,mul_lt_mul_of_pos_left (h.trans hij) (sub_pos.mpr hy)]


private def poly (v u C m k l t : ℝ) := C+t*m+H v t*k+H u t*l
private def antider (v u C m k l t : ℝ) :=
  t*C+t^2/2*m+primitive v t*k+primitive u t*l

private lemma dpoly (v u C m k l t : ℝ) :
    HasDerivAt (antider v u C m k l) (poly v u C m k l t) t := by
  have hh : HasDerivAt (fun x : ℝ => x^2/2) t t := by
    apply (((hasDerivAt_id' t).pow 2).div_const (2:ℝ)).congr_deriv
    norm_num
  have h₁ := ((hasDerivAt_id' t).mul_const C).add (hh.mul_const m)
  exact ((h₁.add ((int_H v t).mul_const k)).add ((int_H u t).mul_const l)).congr_deriv
    (by simp [poly])

variable {p : ℝ}

/-- Use the interpolating polygon at the three atoms, extending its left
    ray with the strictly positive slope at -1. Only two hinges are needed. -/
private lemma envelope (hf : validS4 f) (hv : v ∈ J) (hp : p ∈ J)
    (hvu : v < u) (hup : u < p) :
    ∃ C m k l : ℝ, 0 < m ∧ 0 ≤ k ∧ 0 ≤ l ∧
      poly v u C m k l v = F f v ∧ poly v u C m k l u = F f u ∧
      poly v u C m k l p = F f p ∧
      ∀ x : ℝ, -1 ≤ x → x ≤ p → F f x ≤ poly v u C m k l x := by
  have hu : u ∈ J := ⟨hv.1.trans hvu.le,hup.trans hp.2⟩
  have h0 : (-1:ℝ) ∈ J := ⟨le_rfl,by norm_num⟩
  obtain ⟨i,hi,ei⟩ := mvt (dF hf) hv.1 hu.2 hvu
  obtain ⟨j,hj,ej⟩ := mvt (dF hf) hu.1 hp.2 hup
  have hi' : i ∈ J := ⟨hv.1.trans hi.1.le,hi.2.trans hu.2⟩
  have hj' : j ∈ J := ⟨hu.1.trans hj.1.le,hj.2.trans hp.2⟩
  let m := G f (-1)
  let C := F f v-v*m
  let k := G f i-m
  let l := G f j-G f i
  have L (x : ℝ) (h : x ≤ v) : poly v u C m k l x = F f v + (x-v)*m := by
    unfold poly C H
    rw [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr (h.trans hvu.le))]
    ring
  have M (x : ℝ) (h : v ≤ x) (h' : x ≤ u) :
      poly v u C m k l x = F f v + (x-v)*G f i := by
    unfold poly C H k
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h')]
    ring
  have R (x : ℝ) (h : u ≤ x) : poly v u C m k l x = F f u + (x-u)*G f j := by
    unfold poly C H k l
    rw [max_eq_right (sub_nonneg.mpr (hvu.le.trans h)),max_eq_right (sub_nonneg.mpr h)]
    linear_combination -ei
  refine ⟨C,m,k,l,(hf.2 _ h0).2.1,
    sub_nonneg.mpr ((Ginc hf).monotoneOn h0 hi' hi'.1),
    sub_nonneg.mpr (Ginc hf hi' hj' (hi.2.trans hj.1)).le,?_,?_,?_,?_⟩
  · simp [L v le_rfl]
  · simp [R u le_rfl]
  · rw [R p hup.le]
    linarith only [ej]
  intro x hx hx'
  rcases lt_or_ge x v with h|h
  · rw [L x h.le]
    obtain ⟨t,ht,he⟩ := mvt (dF hf) hx hv.2 h
    have hm : m ≤ G f t := (Ginc hf).monotoneOn h0
      ⟨hx.trans ht.1.le,ht.2.trans hv.2⟩ (hx.trans ht.1.le)
    linarith only [he,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.le)]
  rcases le_total x u with h'|h'
  · rw [M x h h']
    exact chord hf hv hu hvu ei h h'
  · rw [R x h']
    exact chord hf hu hp hup ej h' hx'

private lemma integral_bound (hf : validS4 f) {C m k l x y : ℝ} (hx : x ∈ J)
    (hy : y ∈ J) (hxy : x < y)
    (hb : ∀ t : ℝ, -1 ≤ t → t ≤ y → F f t ≤ poly v u C m k l t) :
    deriv f y-deriv f x ≤ antider v u C m k l y-antider v u C m k l x := by
  let w := antider v u C m k l
  let h := poly v u C m k l
  have hd {t : ℝ} (ht : t ∈ J) : HasDerivAt (w-deriv f) ((h-F f) t) t :=
    (dpoly v u C m k l t).sub (dg hf ht)
  obtain ⟨t,ht,he⟩ := mvt hd hx.1 hy.2 hxy
  have hk := mul_nonneg (sub_nonneg.mpr hxy.le)
    (sub_nonneg.mpr (hb t (hx.1.trans ht.1.le) ht.2.le))
  simp only [Pi.sub_apply,w,h] at he
  linarith only [he,hk]


variable {α β : ℝ}

private lemma polygon_order {C m k l : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hp : 0 < p) (hs : α+β = 3) (h₁ : 0 < α*u+β*v+p+4*r)
    (h₂ : ∀ z : ℝ, (H z (2*p-r)^2-H z (-r-2*p)^2)/(2*p) ≤
      α*H z u+β*H z v+H z p) :
    antider v u C m k l (2*p-r)-antider v u C m k l (-r-2*p) <
      p*(α*poly v u C m k l u+β*poly v u C m k l v+poly v u C m k l p) := by
  have h (z : ℝ) : primitive z (2*p-r)-primitive z (-r-2*p) ≤
      p*(α*H z u+β*H z v+H z p) := by
    unfold primitive
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*p)).mp (h₂ z)]
  unfold antider poly
  linarith only [mul_le_mul_of_nonneg_right (h v) hk,mul_le_mul_of_nonneg_right (h u) hl,
    mul_pos (mul_pos hp hm) h₁,congrArg (fun z => p*C*z) hs]

private lemma boundary (hf : validS4 f) (hv : v ∈ J) (hp : p ∈ J)
    (hvu : v < u) (hup : u < p) (h0 : 0 < p) (hr : p < r) (hL : -1 ≤ -r-2*p)
    (hs : α+β = 3) (h₁ : 0 < α*u+β*v+p+4*r)
    (h₂ : ∀ z : ℝ, (H z (2*p-r)^2-H z (-r-2*p)^2)/(2*p) ≤
      α*H z u+β*H z v+H z p) :
    deriv f (2*p-r)-deriv f (-r-2*p) < p*(α*F f u+β*F f v+F f p) := by
  obtain ⟨C,m,k,l,hm,hk,hl,ev,eu,ep,hb⟩ := envelope hf hv hp hvu hup
  have h := polygon_order (C:=C) hm hk hl h0 hs h₁ h₂
  rw [ev,eu,ep] at h
  refine lt_of_le_of_lt (integral_bound hf ⟨hL,by linarith⟩
    ⟨by linarith,by linarith [hp.2]⟩ (by linarith) ?_) h
  exact fun t ht ht' => hb t ht (by linarith)

private lemma jensen (hf : validS4 f) (hL : -1 ≤ c-r) (hR : c+r < 1) (hr : 0 ≤ r) :
    2*r*F f c ≤ deriv f (c+r)-deriv f (c-r) := by
  rcases hr.eq_or_lt with h|h
  · rw [←h];simp
  let g := fun t => deriv f (c+t)-deriv f (c-t)
  let j := fun t => F f (c+t)+F f (c-t)
  have dg' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) r) : HasDerivAt g (j t) t := by
    have a := ht.1
    have b := ht.2
    have hp := (dg hf (show c+t ∈ J from ⟨by linarith,by linarith⟩)).comp t
      ((hasDerivAt_id' t).const_add c)
    have hm := (dg hf (show c-t ∈ J from ⟨by linarith,by linarith⟩)).comp t
      ((hasDerivAt_id' t).const_sub c)
    exact (hp.sub hm).congr_deriv (by simp [j])
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g j h
    (fun t ht => (dg' t ht).continuousAt.continuousWithinAt)
    (fun t ht => dg' t (Set.Ioo_subset_Icc_self ht))
  have ht₁ := ht.1
  have ht₂ := ht.2
  obtain ⟨i,hi,ei⟩ := mvt (dF hf) (show -1 ≤ c-t by linarith) (show c < 1 by linarith)
    (by linarith)
  obtain ⟨k,hk,ek⟩ := mvt (dF hf) (show -1 ≤ c by linarith) (show c+t < 1 by linarith)
    (by linarith)
  have hik := Ginc hf ⟨by linarith [hi.1],by linarith [hi.2]⟩
    ⟨by linarith [hk.1],by linarith [hk.2]⟩ (hi.2.trans hk.1)
  have hh : 2 * F f c ≤ j t := by
    unfold j
    linarith only [ei,ek,mul_lt_mul_of_pos_left hik ht₁]
  rw [he,sub_zero,le_div_iff₀ h] at hh
  simp only [g,sub_zero,add_zero,sub_self] at hh
  linarith only [hh]


private lemma small (hf : validS4 f) (hp : p ∈ J) (hu : -1 ≤ u) (hv : v ≤ p) (h : u ≤ v) :
    deriv f v-deriv f u ≤ (v-u)*F f p := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  obtain ⟨t,ht,he⟩ := mvt (dg hf) hu (hv.trans_lt hp.2) e
  rw [he]
  exact mul_le_mul_of_nonneg_left ((Finc hf).monotoneOn
    ⟨hu.trans ht.1.le,ht.2.trans_le hv |>.trans hp.2⟩ hp (ht.2.le.trans hv)) (sub_nonneg.mpr h)

/-- Widen the negative interval from the boundary interval. Both added
    segments lie to the left of p, so Jensen at p pays for both. -/
private lemma extend (hf : validS4 f) (hp : p ∈ J) (h0 : 0 < p) (hr : p < r)
    {a b : ℝ} (ha : 0 ≤ a) (h₁ : a+p < r) (h₂ : r+p < b)
    (h₃ : -1 ≤ -p-b) (h₄ : p+a < 1) :
    deriv f (p-a)-deriv f (-p-b)-(b-p-a)*s4Average f p a ≤
      deriv f (2*p-r)-deriv f (-r-2*p)-p*F f p := by
  have hl := small hf hp h₃ (show -r-2*p ≤ p by linarith) (by linarith)
  have hh := small hf hp (show -1 ≤ 2*p-r by linarith) (show p-a ≤ p by linarith)
    (by linarith)
  have hq : F f p ≤ s4Average f p a := by
    rcases ha.eq_or_lt with h|h
    · rw [←h]
      simp [s4Average,F]
    have hj := jensen hf (show -1 ≤ p-a by linarith) h₄ ha
    simp [s4Average,h.ne']
    rw [le_div_iff₀ (by positivity)]
    linarith only [hj]
  linarith only [hl,hh,mul_le_mul_of_nonneg_left hq (show 0 ≤ b-p-a by linarith)]

variable {A B a b : ℝ}

private lemma geom (h : s4Param A B a b) (hp : 0 < p) (hp2 : p^2=A*B)
    (hB : B < (1-A)/(1+3*A)) (hg : a+2*p < b)
    (hr : 0 ≤ r) (hr2 : r^2=(1-A-B-A*B)/2) :
    p < r ∧ a+p < r ∧ r+p < b ∧ -1 ≤ -p-b ∧ p+a < 1 ∧ p < 1 := by
  obtain ⟨h₁,h₂,h₃,ha,hb,he⟩ := h
  have hA := h₁.trans h₂
  rw [lt_div_iff₀ (by positivity)] at hB
  have h₄ : p < r := by nlinarith only [hp2,hB,hr2,hp,hr]
  have h₅ : a+p < r := by
    have e := mul_pos (sub_pos.mpr hg) (show 0 < b+(a+2*p) by linarith)
    nlinarith only [e,he,hr2,hp2,hr,ha,hp]
  have h₆ : r+p < b := by
    have e := mul_pos (show 0 < r-p-a by linarith) (show 0 < r-p+a by linarith)
    nlinarith only [e,he,hr2,hp2,hr,hb,hp]
  have hs : 2*p < A+B := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h₂.ne)]
  have hk : p < 1 := by linarith
  have hu : b < 1-p := by nlinarith [sq_nonneg a]
  exact ⟨h₄,h₅,h₆,by linarith,by linarith,hk⟩

private lemma internal (hf : validS4 f) (h : s4Param A B a b) (hA : 1/3 < A)
    (hB : B < 1/3) (hp : 0 < p) :
    p*((3*A-1)/(A-B)*F f ((A-1)/2)+(1-3*B)/(A-B)*F f ((B-1)/2)) ≤
    p/(A-B)*(deriv f (2*A-1)-deriv f (-A)+deriv f (-B)-deriv f (2*B-1)) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := h
  have j₁ := jensen hf (show -1 ≤ (A-1)/2-(3*A-1)/2 by linarith)
    (by linarith) (by linarith)
  have j₂ := jensen hf (show -1 ≤ (B-1)/2-(1-3*B)/2 by linarith)
    (by linarith) (by linarith)
  rw [show (A-1)/2+(3*A-1)/2=2*A-1 by ring,show (A-1)/2-(3*A-1)/2= -A by ring] at j₁
  rw [show (B-1)/2+(1-3*B)/2= -B by ring,show (B-1)/2-(1-3*B)/2=2*B-1 by ring] at j₂
  have he : 0 < A-B := sub_pos.mpr h₂
  field_simp
  rw [mul_comm A 2,mul_comm B 2]
  linarith only [j₁,j₂]


end
end M456Work

open M456Work

theorem verifiedM456 (hM455 : M455) : M456 := by
  intro f A B a b hf h hA hA' hB hg
  let p := Real.sqrt (A*B)
  let r := Real.sqrt ((1-A-B-A*B)/2)
  have ha := h.1.trans h.2.1
  have hb := h.1
  have hab := h.2.1
  have ha' := h.2.2.1
  have hp : 0 < p := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hp2 : p^2=A*B := Real.sq_sqrt (mul_pos ha hb).le
  have hB' := (lt_div_iff₀ (by positivity : 0 < 1+3*A)).mp hB
  have h0 : B < 1/3 := by
    linarith only [hA,hB',mul_lt_mul_of_pos_right hA hb]
  have hr2 : r^2=(1-A-B-A*B)/2 := Real.sq_sqrt
    (by linarith only [hB',mul_pos ha hb])
  obtain ⟨hr,h₁,h₂,h₃,h₄,h₅⟩ := geom h hp hp2 hB hg (Real.sqrt_nonneg _) hr2
  have hj : p ∈ J := ⟨by linarith,h₅⟩
  have hs : (3*A-1)/(A-B)+(1-3*B)/(A-B) = 3 := by
    rw [←add_div,div_eq_iff (sub_pos.mpr hab).ne']
    ring
  obtain ⟨hfirst,hhinge⟩ := hM455 A B hA hA' hb hB
  have hmain := boundary hf (show (B-1)/2 ∈ J from ⟨by linarith,by linarith⟩)
    hj (show (B-1)/2 < (A-1)/2 by linarith) (by linarith) hp hr
    (by linarith only [h₂,h₃]) hs hfirst hhinge
  have hi := internal hf h hA h0 hp
  have hx := extend hf hj hp hr h.2.2.2.1 h₁ h₂ h₃ h₄
  unfold s4Difference
  dsimp only
  unfold p at hmain hi hx
  linarith only [hmain,hi,hx]

end Sphere.Proofs
