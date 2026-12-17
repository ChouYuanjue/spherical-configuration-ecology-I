import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

namespace M454Work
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

private lemma gInc (hf : validS4 f) : StrictMonoOn (deriv f) J :=
  inc (dg hf) (fun _ hx => (hf.2 _ hx).1)

private lemma fInc (hf : validS4 f) : StrictMonoOn (F f) J :=
  inc (dF hf) (fun _ hx => (hf.2 _ hx).2.1)

private lemma pair_lt (hf : validS4 f) (hu : u ∈ J) (hv : v ∈ J)
    (hc : c ∈ J) (hd : d ∈ J) (huv : u ≤ v) (hr : v < d) (hs : u+v < c+d) :
    F f u + F f v < F f c + F f d := by
  rcases le_or_gt u c with h|h
  · exact add_lt_add_of_le_of_lt ((fInc hf).monotoneOn hu hc h) (fInc hf hv hd hr)
  obtain ⟨x,hx,ex⟩ := mvt (dF hf) hc.1 hu.2 h
  obtain ⟨y,hy,ey⟩ := mvt (dF hf) hv.1 hd.2 hr
  have hx' : x ∈ J := ⟨hc.1.trans hx.1.le,hx.2.trans hu.2⟩
  have hy' : y ∈ J := ⟨hv.1.trans hy.1.le,hy.2.trans hd.2⟩
  have hi : StrictMonoOn (G f) J := inc (dG hf) (fun _ hz => (hf.2 _ hz).2.2)
  have hm := mul_lt_mul (show u-c < d-v by linarith only [hs])
    (hi hx' hy' (hx.2.trans_le huv |>.trans hy.1)).le (hf.2 x hx').2.1
    (sub_nonneg.mpr hr.le)
  linarith only [hm,ex,ey]

private def radius (c r : ℝ) := 0 ≤ r ∧ -1 ≤ c-r ∧ c+r < 1

private lemma ends (h : radius c r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    c-r*t ∈ J ∧ c+r*t ∈ J ∧ c-r*t ≤ c+r*t := by
  have e : 0 ≤ r*t := mul_nonneg h.1 ht.1
  have k := mul_le_of_le_one_right h.1 ht.2
  rcases h with ⟨_,a,b⟩
  simp only [J,Set.mem_Ico]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩

private def avgPath (f : ℝ → ℝ) (c r t : ℝ) :=
  if r = 0 then t*F f c else (deriv f (c+r*t)-deriv f (c-r*t))/(2*r)

private def speed (f : ℝ → ℝ) (c r t : ℝ) := (F f (c-r*t)+F f (c+r*t))/2

private lemma dPath (hf : validS4 f) (h : radius c r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (avgPath f c r) (speed f c r t) t := by
  unfold avgPath
  by_cases he : r = 0
  · subst r
    simp only [speed,ite_true,zero_mul,sub_zero,add_zero]
    exact ((hasDerivAt_id' t).mul_const (F f c)).congr_deriv (by ring)
  obtain ⟨h₁,h₂,_⟩ := ends h ht
  have ha := (hasDerivAt_id' t).const_mul r
  have hp := (dg hf h₂).comp t (ha.const_add c)
  have hm := (dg hf h₁).comp t (ha.const_sub c)
  simp [he]
  exact ((hp.sub hm).div_const (2*r)).congr_deriv (by unfold speed;field_simp;ring)


private lemma zeroPath (f : ℝ → ℝ) (c r : ℝ) : avgPath f c r 0 = 0 := by
  simp [avgPath]

private lemma onePath (f : ℝ → ℝ) (c r : ℝ) : avgPath f c r 1 = s4Average f c r := by
  simp [avgPath,F,s4Average]

/-- Comparing moving pairs suffices; only the centre and the right endpoint
    have to be ordered. In particular a radius of zero is allowed. -/
private lemma avg_lt (hf : validS4 f) (hc : radius c r) (hd : radius d s)
    (h : c < d) (h' : c+r ≤ d+s) :
    s4Average f c r < s4Average f d s := by
  have derivs (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    (dPath hf hd ht).sub (dPath hf hc ht)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun t => avgPath f d s t - avgPath f c r t)
    (fun t => speed f d s t - speed f c r t) (show (0:ℝ)<1 by norm_num)
    (fun t ht => (derivs t ht).continuousAt.continuousWithinAt)
    (fun t ht => derivs t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨h₁,h₂,h₃⟩ := ends hc (Set.Ioo_subset_Icc_self ht)
  obtain ⟨h₄,h₅,_⟩ := ends hd (Set.Ioo_subset_Icc_self ht)
  have hr : c+r*t < d+s*t := by
    linarith only [mul_le_mul_of_nonneg_right h' ht.1.le,
      mul_lt_mul_of_pos_right h (sub_pos.mpr ht.2)]
  have k := pair_lt hf h₁ h₂ h₄ h₅ h₃ hr (by linarith only [h])
  rw [onePath,onePath,zeroPath,zeroPath] at he
  unfold speed at he
  linarith only [k,he]

private lemma avg_mult (f : ℝ → ℝ) (c r : ℝ) :
    deriv f (c+r)-deriv f (c-r) = 2*r*s4Average f c r := by
  by_cases h : r = 0
  · simp [h]
  · simp [s4Average,h,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h)]

private lemma avg_pos (hf : validS4 f) (hc : radius c r) (hr : 0 < r) :
    0 < s4Average f c r := by
  have h := gInc hf (show c-r ∈ J from ⟨hc.2.1,by linarith [hc.2.2]⟩)
    (show c+r ∈ J from ⟨by linarith [hc.2.1],hc.2.2⟩) (by linarith)
  simp [s4Average,hr.ne']
  exact div_pos (sub_pos.mpr h) (by positivity)

private lemma left_slope (hf : validS4 f) (hc : radius c r) (hu : -1 ≤ u)
    (hu' : u < c-r) :
    deriv f (c-r)-deriv f u < (c-r-u) * s4Average f c r := by
  obtain ⟨t,ht,he⟩ := mvt (dg hf) hu (show c-r < 1 by linarith [hc.1,hc.2.2]) hu'
  rw [he]
  refine mul_lt_mul_of_pos_left ?_ (sub_pos.mpr hu')
  have h : radius t 0 := ⟨le_rfl,by linarith [ht.1],by linarith [hc.1,hc.2.2,ht.2]⟩
  simpa [s4Average,F] using avg_lt hf h hc (by linarith [hc.1,ht.2])
    (by linarith [hc.1,ht.2])


variable {A B a b p : ℝ}

private lemma radii (h : s4Param A B a b) (hp : 0 < p) (hs : p^2 = A*B) :
    radius p a ∧ radius (-p) b := by
  obtain ⟨hB,hBA,hA,ha,hb,he⟩ := h
  have h₁ : 2*p < A+B := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hBA.ne)]
  have h₂ : p < 1 := by linarith
  have h₃ : a < 1-p := by nlinarith [sq_nonneg b]
  have h₄ : b < 1-p := by nlinarith [sq_nonneg a]
  exact ⟨⟨ha,by linarith,by linarith⟩,⟨hb.le,by linarith,by linarith⟩⟩

private lemma gap (h : s4Param A B a b) (hp : 0 < p) (hs : p^2 = A*B)
    (hgap : a+2*p < b) : A+B+3*A*B < 1 := by
  have h' : 2*p < b := by linarith [h.2.2.2.1]
  nlinarith only [hs,h.2.2.2.2.2,mul_pos (sub_pos.mpr h')
    (show 0<b+2*p by linarith)]

private lemma large (hf : validS4 f) (h : s4Param A B a b) (hp : 0 < p)
    (hn : radius (-p) b) (hA : 23/25 < A) :
    s4Average f (-p) b < deriv f (2*A-1)-deriv f (-A) := by
  obtain ⟨hB,hBA,ha,_,_,he⟩ := h
  have hb : b < 3/10 := by
    have hu := mul_pos (sub_pos.mpr ha) hB
    nlinarith only [hu,he,hA,sq_nonneg a,sq_nonneg (b-3/10)]
  have hr : radius (2*A-3/2) (1/2) := ⟨by norm_num,by linarith,by linarith⟩
  have hm := avg_lt hf hn hr (by linarith) (by linarith)
  have eq := avg_mult f (2*A-3/2) (1/2)
  rw [show 2*A-3/2+1/2 = 2*A-1 by ring,show 2*A-3/2-1/2 = 2*A-2 by ring] at eq
  have hl := gInc hf (show -A ∈ J from ⟨by linarith,by linarith⟩)
    (show 2*A-2 ∈ J from ⟨by linarith,by linarith⟩) (by linarith)
  linarith only [eq,hl,hm]

private lemma first_height (hf : validS4 f) (hA : 0 < A) (hB : B < A)
    (hp : 0 < p) (hs : p^2 = A*B) {T Q : ℝ} (hq : 0 < Q) (ht : T < 2*p*Q)
    (he : A*(deriv f (2*A-1)-deriv f (-A))+p*T = A*(1-B)*Q) :
    1/3 < A := by
  by_contra! h
  have h₁ := (gInc hf).monotoneOn (show 2*A-1 ∈ J from ⟨by linarith,by linarith⟩)
    (show -A ∈ J from ⟨by linarith,by linarith⟩) (by linarith)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr h₁)
  have h₃ := mul_pos (mul_pos hA (show 0 < 1-3*B by linarith)) hq
  linarith only [he,h₂,h₃,mul_lt_mul_of_pos_left ht hp,congrArg (fun t => t*Q) hs]

private lemma second_height (hf : validS4 f) (hB : 0 < B) (h : B < 1/3)
    (hA : A < 1) (hp : 0 < p) {T Q : ℝ} (hq : 0 < Q)
    (he : B*(deriv f (2*B-1)-deriv f (-B))+p*T = B*(1-A)*Q) : 0 < T := by
  have h₁ := gInc hf (show 2*B-1 ∈ J from ⟨by linarith,by linarith⟩)
    (show -B ∈ J from ⟨by linarith,by linarith⟩) (by linarith)
  have h₂ := mul_neg_of_pos_of_neg hB (sub_neg.mpr h₁)
  have hh : 0 < p*T := by linarith only [h₂,he,mul_pos (mul_pos hB (sub_pos.mpr hA)) hq]
  exact pos_of_mul_pos_right hh hp.le

private lemma eliminate {U V T Q : ℝ} (h : B < A)
    (hp : 0 < p) (hs : p^2 = A*B)
    (hu : A*U+p*T = A*(1-B)*Q) (hv : B*V+p*T = B*(1-A)*Q) :
    p/(A-B)*(U-V) = T+p*Q := by
  rw [div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr h).ne']
  apply mul_left_cancel₀ hp.ne'
  linear_combination B*hu - A*hv + (U-V-(A-B)*Q)*hs


private lemma scaled {U T Q : ℝ} (h : 0 < A)
    (hu : U+p/A*T-(1-B)*Q = 0) : A*U+p*T = A*(1-B)*Q := by
  have he : A*(p/A) = p := mul_div_cancel₀ _ h.ne'
  linear_combination A*hu - T*he

private lemma upper_T (hf : validS4 f) (h : radius p a) (hn : radius (-p) b)
    (hp : 0 < p) (hg : a+2*p < b) (hq : s4Average f p a ≤ s4Average f (-p) b)
    (heq : a = 0 ∨ s4Average f p a = s4Average f (-p) b) :
    let T := (deriv f (p+a)+deriv f (p-a)-deriv f (-p+b)-deriv f (-p-b))/2
    T = deriv f (p-a)-deriv f (-p-b)-(b-a)*s4Average f (-p) b ∧
    T < 2*p*s4Average f (-p) b := by
  intro T
  have he : a*s4Average f p a = a*s4Average f (-p) b := by
    rcases heq with rfl|e
    · simp
    · rw [e]
  have ht : T = deriv f (p-a)-deriv f (-p-b)-(b-a)*s4Average f (-p) b := by
    unfold T
    linarith only [avg_mult f p a,avg_mult f (-p) b,he]
  refine ⟨ht,?_⟩
  have hl : -p-b < p-a := by linarith
  have h₁ := left_slope hf h hn.2.1 hl
  have h₂ := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hl.le)
  linarith only [ht,h₁,h₂]

private lemma conclusion (hf : validS4 f) (h : s4Param A B a b)
    (hp : 0 < p) (hs : p^2 = A*B)
    (hq : s4Average f p a ≤ s4Average f (-p) b)
    (heq : a = 0 ∨ s4Average f p a = s4Average f (-p) b)
    (e : let Q := s4Average f (-p) b
         let g := deriv f
         let T := (g (p+a)+g (p-a)-g (-p+b)-g (-p-b))/2
         g (2*A-1)-g (-A)+p/A*T-(1-B)*Q = 0 ∧
         g (2*B-1)-g (-B)+p/B*T-(1-A)*Q = 0) :
    1/3 < A ∧ A ≤ 23/25 ∧ B < (1-A)/(1+3*A) ∧ a+2*p < b ∧
      p/(A-B)*(deriv f (2*A-1)-deriv f (-A)+deriv f (-B)-deriv f (2*B-1)) +
      (b-p-a)*s4Average f p a - (deriv f (p-a)-deriv f (-p-b)) ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := radii h hp hs
  have hg : a+2*p < b := by
    by_contra! hk
    exact (avg_lt hf h₂ h₁ (by linarith) (by linarith)).not_ge hq
  have hg' := gap h hp hs hg
  have hQ := avg_pos hf h₂ h.2.2.2.2.1
  obtain ⟨ht,ht'⟩ := upper_T hf h₁ h₂ hp hg hq heq
  have hA := h.1.trans h.2.1
  obtain ⟨e₁,e₂⟩ := e
  have hu := scaled hA e₁
  have hv := scaled h.1 e₂
  have ha := first_height hf hA h.2.1 hp hs hQ ht' hu
  have hb : B < 1/3 := by
    linarith only [ha,hg',mul_lt_mul_of_pos_right ha h.1]
  have ht₀ := second_height hf h.1 hb h.2.2.1 hp hQ hv
  refine ⟨ha,?_,?_,hg,?_⟩
  · by_contra! hk
    have hm := large hf h hp h₂ hk
    linarith only [hu,mul_lt_mul_of_pos_left hm hA,mul_pos hp ht₀,
      mul_pos (mul_pos hA h.1) hQ]
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [hg']
  · rw [show deriv f (2*A-1)-deriv f (-A)+deriv f (-B)-deriv f (2*B-1) =
        deriv f (2*A-1)-deriv f (-A)-(deriv f (2*B-1)-deriv f (-B)) by ring,
        eliminate h.2.1 hp hs hu hv,ht]
    linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ b-p-a by linarith only [hp,hg])]
end
end M454Work

theorem verifiedM454 : M454 := by
  intro f A B a b hf h e hq heq
  have hAB := mul_pos (h.1.trans h.2.1) h.1
  exact M454Work.conclusion hf h (Real.sqrt_pos.mpr hAB) (Real.sq_sqrt hAB.le) hq heq e

end Sphere.Proofs
