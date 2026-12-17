import SphereTasks.Part6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators ComplexConjugate

set_option maxHeartbeats 800000

namespace M634Work

-- Coordinates adapted from SphereProofs/M631.lean (revision 780a844, CC BY-NC 4.0).
private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private structure OrthoFrame (a₀ a₁ a₂ : E) : Prop where
  n0 : ⟪a₀, a₀⟫ = 1
  n1 : ⟪a₁, a₁⟫ = 1
  n2 : ⟪a₂, a₂⟫ = 1
  o01 : ⟪a₀, a₁⟫ = 0
  o02 : ⟪a₀, a₂⟫ = 0
  o12 : ⟪a₁, a₂⟫ = 0
  parseval : ∀ x y : E,
    ⟪a₀, x⟫ * ⟪a₀, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪a₂, x⟫ * ⟪a₂, y⟫ = ⟪x, y⟫

private lemma complete_from_one (x : E) (hx : ⟪x, x⟫ = 1) :
    ∃ u₁ u₂ : E, OrthoFrame x u₁ u₂ := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [inner_fin3] at hx; linarith
  by_cases h01 : x 0 ^ 2 + x 1 ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 ^ 2 = 1 := by linarith
    refine ⟨xyz 1 0 0, xyz 0 1 0, ⟨hx, ?_, ?_, ?_, ?_, ?_, fun y z => ?_⟩⟩
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; rw [hx0]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; rw [hx1]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      rw [hx0, hx1]; ring_nf; rw [hx2]; ring
  · have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨xyz (-x 1 / r) (x 0 / r) 0, xyz (-x 0 * x 2 / r) (-x 1 * x 2 / r) r,
      ⟨hx, ?_, ?_, ?_, ?_, ?_, fun y z => ?_⟩⟩
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; linarith [hr_sq]
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq, show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; ring_nf; rw [hr_sq]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [hr_sq]
      ring_nf
      rw [show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
      ring

-- A degree three circle bound. Each nonconstant Fourier mode sums to a square.
private lemma fourier_nonneg (S : Finset (Fin 7)) (z : Fin 7 → ℂ) (n : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, ((z i * conj (z j))^n).re := by
  have h := Complex.normSq_nonneg (∑ i ∈ S, z i^n)
  have e : ((∑ i ∈ S, z i^n)*conj (∑ i ∈ S, z i^n)).re =
      Complex.normSq (∑ i ∈ S,z i^n) := by
    rw [Complex.mul_conj,Complex.ofReal_re]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, map_pow] at e
  simp only [mul_pow]
  rw [Finset.sum_comm]
  exact e.ge.trans' h

private noncomputable def kernel (w : ℂ) : ℝ :=
  0.4694 + 0.926*(w^1).re + 0.655*(w^2).re + 0.25*(w^3).re

private lemma k_eq {w : ℂ} (hw : Complex.normSq w = 1) :
    kernel w = (w.re-0.29)*(w.re+0.8)^2 := by
  rw [Complex.normSq_apply] at hw
  unfold kernel
  simp only [pow_succ,Complex.mul_re,Complex.mul_im,
    pow_zero,one_mul]
  linear_combination (-0.655-0.75*w.re)*hw

private lemma circle_four (S : Finset (Fin 7)) (z : Fin 7 → ℂ)
    (hn : ∀ i ∈ S, Complex.normSq (z i)=1)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (z i*conj (z j)).re ≤ 0.29) :
    S.card ≤ 4 := by
  have h₁ : (∑ i ∈ S, ∑ j ∈ S, kernel (z i*conj (z j))) ≤
      ∑ i ∈ S, ∑ j ∈ S, if j=i then (2.3004 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hw : Complex.normSq (z i*conj (z j))=1 := by
      rw [Complex.normSq_mul,Complex.normSq_conj,hn i hi,hn j hj,one_mul]
    rw [k_eq hw]
    split_ifs with h
    · subst j
      rw [Complex.mul_conj,Complex.ofReal_re,hn i hi]
      norm_num
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb i hi j hj (Ne.symm h)))
        (sq_nonneg _)
  have h₂ : (∑ i ∈ S, ∑ j ∈ S, if j=i then (2.3004 : ℝ) else 0) =
      S.card * (2.3004 : ℝ) := by simp
  rw [h₂] at h₁
  simp only [kernel,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₁
  by_contra! h
  have hn' : (5:ℝ) ≤ S.card := by exact_mod_cast (by omega : 5 ≤ S.card)
  nlinarith only [h₁,hn',fourier_nonneg S z 1,fourier_nonneg S z 2,fourier_nonneg S z 3]

private noncomputable def plane (e w x : E) : ℂ := ⟨⟪e,x⟫,⟪w,x⟫⟩
private noncomputable def proj (e w x : E) : ℂ := plane e w x / (‖plane e w x‖ : ℂ)

private lemma planeSq {u e w : E} (hf : OrthoFrame u e w) (x : E) :
    Complex.normSq (plane e w x) = ⟪x,x⟫ - ⟪u,x⟫^2 := by
  rw [Complex.normSq_apply]
  change ⟪e,x⟫*⟪e,x⟫ + ⟪w,x⟫*⟪w,x⟫ = _
  linarith only [hf.parseval x x]

private lemma projSq {e w x : E} (h : 0 < Complex.normSq (plane e w x)) :
    Complex.normSq (proj e w x) = 1 := by
  rw [Complex.normSq_eq_norm_sq,proj,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (Complex.normSq_pos.mp h)),one_pow]

private lemma projDot {u e w x y : E} (hf : OrthoFrame u e w) :
    (proj e w x*conj (proj e w y)).re =
      (⟪x,y⟫-⟪u,x⟫*⟪u,y⟫)/(‖plane e w x‖*‖plane e w y‖) := by
  have he : ⟪x,y⟫-⟪u,x⟫*⟪u,y⟫ = (plane e w x*conj (plane e w y)).re := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    change _ = ⟪e,x⟫*⟪e,y⟫-⟪w,x⟫*(-⟪w,y⟫)
    linarith only [hf.parseval x y]
  rw [he,proj,proj,map_div₀,Complex.conj_ofReal,div_mul_div_comm,← Complex.ofReal_mul,
    Complex.div_ofReal_re]

private lemma selfDot {X : Points 7} (hc : Configuration X) (i : Fin 7) :
    ⟪X i,X i⟫=1 := by rw [real_inner_self_eq_norm_sq,hc.2,one_pow]

private lemma dotLe {X : Points 7} (hm : MaxLe X sevenCut) {i j : Fin 7} (h : i ≠ j) :
    ⟪X i,X j⟫ ≤ 0.222001 := by
  rcases lt_or_gt_of_ne h with h|h
  · have ht := hm _ _ h
    unfold sevenCut at ht
    linarith only [ht]
  · rw [real_inner_comm]
    have ht := hm _ _ h
    unfold sevenCut at ht
    linarith only [ht]

private lemma noOpp {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    {i j : Fin 7} (h : i ≠ j) : -1 < ⟪X i,X j⟫ := by
  by_contra! ht
  have he : X j = -X i := by
    rw [eq_neg_iff_add_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,← real_inner_self_eq_norm_sq]
    have hn := real_inner_self_nonneg (x := X j+X i)
    simp only [inner_add_left,inner_add_right,selfDot hc,real_inner_comm (X i) (X j)] at hn ⊢
    linarith only [ht,hn]
  obtain ⟨e,w,F⟩ := complete_from_one _ (selfDot hc i)
  let S := (Finset.univ.erase i).erase j
  have hs : S.card = 5 := by simp [S,h.symm]
  have hu (k : Fin 7) (hk : k ∈ S) : |⟪X i,X k⟫| ≤ 0.222001 := by
    simp [S] at hk
    have h₁ := dotLe hm (Ne.symm hk.1)
    rw [he,inner_neg_left] at h₁
    exact abs_le.mpr ⟨by linarith only [h₁],dotLe hm (Ne.symm hk.2)⟩
  have hv (k : Fin 7) (hk : k ∈ S) : 0.974 < ‖plane e w (X k)‖ := by
    have hd := planeSq F (X k)
    rw [Complex.normSq_eq_norm_sq,selfDot hc] at hd
    nlinarith only [hd,norm_nonneg (plane e w (X k)),
      sq_le_sq.mpr ((hu k hk).trans (le_abs_self _))]
  have h₁ (k : Fin 7) (hk : k ∈ S) : Complex.normSq (proj e w (X k)) = 1 := by
    apply projSq
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (by linarith [hv k hk]) _
  have h₂ (k : Fin 7) (hk : k ∈ S) (l : Fin 7) (hl : l ∈ S) (hkl : k ≠ l) :
      (proj e w (X k)*conj (proj e w (X l))).re ≤ 0.29 := by
    have hr := mul_le_mul (hv k hk).le (hv l hl).le (by norm_num) (norm_nonneg _)
    have hp := mul_le_mul (hu k hk) (hu l hl) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,abs_le] at hp
    rw [projDot F,div_le_iff₀ (by linarith only [hr])]
    linarith only [hr,hp.1,dotLe hm hkl]
  have hb := circle_four S (fun k => proj e w (X k)) h₁ h₂
  omega

private noncomputable def layer (X : Points 7) (i : Fin 7) (t : ℝ) :=
  Finset.univ.filter fun j => i ≠ j ∧ ⟪X i,X j⟫ = t

private lemma inLayer {X : Points 7} {i j : Fin 7} {t : ℝ} :
    j ∈ layer X i t ↔ i ≠ j ∧ ⟪X i,X j⟫ = t := by simp [layer]

private lemma layerPos {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    {i j : Fin 7} {t : ℝ} (hj : j ∈ layer X i t) : 0 < 1-t^2 := by
  obtain ⟨h,rfl⟩ := inLayer.mp hj
  nlinarith only [noOpp hc hm h,dotLe hm h]

private lemma layerNorm {X : Points 7} (hc : Configuration X)
    {i j : Fin 7} {e w : E} (hf : OrthoFrame (X i) e w) {t : ℝ} (hj : j ∈ layer X i t) :
    Complex.normSq (plane e w (X j)) = 1-t^2 := by
  rw [planeSq hf,selfDot hc,(inLayer.mp hj).2]

private lemma layerSize {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    {i : Fin 7} {e w : E} (hf : OrthoFrame (X i) e w) (t : ℝ) :
    (layer X i t).card ≤ 4 := by
  refine circle_four _ (fun j => proj e w (X j)) (fun j hj => projSq ?_) ?_
  · rw [layerNorm hc hf hj]
    exact layerPos hc hm hj
  intro j hj k hk hjk
  have h₁ := layerNorm hc hf hj
  have h₂ := layerNorm hc hf hk
  rw [Complex.normSq_eq_norm_sq] at h₁ h₂
  have hn : ‖plane e w (X j)‖ = ‖plane e w (X k)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h₁.trans h₂.symm)
  rw [projDot hf,hn,← sq,h₂,(inLayer.mp hj).2,(inLayer.mp hk).2,
    div_le_iff₀ (layerPos hc hm hj)]
  linarith only [dotLe hm hjk,sq_nonneg t]

private lemma triple {a b c l : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Complex.normSq a = r) (hb : Complex.normSq b = r)
    (hc : Complex.normSq c = r) (hs : a+b+c=0) (hl : l^2+l+1 = 0) :
    l*a=b ∨ l*a=c := by
  have h : (r:ℂ)*(a*b+a*c+b*c) = 0 := by
    have he := congrArg (starRingEnd ℂ) hs
    rw [map_add,map_add,map_zero] at he
    calc
      _ = a*b*c * (conj a+conj b+conj c) := by
        have h₁ := Complex.mul_conj a
        have h₂ := Complex.mul_conj b
        have h₃ := Complex.mul_conj c
        rw [ha] at h₁
        rw [hb] at h₂
        rw [hc] at h₃
        linear_combination -b*c*h₁ -a*c*h₂ -a*b*h₃
      _ = 0 := by rw [he,mul_zero]
  have h' := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  have ht : (l*a-b)*(l*a-c) = 0 := by
    linear_combination a^2*hl - (l+1)*a*hs + h'
  simpa only [mul_eq_zero,sub_eq_zero] using ht

private lemma quadruple {a b c d : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Complex.normSq a = r) (hb : Complex.normSq b = r)
    (hc : Complex.normSq c = r) (hd : Complex.normSq d = r) (hs : a+b+c+d=0) :
    -a=b ∨ -a=c ∨ -a=d := by
  have h : (r:ℂ)*(a*b*c+a*b*d+a*c*d+b*c*d) = 0 := by
    have he := congrArg (starRingEnd ℂ) hs
    rw [map_add,map_add,map_add,map_zero] at he
    calc
      _ = a*b*c*d*(conj a+conj b+conj c+conj d) := by
        have h₁ := Complex.mul_conj a
        have h₂ := Complex.mul_conj b
        have h₃ := Complex.mul_conj c
        have h₄ := Complex.mul_conj d
        rw [ha] at h₁
        rw [hb] at h₂
        rw [hc] at h₃
        rw [hd] at h₄
        linear_combination -b*c*d*h₁ -a*c*d*h₂ -a*b*d*h₃ -a*b*c*h₄
      _ = 0 := by rw [he,mul_zero]
  have h' := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  have ht : (a+b)*((a+c)*(a+d)) = 0 := by
    linear_combination a^2*hs + h'
  simpa only [mul_eq_zero,neg_eq_iff_add_eq_zero] using ht

private lemma layerSym {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    {i j : Fin 7} {e w : E} (hf : OrthoFrame (X i) e w) {t : ℝ} (hj : j ∈ layer X i t)
    (hs : ∑ a ∈ layer X i t, plane e w (X a)=0) (l : ℂ)
    (hl : if (layer X i t).card=3 then l^2+l+1=0 else l = -1) :
    ∃ a ∈ layer X i t, l * plane e w (X j)=plane e w (X a) := by
  let z := fun a => plane e w (X a)
  let S := (layer X i t).erase j
  have he : (layer X i t).card = S.card+1 := (Finset.card_erase_add_one hj).symm
  have hc' : S.card ≤ 3 := by have := layerSize hc hm hf t; omega
  have hz : z j + ∑ a ∈ S,z a=0 := (Finset.add_sum_erase _ z hj).trans hs
  have hr := layerPos hc hm hj
  have hjn : Complex.normSq (z j) = 1-t^2 := layerNorm hc hf hj
  have hS : S ⊆ layer X i t := Finset.erase_subset _ _
  have h₁ (a) (ha : a ∈ S) : Complex.normSq (z a) = 1-t^2 := layerNorm hc hf (hS ha)
  change ∃ a ∈ layer X i t, l*z j=z a
  rcases (by omega : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3) with h|h|h|h
  · rw [Finset.card_eq_zero.mp h,Finset.sum_empty,add_zero] at hz
    rw [hz,map_zero] at hjn
    linarith
  · rw [ite_eq_right (by omega)] at hl
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
    refine ⟨a,hS (by simp [ha]),?_⟩
    rw [ha,Finset.sum_singleton] at hz
    rw [hl,neg_one_mul,neg_eq_iff_add_eq_zero]
    exact hz
  · rw [ite_eq_left (by omega)] at hl
    obtain ⟨a,b,hab,he'⟩ := Finset.card_eq_two.mp h
    have ha : a ∈ S := by simp [he']
    have hb : b ∈ S := by simp [he']
    rw [he',Finset.sum_pair hab,← add_assoc] at hz
    rcases triple hr hjn (h₁ _ ha) (h₁ _ hb) hz hl with h'|h'
    · exact ⟨a,hS ha,h'⟩
    · exact ⟨b,hS hb,h'⟩
  · rw [ite_eq_right (by omega)] at hl
    obtain ⟨a,b,c,hab,hac,hbc,he'⟩ := Finset.card_eq_three.mp h
    have ha : a ∈ S := by simp [he']
    have hb : b ∈ S := by simp [he']
    have hcc : c ∈ S := by simp [he']
    rw [he',Finset.sum_insert (by simp [hab,hac]),Finset.sum_pair hbc,← add_assoc,← add_assoc] at hz
    rw [hl,neg_one_mul]
    rcases quadruple hr hjn (h₁ _ ha) (h₁ _ hb) (h₁ _ hcc) hz with h'|h'|h'
    · exact ⟨a,hS ha,h'⟩
    · exact ⟨b,hS hb,h'⟩
    · exact ⟨c,hS hcc,h'⟩

private lemma nontrivialLayer {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    {i : Fin 7} {e w : E} (hf : OrthoFrame (X i) e w) {t : ℝ}
    (h : (layer X i t).Nonempty) (hs : ∑ a ∈ layer X i t,plane e w (X a)=0) :
    2 ≤ (layer X i t).card := by
  have hn := Finset.card_pos.mpr h
  by_contra! hh
  obtain ⟨j,he⟩ := Finset.card_eq_one.mp (by omega : (layer X i t).card=1)
  have hj : j ∈ layer X i t := by rw [he]; simp
  have hpos := layerPos hc hm hj
  have heq := layerNorm hc hf hj
  rw [he,Finset.sum_singleton] at hs
  rw [hs,map_zero] at heq
  linarith

private lemma layerTriple {X : Points 7} {i : Fin 7}
    (hc : ∀ t, (layer X i t).Nonempty → 2 ≤ (layer X i t).card)
    {t : ℝ} (ht : (layer X i t).card=3) {s : ℝ} (hs : (layer X i s).Nonempty) :
    (layer X i s).card=3 := by
  by_cases he : t=s
  · exact he ▸ ht
  let A := (Finset.univ.erase i) \ layer X i t
  have hA : A.card=3 := by
    rw [Finset.card_sdiff_of_subset (by
      intro j hj
      simp [(inLayer.mp hj).1.symm] : layer X i t ⊆ Finset.univ.erase i),ht]
    simp
  have hB (u : ℝ) (hu : t ≠ u) : layer X i u ⊆ A := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := inLayer.mp hj
    exact Finset.mem_sdiff.mpr ⟨by simp [h₁.symm],fun h => hu ((inLayer.mp h).2.symm.trans h₂)⟩
  have hS := hB _ he
  have hl := hc _ hs
  have hp := Finset.card_le_card hS
  by_contra h
  have hd : (A \ layer X i s).card=1 := by rw [Finset.card_sdiff_of_subset hS]; omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (A \ layer X i s).card by omega)
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨hj₃,hj₄⟩ := Finset.mem_sdiff.mp hj₁
  have hi : i ≠ j := (Finset.mem_erase.mp hj₃).1.symm
  let u := ⟪X i,X j⟫
  have hu : t ≠ u := fun h => hj₄ (inLayer.mpr ⟨hi,h.symm⟩)
  have hv : s ≠ u := fun h => hj₂ (inLayer.mpr ⟨hi,h.symm⟩)
  have hn := hc u ⟨j,inLayer.mpr ⟨hi,rfl⟩⟩
  have hu' : layer X i u ⊆ A \ layer X i s := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨hB _ hu ha,fun h => hv
      ((inLayer.mp h).2.symm.trans (inLayer.mp ha).2)⟩
  have hl' := Finset.card_le_card hu'
  omega

private noncomputable def spin (u e w : E) (l : ℂ) (x : E) : E :=
  ⟪u,x⟫ • u + (l*plane e w x).re • e + (l*plane e w x).im • w

private lemma spinAxis {u e w : E} (hf : OrthoFrame u e w) (l : ℂ) (x : E) :
    ⟪u,spin u e w l x⟫ = ⟪u,x⟫ := by
  simp only [spin,inner_add_right,real_inner_smul_right,hf.o01,hf.o02,hf.n0,mul_one,mul_zero,add_zero]

private lemma spinPlane {u e w : E} (hf : OrthoFrame u e w) (l : ℂ) (x : E) :
    plane e w (spin u e w l x) = l*plane e w x := by
  have h₁ : ⟪e,u⟫=0 := by rw [real_inner_comm,hf.o01]
  have h₂ : ⟪w,u⟫=0 := by rw [real_inner_comm,hf.o02]
  have h₃ : ⟪w,e⟫=0 := by rw [real_inner_comm,hf.o12]
  apply Complex.ext
  · change ⟪e,spin u e w l x⟫ = _
    simp only [spin,inner_add_right,real_inner_smul_right,hf.n1,hf.o12,h₁,mul_zero,mul_one,
      zero_add,add_zero]
  · change ⟪w,spin u e w l x⟫ = _
    simp only [spin,inner_add_right,real_inner_smul_right,hf.n2,h₂,h₃,mul_zero,mul_one,zero_add]

private lemma coords_unique {u e w : E} (hf : OrthoFrame u e w) {x y : E}
    (h₁ : ⟪u,x⟫=⟪u,y⟫) (h₂ : plane e w x=plane e w y) : x=y := by
  have ha : ⟪e,x⟫=⟪e,y⟫ := congrArg Complex.re h₂
  have hb : ⟪w,x⟫=⟪w,y⟫ := congrArg Complex.im h₂
  apply ext_inner_left ℝ
  intro z
  rw [← hf.parseval z x,← hf.parseval z y,h₁,ha,hb]

private lemma spinOrth {u e w : E} (hf : OrthoFrame u e w)
    {l : ℂ} (hl : Complex.normSq l=1) :
    ∃ Q : O, (Q : E → E)=spin u e w l := by
  let T : E →ₗᵢ[ℝ] E :=
    { toFun := spin u e w l
      map_add' := by
        intro x y
        apply coords_unique hf
        · rw [spinAxis hf,inner_add_right,inner_add_right,spinAxis hf,spinAxis hf]
        · have hadd (x y : E) : plane e w (x+y)=plane e w x+plane e w y :=
            Complex.ext (inner_add_right _ _ _) (inner_add_right _ _ _)
          rw [spinPlane hf,hadd,hadd,spinPlane hf,spinPlane hf,mul_add]
      map_smul' := by
        intro c x
        change spin u e w l (c • x)=c • spin u e w l x
        apply coords_unique hf
        · rw [spinAxis hf,real_inner_smul_right,real_inner_smul_right,spinAxis hf]
        · have hmul (x : E) : plane e w (c • x)=(c:ℂ) * plane e w x := by
            apply Complex.ext <;> simp [plane,real_inner_smul_right]
          rw [spinPlane hf,hmul,hmul,spinPlane hf,mul_left_comm]
      norm_map' := by
        intro x
        have he := planeSq hf (spin u e w l x)
        rw [spinPlane hf,Complex.normSq_mul,hl,one_mul,planeSq hf,spinAxis hf,
          real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
        change ‖spin u e w l x‖ = ‖x‖
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [he]) }
  exact ⟨T.toLinearIsometryEquiv rfl,rfl⟩

private lemma someSpin {X : Points 7} {i : Fin 7}
    (hc : ∀ t, (layer X i t).Nonempty → 2 ≤ (layer X i t).card) :
    ∃ l : ℂ, Complex.normSq l = 1 ∧ l ≠ 1 ∧
      ∀ t, (layer X i t).Nonempty → if (layer X i t).card=3 then l^2+l+1=0 else l = -1 := by
  by_cases h : ∃ t, (layer X i t).card=3
  · obtain ⟨t,ht⟩ := h
    let l : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
    have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    refine ⟨l,?_,?_,?_⟩
    · rw [Complex.normSq_apply]
      change (-1/2:ℝ)*(-1/2)+(Real.sqrt 3/2)*(Real.sqrt 3/2)=1
      linarith only [he]
    · intro hl
      have hh : (-1/2:ℝ)=1 := congrArg Complex.re hl
      norm_num at hh
    · intro s hs
      rw [ite_eq_left (layerTriple hc ht hs)]
      apply Complex.ext <;> simp [l,sq,Complex.mul_re,Complex.mul_im] <;> linarith only [he]
  · push Not at h
    refine ⟨-1,by simp,by norm_num,fun s _ => ?_⟩
    rw [ite_eq_right (h s)]

private lemma noCenter {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    (ht : Trivial X) {i : Fin 7} {e w : E} (hf : OrthoFrame (X i) e w)
    (hs : ∀ t, ∑ j ∈ layer X i t,plane e w (X j)=0) : False := by
  obtain ⟨l,hl,hl',hu⟩ := someSpin
    (fun t h => nontrivialLayer hc hm hf h (hs t))
  obtain ⟨Q,hQ⟩ := spinOrth hf hl
  have hex (j : Fin 7) : ∃ k, Q (X j)=X k := by
    rw [hQ]
    by_cases h : i=j
    · subst j
      refine ⟨i,coords_unique hf (spinAxis hf _ _) ?_⟩
      have hz : plane e w (X i)=0 := by
        apply Complex.ext
        · change ⟪e,X i⟫=0
          rw [real_inner_comm,hf.o01]
        · change ⟪w,X i⟫=0
          rw [real_inner_comm,hf.o02]
      rw [spinPlane hf,hz,mul_zero]
    · have hj : j ∈ layer X i ⟪X i,X j⟫ := inLayer.mpr ⟨h,rfl⟩
      obtain ⟨a,ha,he⟩ := layerSym hc hm hf hj (hs _) l (hu _ ⟨j,hj⟩)
      exact ⟨a,coords_unique hf (by rw [spinAxis hf,(inLayer.mp ha).2]) (by rw [spinPlane hf,he])⟩
  choose σ hσ using hex
  have hinj : Function.Injective σ := by
    intro j k he
    apply hc.1
    apply Q.injective
    rw [hσ,hσ,he]
  have hp : Preserves X Q := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨σ j,(hσ j).symm⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨k,rfl⟩ := Finite.surjective_of_injective hinj j
      exact ⟨X k,⟨k,rfl⟩,hσ k⟩
  have hg : (Q : E → E) ∈ FullGroup X := ⟨⟨Q,rfl⟩,hp⟩
  rw [ht,Set.mem_singleton_iff,hQ] at hg
  have he := spinPlane hf l e
  rw [hg,id_eq] at he
  have hn : plane e w e=1 := by
    apply Complex.ext
    · exact hf.n1
    · change ⟪w,e⟫=0
      rw [real_inner_comm,hf.o12]
  rw [hn,mul_one] at he
  exact hl' he.symm

private noncomputable def kick (i : Fin 7) (d : E) : Points 7 :=
  fun j => if j=i then d else 0

private lemma tangentKick {X : Points 7} {i : Fin 7} {d : E} (h : ⟪X i,d⟫=0) :
    Tangent X (kick i d) := by
  intro j
  by_cases h₁ : j=i
  · subst j; simpa [kick] using h
  · simp [kick,h₁]

private lemma groupedKick (X : Points 7) (i : Fin 7) (d : E) (t : ℝ) :
    groupedD X (kick i d) t = ∑ j ∈ layer X i t, ⟪d,X j⟫ := by
  unfold groupedD edgeD
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_add_distrib),Finset.sum_add_distrib]
  let A := fun a b : Fin 7 => if a < b ∧ ⟪X a,X b⟫=t then ⟪d,X b⟫ else 0
  let B := fun a b : Fin 7 => if a < b ∧ ⟪X a,X b⟫=t then ⟪d,X a⟫ else 0
  have h₁ : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b ∧ ⟪X a,X b⟫=t),
      ⟪kick i d a,X b⟫) = ∑ b, A i b := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_filter]
      simp only [kick,ite_true,A]
    · intro a _ h
      simp [kick,h]
    · simp
  have h₂ : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b ∧ ⟪X a,X b⟫=t),
      ⟪X a,kick i d b⟫) = ∑ a, B a i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter, Finset.sum_eq_single i]
    · simp only [kick,ite_true,B,real_inner_comm d (X a)]
    · intro b _ h
      simp [kick,h]
    · simp
  rw [h₁,h₂,← Finset.sum_add_distrib,layer,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [A,B]
  rw [real_inner_comm (X j) (X i)]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,h.ne]
  · subst j; simp
  · simp [h,h.not_gt,h.ne']

private lemma someKick {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    (ht : Trivial X) (i : Fin 7) :
    ∃ d : E, ⟪X i,d⟫=0 ∧ groupedD X (kick i d) ≠ 0 := by
  by_contra! h
  obtain ⟨e,w,hf⟩ := complete_from_one _ (selfDot hc i)
  apply noCenter hc hm ht hf
  intro t
  have hx := congrFun (h e hf.o01) t
  have hy := congrFun (h w hf.o02) t
  rw [groupedKick] at hx hy
  apply Complex.ext
  · rw [Complex.re_sum]
    exact hx
  · rw [Complex.im_sum]
    exact hy

private def Matching (X : Points 7) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → ⟪X i,X j⟫ < -391/500 → ⟪X i,X k⟫ < -391/500 → j=k

private lemma matching {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut) :
    Matching X := by
  intro i j k hij hik hj hk
  by_contra hjk
  have hr := real_inner_self_nonneg (x := (1.564:ℝ) • X i + X j + X k)
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    selfDot hc,real_inner_comm (X i) (X j),real_inner_comm (X i) (X k),
    real_inner_comm (X j) (X k)] at hr
  linarith only [hr,dotLe hm hjk,hj,hk]

private lemma unmatched {X : Points 7} (hm : Matching X) :
    ∃ i, ∀ j, i ≠ j → -391/500 ≤ ⟪X i,X j⟫ := by
  by_contra! h
  choose f hf using h
  have hinv : Function.Involutive f := by
    intro i
    exact hm _ _ _ (hf (f i)).1 (hf i).1.symm (hf (f i)).2
      (by rw [real_inner_comm]; exact (hf i).2)
  have hi : f^[2^1] = id := by
    funext i
    exact hinv i
  have inst : IsEmpty (Function.fixedPoints f) :=
    ⟨fun x => (hf x.1).1 (Eq.symm x.property)⟩
  have he := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hi
  rw [Fintype.card_fin,Fintype.card_of_isEmpty] at he
  exact (by decide : ¬ Nat.ModEq 2 7 0) he

private lemma killExtreme {X : Points 7} {i : Fin 7} (d : E) {t : ℝ}
    (h : ∀ j, i ≠ j → ⟪X i,X j⟫ ≠ t) : groupedD X (kick i d) t = 0 := by
  rw [groupedKick]
  have he : layer X i t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    exact h j (inLayer.mp hj).1 (inLayer.mp hj).2
  rw [he,Finset.sum_empty]

private noncomputable def extreme (X : Points 7) := InnerValues X ∩ Set.Iio (-391/500)

private lemma finiteExtreme (X : Points 7) : (extreme X).Finite := by
  have h : (InnerValues X).Finite := by
    apply (Set.finite_range (fun p : Fin 7 × Fin 7 => ⟪X p.1,X p.2⟫)).subset
    rintro t ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  exact h.inter_of_left _

private lemma extremeKick {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    (M : Matching X) (t : extreme X) :
    ∃ v : Points 7, Tangent X v ∧ groupedD X v t ≠ 0 ∧
      ∀ s : extreme X, t ≠ s → groupedD X v s = 0 := by
  obtain ⟨⟨i,j,hij,he⟩,ht⟩ := t.property
  let d := X j - (t : ℝ) • X i
  have h₀ : ⟪X i,d⟫=0 := by
    rw [show d=X j - (t : ℝ) • X i by rfl,inner_sub_right,real_inner_smul_right,
      selfDot hc,mul_one,he,sub_self]
  have hj : j ∈ layer X i t := inLayer.mpr ⟨hij.ne,he.symm⟩
  have hx : ⟪X i,X j⟫ < -391/500 := he ▸ ht
  refine ⟨kick i d,tangentKick h₀,?_,?_⟩
  · have hl : layer X i t={j} := by
      apply Finset.ext
      intro k
      rw [Finset.mem_singleton]
      constructor
      · intro h
        exact M i k j (inLayer.mp h).1 hij.ne (by rw [(inLayer.mp h).2]; exact ht) hx
      · rintro rfl; exact hj
    rw [groupedKick,hl,Finset.sum_singleton]
    have hpos := layerPos hc hm hj
    unfold d
    rw [inner_sub_left,real_inner_smul_left,selfDot hc,← he]
    linarith only [hpos]
  · intro s hts
    apply killExtreme
    intro k hk h
    have e := M i k j hk hij.ne (by rw [h]; exact s.property.2) hx
    exact hts (Subtype.ext (he.trans (by rw [e] at h; exact h)))

private lemma rankLower {X : Points 7} (hc : Configuration X) (hm : MaxLe X sevenCut)
    (ht : Trivial X) (M : Matching X) : EdgeRank X ((extreme X).ncard+1) := by
  classical
  let _ := (finiteExtreme X).fintype
  obtain ⟨j,hj⟩ := unmatched M
  obtain ⟨d,hd,hn⟩ := someKick hc hm ht j
  choose v hv using extremeKick hc hm M
  let V : Option (extreme X) → Points 7 := fun q => q.elim (kick j d) v
  have hV (q : Option (extreme X)) : Tangent X (V q) := by
    cases q with
    | none => exact tangentKick hd
    | some q => exact (hv q).1
  have hL : LinearIndependent ℝ (fun i => groupedD X (V i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    change g none • groupedD X (kick j d) + ∑ t, g (some t) • groupedD X (v t) = 0 at hg
    have hg' (t : extreme X) : g (some t)=0 := by
      have h₁ := congrFun hg (t : ℝ)
      have h₂ : groupedD X (kick j d) t=0 := by
        apply killExtreme
        intro i hi e
        exact (hj i hi).not_gt (e ▸ t.property.2)
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h₂,mul_zero,
        zero_add,Pi.zero_apply] at h₁
      rw [Finset.sum_eq_single t] at h₁
      · exact (mul_eq_zero.mp h₁).resolve_right (hv t).2.1
      · intro s _ h
        rw [(hv s).2.2 t h,mul_zero]
      · simp
    intro q
    cases q with
    | none =>
      simp only [hg',zero_smul,Finset.sum_const_zero,add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hn
    | some t => exact hg' t
  have hcard : Fintype.card (Option (extreme X))=(extreme X).ncard+1 := by
    rw [Fintype.card_option,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨V ∘ e,fun i => hV (e i),hL.comp e e.injective⟩

private lemma rankMono {X : Points 7} {a b : ℕ} (h : a ≤ b) (hb : EdgeRank X b) :
    EdgeRank X a := by
  obtain ⟨v,hv,h⟩ := hb
  exact ⟨v ∘ Fin.castLE ‹a ≤ b›,fun i => hv _,h.comp _ (Fin.castLE_injective _)⟩

end M634Work
open M634Work

theorem verifiedM634 (hM633 : M633) : M634 := by
  intro X hc hm ht
  have M := matching hc hm
  have h := rankLower hc hm ht M
  refine ⟨M,h,rankMono ?_ h⟩
  obtain ⟨i,j,hij,he⟩ := hM633 X hc hm
  have hn : 0 < (extreme X).ncard :=
    (Set.ncard_pos (finiteExtreme X)).mpr ⟨_,⟨i,j,hij,rfl⟩,he⟩
  omega

end Sphere.Proofs
