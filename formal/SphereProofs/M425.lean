import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M425Work

private lemma twice (Z : Points 8) (f : ℝ → ℝ) :
    2 * Energy (dot f) Z = ∑ i, ∑ j, if i = j then 0 else f ⟪Z i,Z j⟫ := by
  let g := fun i j : Fin 8 => if i < j then f ⟪Z i,Z j⟫ else 0
  have e : Energy (dot f) Z = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) Z = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs; rw [e]
  conv_lhs => rhs; rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (Z i) (Z j)]

private lemma invariant {X Y : Points 8} (he : shape X = shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff X Y).mp he
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [twice,twice]
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
  simp only [h,Q.inner_map_map,σ.injective.eq_iff]

private lemma moment3 {X : Points 8} (hx : UnitPoints X) :
    2 * moment X 3 = cubeNorm X - 8 := by
  rw [moment,twice]
  have eq (i j : Fin 8) :
      (if i = j then 0 else ⟪X i,X j⟫^3) = dGram X i j ^ 3 - if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j; simp [dGram,hx i]
    · simp [h,dGram]
  simp_rw [eq]
  simp [Finset.sum_sub_distrib,cubeNorm]

private noncomputable def T (X : Points 8) (a b c : Fin 3) :=
  ∑ i, X i a * X i b * X i c

private lemma cube (X : Points 8) :
    cubeNorm X = ∑ a, ∑ b, ∑ c, (T X a b c)^2 := by
  let u := fun (a b c : Fin 3) (i : Fin 8) => X i a * X i b * X i c
  have eq (i j : Fin 8) :
      dGram X i j ^ 3 = ∑ a, ∑ b, ∑ c, u a b c i * u a b c j := by
    simp only [dGram,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,pow_succ,pow_zero,one_mul,
      Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    unfold u
    ring
  have move (g : Fin 8 → Fin 8 → Fin 3 → ℝ) :
      (∑ i, ∑ j, ∑ a, g i j a) = ∑ a, ∑ i, ∑ j, g i j a := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 3))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  unfold cubeNorm
  simp_rw [eq]
  rw [move]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [move]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [move]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [T,u,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

/-- Contract just the last two indices. This coarser trace estimate already
    suffices for the fourth Newton coefficient. -/
private lemma traceBound {X : Points 8} (hx : UnitPoints X) :
    ‖∑ i, X i‖^2 ≤ 3 * cubeNorm X := by
  have e (i : Fin 8) : ∑ a, X i a * X i a = 1 := by
    simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,hx i,one_pow] using
      (real_inner_self_eq_norm_sq (X i))
  have tr (a : Fin 3) : (∑ i, X i) a = ∑ b, T X a b b := by
    unfold T
    rw [Finset.sum_comm]
    simp only [WithLp.ofLp_sum,Finset.sum_apply,mul_assoc,←Finset.mul_sum,e,mul_one]
  rw [←real_inner_self_eq_norm_sq,cube,Finset.mul_sum]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [tr,←sq]
  have h : ∑ b, (T X a b b)^2 ≤ ∑ b, ∑ c, (T X a b c)^2 :=
    Finset.sum_le_sum fun b _ => Finset.single_le_sum
      (f := fun c => (T X a b c)^2) (fun c _ => sq_nonneg _) (Finset.mem_univ b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3))
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (T X a 0 0 - T X a 1 1),sq_nonneg (T X a 1 1 - T X a 2 2),
    sq_nonneg (T X a 0 0 - T X a 2 2)]

private lemma heights (X : Points 8) :
    1/4 ≤ sqMin ∧ sqMin ≤ frameH X ∧ frameH X ≤ 1/3 := by
  have hr : 1 ≤ Real.sqrt 2 := (Real.le_sqrt zero_le_one (by norm_num)).mpr (by norm_num)
  have hl : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hs : sqMin ≤ 1/3 := by
    rw [sqMin,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_,le_max_left _ _,max_le hs (sub_le_self _ (by positivity))⟩
  rw [sqMin,le_div_iff₀ (by positivity)]
  linarith

private lemma unit {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) : UnitPoints (antiprism h) := by
  have pp (z a : ℝ) (hz : z^2 = h) : ‖polar z a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial]
    let r := Real.sqrt (1-z^2)
    change r*Real.cos a*(r*Real.cos a) + r*Real.sin a*(r*Real.sin a) + z*z = _
    have hs : r^2 = 1-z^2 := Real.sq_sqrt (by linarith)
    linear_combination r^2 * Real.sin_sq_add_cos_sq a + hs
  intro i
  unfold antiprism
  split_ifs <;> apply pp <;> simp [Real.sq_sqrt hl]

private lemma frameEval (h : ℝ) :
    frameW (Real.sqrt 96 * (1/3-h)) = fourthRaw h := by
  have he : Real.sqrt 96 = 4 * Real.sqrt 6 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  have ha : frameA (Real.sqrt 96 * (1/3-h)) =
      16/15 - 16/7*(1/3-h) - 12*(1/3-h)^2 := by
    unfold frameA
    rw [mul_pow,Real.sq_sqrt (by norm_num),he]
    have hr : 0 < Real.sqrt 6 := by positivity
    field_simp
    ring
  rw [frameW,ha,mul_pow,Real.sq_sqrt (by norm_num)]
  unfold fourthRaw
  ring

private lemma offsets (X : Points 8) :
    let g := Real.sqrt (frameError X)
    let b := Real.sqrt 96*(1/3-sqMin)
    min g b = Real.sqrt 96 * (1/3-frameH X) ∧
    frameError X - 96*(1/3-frameH X)^2 = max 0 (g^2-b^2) := by
  intro g b
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr
    ((heights X).2.1.trans (heights X).2.2))
  have hr : 0 < Real.sqrt 96 := by positivity
  have h : min g b = Real.sqrt 96 * (1/3-frameH X) := by
    rcases le_total g b with h | h
    · have hs : g / Real.sqrt 96 ≤ 1/3 - sqMin := (div_le_iff₀' hr).mpr h
      rw [min_eq_left h,frameH,max_eq_right (show sqMin ≤ 1/3-g/Real.sqrt 96 by linarith),
        sub_sub_cancel,mul_div_cancel₀ _ hr.ne']
    · have hs : 1/3 - sqMin ≤ g / Real.sqrt 96 := (le_div_iff₀' hr).mpr h
      rw [min_eq_right h,frameH,max_eq_left (show 1/3-g/Real.sqrt 96 ≤ sqMin by linarith)]
  have he : g^2 = frameError X := Real.sq_sqrt (by unfold frameError; positivity)
  refine ⟨h,?_⟩
  have hm := congrArg (fun t : ℝ => t^2) h
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at hm
  rw [←hm,←he]
  rcases le_total g b with hl | hl
  · rw [min_eq_left hl,sub_self,max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hg hl 2))]
  · rw [min_eq_right hl,max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ hb hl 2))]

private lemma poly (X Y : Points 8) (f : ℝ → ℝ) (a b c d e : ℝ)
    (hf : ∀ t, f t = a + b*t^1 + c*t^2 + d*t^3 + e*t^4) :
    Energy (dot f) X - Energy (dot f) Y =
      b * (moment X 1 - moment Y 1) + c * (moment X 2 - moment Y 2) +
      d * (moment X 3 - moment Y 3) + e * (moment X 4 - moment Y 4) := by
  simp only [moment,Energy,dot,hf,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

private lemma newton (X Y : Points 8) (h : ℝ) :
    let u := h+(1-h)/Real.sqrt 2
    let v := 1-2*h
    let D := fun k => moment X k - moment Y k
    let L := fun j => Energy (dot (newtonFour h j)) X - Energy (dot (newtonFour h j)) Y
    L 1 = D 1 ∧ L 2 = 2*u*D 1+D 2 ∧
    L 3 = (u^2+2*u*v)*D 1 + (2*u+v)*D 2 + D 3 ∧
    L 4 = 2*u*v*(u+v)*D 1+(u^2+4*u*v+v^2)*D 2 + 2*(u+v)*D 3 + D 4 := by
  intro u v D L
  have eq (j : ℕ) (t : ℝ) : newtonFour h j t = (t+u)^(min j 2) * (t+v)^(j-2) := by
    unfold newtonFour u v
    rw [add_assoc,show t-(2*h-1) = t+(1-2*h) by ring]
  refine ⟨?_,?_,?_,?_⟩
  · simpa using poly X Y (newtonFour h 1) u 1 0 0 0
      (fun t => by rw [eq]; norm_num; ring)
  · simpa using poly X Y (newtonFour h 2) (u^2) (2*u) 1 0 0
      (fun t => by rw [eq]; norm_num; ring)
  · simpa using poly X Y (newtonFour h 3) (u^2*v) (u^2+2*u*v) (2*u+v) 1 0
      (fun t => by rw [eq]; norm_num; ring)
  · simpa using poly X Y (newtonFour h 4) (u^2*v^2) (2*u*v*(u+v))
      (u^2+4*u*v+v^2) (2*(u+v)) 1 (fun t => by rw [eq]; norm_num; ring)

private lemma coeffs (h : ℝ) (hl : 1/4 ≤ h) (hu : h ≤ 1/3) :
    let u := h+(1-h)/Real.sqrt 2
    let v := 1-2*h
    0 < u ∧ 0 < v ∧ 1/4 ≤ u*v ∧ 17/15 ≤ u+v ∧ 1 ≤ u^2+4*u*v+v^2 := by
  intro u v
  have hh : (1-h)*(7/10) ≤ (1-h)/Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    have h2 : Real.sqrt 2 ≤ 10/7 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  have h1 : 3/4 ≤ u := by unfold u; linarith
  have h2 : 1/3 ≤ v := by unfold v; linarith
  have hp : 1/4 ≤ u*v := by
    linarith only [mul_le_mul h1 h2 (by norm_num) (by linarith)]
  refine ⟨by linarith,by linarith,hp,?_,?_⟩
  · unfold u v; linarith
  · linarith [sq_nonneg u,sq_nonneg v]

private lemma loss (u v s r δ x : ℝ)
    (huv : 1/4 ≤ u*v) (hsum : 17/15 ≤ u+v) (hquad : 1 ≤ u^2+4*u*v+v^2)
    (hs : 0 ≤ s) (hr : s ≤ 3*r) (hd : 0 ≤ δ)
    (hx : -x ≤ 0.9 * (s + (r-3*s/5)) + 0.1*δ) :
    let L := 2*u*v*(u+v)*(s/2)+(u^2+4*u*v+v^2)*(δ/2) + 2*(u+v)*(r/2) + x
    0 ≤ L ∧ (L = 0 → s = 0 ∧ r = 0 ∧ δ = 0 ∧ x = 0) := by
  intro L
  have b := mul_le_mul huv hsum (by norm_num) (by linarith)
  have b₁ := mul_le_mul_of_nonneg_right b hs
  have b₂ := mul_le_mul_of_nonneg_right hquad hd
  have b₃ := mul_le_mul_of_nonneg_right hsum (show 0 ≤ r by linarith)
  have bound : s/900 + 2*δ/5 + (3*r-s)*7/90 ≤ L := by
    unfold L
    linarith only [b₁,b₂,b₃,hx]
  refine ⟨by linarith only [bound,hs,hr,hd],fun e => ?_⟩
  have h₁ : s = 0 := by linarith only [bound,hs,hr,hd,e]
  have h₂ : r = 0 := by linarith only [bound,hs,hr,hd,e,h₁]
  have h₃ : δ = 0 := by linarith only [bound,hs,hr,hd,e]
  refine ⟨h₁,h₂,h₃,?_⟩
  simpa [L,h₁,h₂,h₃] using e

private lemma identify (h : ℝ) : antiprism h = squarePair h (Real.pi/4) := by
  funext i
  unfold antiprism squarePair
  split_ifs with hi
  · rfl
  · rw [Nat.cast_sub (le_of_not_gt hi),Nat.cast_ofNat]

private lemma recover (hM421 : M421) (hM422 : M422) {X : Points 8} (hx : Configuration X)
    (hs : ‖∑ i, X i‖^2 = 0)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → moment X k - moment (antiprism (frameH X)) k = 0) :
    shape X = shape (antiprism (frameH X)) := by
  let h := frameH X
  have he : sharedH X sqMin = h := by
    unfold sharedH hStar h frameH
    rw [hs,zero_add,Real.sqrt_div (by unfold frameError; positivity)]
  have e := (hM421 X hx).2
  rw [he] at e
  have h₄ : shiftSum X 4 = shiftSum (antiprism h) 4 := by
    have z := poly X (antiprism h) (fun t => (1+t)^4) 1 4 6 4 1 (fun _ => by ring)
    rw [hm 1 le_rfl (by decide),hm 2 (by decide) (by decide),hm 3 (by decide) (by decide),
      hm 4 (by decide) le_rfl] at z
    exact sub_eq_zero.mp (by simpa [shiftSum] using z)
  obtain ⟨θ,hθ,hθ',hs'⟩ := e h₄.symm
  obtain ⟨hmin,hl,hu⟩ := heights X
  have eq := (hM422 h θ (by unfold h; linarith) (by unfold h; linarith)).2
  have hinv : shiftSum X 4 = shiftSum (squarePair h θ) 4 := invariant hs' (fun t => (1+t)^4)
  have heq : 4*(1-h)^4*Real.cos (2*θ)^2 = 0 := by rw [←eq,←hinv,h₄,sub_self]
  have hpos : 0 < 4*(1-h)^4 := by
    have : 0 < 1-h := by unfold h; linarith
    positivity
  have hcos := sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left hpos.ne')
  have ht : θ = Real.pi/4 := by
    by_contra hne
    have lt := lt_of_le_of_ne hθ' hne
    have hc : 0 < Real.cos (2*θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
    exact hc.ne' hcos
  rw [identify,←ht]
  exact hs'

private lemma compare (hM420 : M420) (hM416 : M416) (hM122 : M122)
    {X : Points 8} (hx : Configuration X) :
    let h := frameH X
    let Y := antiprism h
    let L := fun j => Energy (dot (newtonFour h j)) X - Energy (dot (newtonFour h j)) Y
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 → 0 ≤ L j) ∧
    (L 4 = 0 → ‖∑ i, X i‖^2 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 → moment X k - moment Y k = 0) := by
  intro h Y L
  let s := ‖∑ i, X i‖^2
  let r := cubeNorm X
  let δ := frameError X - frameError Y
  let u := h+(1-h)/Real.sqrt 2
  let v := 1-2*h
  have hs : 0 ≤ s := sq_nonneg _
  have hr : s ≤ 3*r := traceBound hx.2
  have hr' : 0 ≤ r := by linarith
  obtain ⟨hmin,hl,hu⟩ := heights X
  have hy : UnitPoints Y := unit (by unfold h; linarith) (by unfold h; linarith)
  obtain ⟨hc,ht,hf,he,_⟩ := hM416.2.2.2 h hl hu
  change (∑ i, Y i) = 0 at hc
  change frameError Y = _ at hf
  change moment Y 4 = _ at he
  have hz : cubeNorm Y = 0 := by
    rw [cube]
    have hzero : ∀ a b c, T Y a b c = 0 := ht
    simp [hzero]
  obtain ⟨ha,hb⟩ := offsets X
  rw [←hf] at hb
  have hd : 0 ≤ δ := by unfold δ; rw [hb]; exact le_max_left _ _
  have h₁ : moment X 1 - moment Y 1 = s/2 := by
    have eq := (hM122 8 Y hy).1
    rw [hc,norm_zero] at eq
    unfold s
    linarith only [eq,(hM122 8 X hx.2).1]
  have h₂ : moment X 2 - moment Y 2 = δ/2 := by
    unfold δ
    linarith only [(hM122 8 X hx.2).2,(hM122 8 Y hy).2]
  have h₃ : moment X 3 - moment Y 3 = r/2 := by
    unfold r
    linarith only [moment3 hx.2,moment3 hy,hz]
  obtain ⟨hu',hv',huv,hsum,hquad⟩ := coeffs h (hmin.trans hl) hu
  have lower : -(moment X 4-moment Y 4) ≤ 0.9*(s+(r-3*s/5))+0.1*δ := by
    have h₄ := (hM420 X hx).1
    rw [ha,frameEval,←he,←hb] at h₄
    rw [neg_sub]
    exact h₄
  have l₄ := loss u v s r δ (moment X 4-moment Y 4) huv hsum hquad hs hr hd lower
  obtain ⟨e₁,e₂,e₃,e₄⟩ := newton X Y h
  dsimp only at e₁ e₂ e₃ e₄
  rw [h₁] at e₁
  rw [h₁,h₂] at e₂
  rw [h₁,h₂,h₃] at e₃ e₄
  unfold L
  constructor
  · intro j hj hj'
    have hjj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hjj with rfl | rfl | rfl | rfl
    · rw [e₁]; positivity
    · rw [e₂]; positivity
    · rw [e₃]; positivity
    · rw [e₄]; exact l₄.1
  · intro eq
    rw [e₄] at eq
    obtain ⟨zs,zr,zd,zx⟩ := l₄.2 eq
    refine ⟨zs,fun k hk hk' => ?_⟩
    have hkk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hkk with rfl | rfl | rfl | rfl
    · rw [h₁,zs,zero_div]
    · rw [h₂,zd,zero_div]
    · rw [h₃,zr,zero_div]
    · exact zx

end M425Work

theorem verifiedM425 (hM420 : M420) (hM421 : M421) (hM422 : M422) (hM416 : M416) (hM122 : M122) : M425 := by
  intro X hx h E₀
  obtain ⟨le,eq⟩ := M425Work.compare hM420 hM416 hM122 hx
  refine ⟨fun j hj hj' => sub_nonneg.mp (le j hj hj'),?_,?_⟩
  · intro e
    obtain ⟨hs,hm⟩ := eq (sub_eq_zero.mpr e.symm)
    exact M425Work.recover hM421 hM422 hx hs hm
  · intro he
    exact (M425Work.invariant he (newtonFour h 4)).symm

end Sphere.Proofs
