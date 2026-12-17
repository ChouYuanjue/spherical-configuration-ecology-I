import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part8AB
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M828
open scoped RealInnerProductSpace
noncomputable section

private theorem inner_xyz (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  simp [xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem plane {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a < 1)
    (hb' : b < 1) (hq : 0 < q) (h : rimRadius a * rimRadius b - a*b ≤ q) :
    1-q^2 ≤ a^2+b^2+2*q*(a*b) := by
  have e := (sq_le_sq₀ (by unfold rimRadius; positivity) (by positivity : 0 ≤ q+a*b)).mpr
    (show rimRadius a * rimRadius b ≤ q+a*b by linarith)
  rw [mul_pow,rimRadius,rimRadius,Real.sq_sqrt (by nlinarith),Real.sq_sqrt (by nlinarith)] at e
  nlinarith only [e]

/-- Multiply the other plane's lower bound by the squared product in
    this plane. This replaces the angle ordering by the two cross caps. -/
private theorem bound {a b c d q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hq : 0 < q) (hq' : q < 1/3) (hac : a*c ≤ q) (hbd : b*d ≤ q)
    (hu : 1-q^2 ≤ a^2+b^2+2*q*(a*b)) (hv : 1-q^2 ≤ c^2+d^2+2*q*(c*d)) :
    1-3*q^2 ≤ a^2+b^2 ∧ (a^2+b^2 = 1-3*q^2 → a*b = q) := by
  have hm : (1-q^2)*(a*b)^2 ≤ q^2*(a^2+b^2+2*q*(a*b)) := by
    calc
      _ ≤ (c^2+d^2+2*q*(c*d))*(a*b)^2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = b^2*(a*c)^2 + a^2*(b*d)^2 + (2*q*(a*b))*((a*c)*(b*d)) := by ring
      _ ≤ b^2*q^2 + a^2*q^2 + (2*q*(a*b))*(q*q) := by gcongr
      _ = _ := by ring
  rcases le_or_gt (a*b) q with h|h
  · exact ⟨by nlinarith only [hu,mul_le_mul_of_nonneg_left h hq.le],
      fun he => le_antisymm h (le_of_not_gt fun h' => by
        nlinarith only [hu,he,mul_lt_mul_of_pos_left h' hq])⟩
  · have hs : 0 < 1-3*q^2 := by nlinarith
    have h1 : 0 < 1-q^2 := by nlinarith
    have h2 : 0 < (a*b-q)*((1-q^2)*(a*b) + q*(1-3*q^2)) :=
      mul_pos (sub_pos.mpr h) (add_pos (mul_pos h1 (mul_pos ha hb)) (mul_pos hq hs))
    have h3 : 1-3*q^2 < a^2+b^2 := by
      by_contra! hh
      nlinarith only [h2,hm,mul_le_mul_of_nonneg_left hh (sq_nonneg q)]
    exact ⟨h3.le,fun he => (h3.ne' he).elim⟩

private theorem unit (a b c d : ℝ) (h : heightBox a b c d) :
    UnitPoints (signedHeights a b c d) := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  have ra : Real.sqrt (1-a^2)^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  have rb : Real.sqrt (1-b^2)^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have rc : Real.sqrt (1-c^2)^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  have rd : Real.sqrt (1-d^2)^2 = 1-d^2 := Real.sq_sqrt (by nlinarith)
  intro i
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [signedHeights,fourHeights,xyz,rimRadius,Fin.sum_univ_three,
    ra,rb,rc,rd]

set_option maxHeartbeats 800000 in
private theorem moment2 (hM122 : M122) (a b c d : ℝ) (h : heightBox a b c d) :
    moment (signedHeights a b c d) 2 = 20/3 + 3*((a^2+b^2)+(c^2+d^2)-4/3)^2 +
      ((a^2+b^2)-(c^2+d^2))^2 := by
  rw [(hM122 _ _ (unit _ _ _ _ h)).2]
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  have ra : Real.sqrt (1-a^2)^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  have rb : Real.sqrt (1-b^2)^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have rc : Real.sqrt (1-c^2)^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  have rd : Real.sqrt (1-d^2)^2 = 1-d^2 := Real.sq_sqrt (by nlinarith)
  simp [frameError,signedHeights,fourHeights,xyz,Fin.sum_univ_three,Fin.sum_univ_eight,
    rimRadius,← sq,ra,rb,rc,rd]
  ring

private def half (a : ℝ) := Real.sqrt ((1-a^2)/2)
private def square (a : ℝ) := ![(1-a^2)/2,(1-a^2)/2,a^2]

private theorem group {a s : ℝ} (ha : 0 < a) (hs : Sign s) (x : E) :
    x ∈ signedGroup (square a) s ↔
      x = xyz (half a) (half a) (s*a) ∨
      x = xyz (-half a) (-half a) (s*a) ∨
      x = xyz (half a) (-half a) (-(s*a)) ∨
      x = xyz (-half a) (half a) (-(s*a)) := by
  constructor
  · rintro ⟨ε,hε,hp,hx⟩
    rw [Fin.prod_univ_three] at hp
    have hc : x = xyz (ε 0*half a) (ε 1*half a) (ε 2*a) := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [hx,square,xyz,half,Real.sqrt_sq ha.le]
    rw [hc,← hp]
    rcases hε 0 with e|e <;> rcases hε 1 with f|f <;> simp [e,f]
  · have hn : Sign (-s) := by rcases hs with rfl|rfl <;> norm_num [Sign]
    rintro (rfl|rfl|rfl|rfl)
    · refine ⟨![1,1,s],?_,?_,?_⟩
      · intro i; fin_cases i <;> simp [Sign] at hs ⊢; assumption
      · simp [Fin.prod_univ_three]
      · intro i; fin_cases i <;> simp [xyz,square,half,Real.sqrt_sq ha.le]
    · refine ⟨![-1,-1,s],?_,?_,?_⟩
      · intro i; fin_cases i <;> simp [Sign] at hs ⊢; assumption
      · simp [Fin.prod_univ_three]
      · intro i; fin_cases i <;> simp [xyz,square,half,Real.sqrt_sq ha.le]
    · refine ⟨![1,-1,-s],?_,?_,?_⟩
      · intro i; fin_cases i <;> simp [Sign] at hn ⊢; assumption
      · simp [Fin.prod_univ_three]
      · intro i; fin_cases i <;> simp [xyz,square,half,Real.sqrt_sq ha.le]
    · refine ⟨![-1,1,-s],?_,?_,?_⟩
      · intro i; fin_cases i <;> simp [Sign] at hn ⊢; assumption
      · simp [Fin.prod_univ_three]
      · intro i; fin_cases i <;> simp [xyz,square,half,Real.sqrt_sq ha.le]

private def rotate (k s : ℝ) : E →ₗ[ℝ] E where
  toFun p := xyz (k*p 0 + k*p 1) (k*p 0 - k*p 1) (s*p 2)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

private theorem frame {k s : ℝ} (hk : k^2 = 1/2) (hs : Sign s) :
    ∃ Q : O, ∀ x y z, Q (xyz x y z) = xyz (k*x+k*y) (k*x-k*y) (s*z) := by
  have isom : ∀ x : E, ‖rotate k s x‖ = ‖x‖ := by
    intro x
    have hs' : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [rotate,xyz,Fin.sum_univ_succ]
    linear_combination 2*(x 0 ^ 2+x 1 ^ 2)*hk + x 2 ^ 2*hs'
  let R : E →ₗᵢ[ℝ] E := ⟨rotate k s,isom⟩
  exact ⟨R.toLinearIsometryEquiv rfl,fun _ _ _ => rfl⟩

private theorem asZ_aux {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : Sign s) :
    ∃ Q : O, Set.range (fun i => Q (signedHeights a b b a i)) =
      signedGroup (square a) s ∪ signedGroup (square b) (-s) := by
  let k := Real.sqrt (1/2)
  obtain ⟨Q,hQ⟩ := frame (k:=k) (Real.sq_sqrt (by norm_num)) hs
  have hn : Sign (-s) := by rcases hs with rfl|rfl <;> norm_num [Sign]
  have hr (t : ℝ) : k*rimRadius t = half t := by
    unfold k rimRadius half
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hr' (t : ℝ) : rimRadius (-t) = rimRadius t := by simp [rimRadius]
  refine ⟨Q,?_⟩
  ext x
  rw [Set.mem_union,group ha hs,group hb hn,Set.mem_range]
  simp only [Fin.exists_fin_succ,signedHeights,fourHeights,Matrix.cons_val_zero,
    Matrix.cons_val_succ,hQ,hr',mul_neg,mul_zero,zero_add,add_zero,zero_sub,
    sub_zero,neg_neg,hr,neg_mul,eq_comm (a:=x)]
  simp only [IsEmpty.exists_iff,or_false]
  tauto

end

end M828

theorem verifiedM828 (hM827 : M827) (hM351 : M351) (hM122 : M122) : M828 := by
  intro a b c d q hbox hq hthird X hm
  have hj := hM827 a b c d q hbox hq hthird hm
  have hmom := M828.moment2 hM122 _ _ _ _ hbox
  change moment X 2 = _ at hmom
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := hbox
  have hac : a*c ≤ q := by
    simpa [X,signedHeights,fourHeights,M828.inner_xyz] using hm 0 4 (by decide)
  have hbd : b*d ≤ q := by
    simpa [X,signedHeights,fourHeights,M828.inner_xyz] using hm 2 6 (by decide)
  have huv := M828.plane ha hb ha' hb' hq (by
    simpa [X,signedHeights,fourHeights,M828.inner_xyz,rimRadius,sub_eq_add_neg] using
      hm 0 2 (by decide))
  have hvu := M828.plane hc hd hc' hd' hq (by
    simpa [X,signedHeights,fourHeights,M828.inner_xyz,rimRadius,sub_eq_add_neg] using
      hm 4 6 (by decide))
  obtain ⟨hu,heu⟩ := M828.bound ha hb hc hd hq hthird hac hbd huv hvu
  obtain ⟨hv,hev⟩ := M828.bound hc hd ha hb hq hthird (by rwa [mul_comm]) (by rwa [mul_comm]) hvu huv
  let S := 1-3*q^2
  let U := a^2+b^2
  let V := c^2+d^2
  change S ≤ U at hu
  change S ≤ V at hv
  have hp : 0 < S-2/3 := by unfold S; nlinarith
  have hD : 0 ≤ U-S+(V-S) := by linarith
  have hmul := mul_nonneg hp.le hD
  have hformula : moment X 2 = 20/3 + boundZ q +
      12*((S-2/3)*(U-S+(V-S))) + 3*(U-S+(V-S))^2 + (U-V)^2 := by
    rw [hmom]
    unfold U V S boundZ
    ring
  refine ⟨hj,by linarith only [hformula,hmul,sq_nonneg (U-S+(V-S)),sq_nonneg (U-V)],?_,?_⟩
  · intro he
    have hz : U-S+(V-S) = 0 := by
      by_contra h
      have hpos := mul_pos hp (lt_of_le_of_ne hD (Ne.symm h))
      linarith only [he,hformula,hpos,sq_nonneg (U-S+(V-S)),sq_nonneg (U-V)]
    have hu' : U = S := by linarith
    have hv' : V = S := by linarith
    have hab := heu hu'
    have hcd := hev hv'
    have e : a*c = q := by
      apply le_antisymm hac
      by_contra! hbad
      have h := (mul_lt_mul_of_pos_right hbad (mul_pos hb hd)).trans_le
        (mul_le_mul_of_nonneg_left hbd hq.le)
      rw [show a*c*(b*d) = a*b*(c*d) by ring,hab,hcd] at h
      exact lt_irrefl _ h
    have hcb : c = b := mul_left_cancel₀ ha.ne' (e.trans hab.symm)
    have hda : d = a := mul_left_cancel₀ hc.ne' (hcd.trans (by rw [mul_comm,e]))
    subst c d
    rcases le_total b a with h|h
    · obtain ⟨Q,hQ⟩ := M828.asZ_aux ha hb (Or.inl rfl : Sign 1)
      exact ⟨Q,a,b,h,hb,hab,hu',hQ⟩
    · obtain ⟨Q,hQ⟩ := M828.asZ_aux ha hb (Or.inr rfl : Sign (-1))
      rw [neg_neg,Set.union_comm] at hQ
      exact ⟨Q,b,a,h,ha,(mul_comm _ _).trans hab,(add_comm _ _).trans hu',hQ⟩
  · intro hz
    have hz' := (hM351.1 q hj hthird.le).2 X hz
    rw [(hM122 8 X hz'.1.1.2).2,hz'.2.2]
    norm_num

end Sphere.Proofs
