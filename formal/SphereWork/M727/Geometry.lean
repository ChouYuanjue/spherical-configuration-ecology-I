-- Standalone mirror/coordinate lemmas adapted from repository M720 and M607.
import SphereTasks.Part1A
import SphereTasks.Part4
import Mathlib.Tactic
import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000

namespace M727Geometry

lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

lemma xyz_eta (p : E) : xyz (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

lemma dotN (p : E) : ⟪p,mirrorNormal⟫ = p 2 := by
  rw [inner3]
  change p 0*0+p 1*0+p 2*1=p 2
  ring

lemma normN : ‖mirrorNormal‖ = 1 := by
  have h := dotN mirrorNormal
  rw [real_inner_self_eq_norm_sq] at h
  change ‖mirrorNormal‖^2=1 at h
  nlinarith [norm_nonneg mirrorNormal]

lemma normalize (u : E) (hu : ‖u‖=1) : ∃ Q : O, Q u = mirrorNormal :=
  ⟨(ℝ ∙ (u-mirrorNormal))ᗮ.reflection, Submodule.reflection_sub (hu.trans normN.symm)⟩

noncomputable def flipZ := reflection mirrorNormal

lemma flipXYZ (x y z : ℝ) : flipZ (xyz x y z) = xyz x y (-z) := by
  unfold flipZ reflection
  rw [dotN]
  ext i
  fin_cases i <;> simp [mirrorNormal,xyz]; ring

lemma flipTwice (x : E) : flipZ (flipZ x) = x := by
  rw [← xyz_eta x,flipXYZ,flipXYZ,neg_neg]

lemma flip3 (x : E) : flipZ x 2 = -x 2 := by
  rw [← xyz_eta x,flipXYZ]
  rfl

lemma flipFix (x : E) : flipZ x = x ↔ x 2 = 0 := by
  constructor
  · intro h
    have he := flip3 x
    rw [h] at he
    linarith
  · intro h
    rw [← xyz_eta x,flipXYZ,h,neg_zero]

lemma equivariant {w : E} {Q : O} (h : Q w = mirrorNormal) (p : E) :
    Q (reflection w p) = flipZ (Q p) := by
  unfold flipZ reflection
  rw [map_sub,map_smul,← h,Q.inner_map_map]

lemma preserveZ {Q : O} (h : Q mirrorNormal = mirrorNormal) (p : E) :
    Q p 2 = p 2 := by
  rw [← dotN,← h,Q.inner_map_map,dotN]

noncomputable def cloud {n : ℕ} (X : Points n) (Q : O) : Set E :=
  Q '' Set.range X

def rim (C : Set E) := {p | p ∈ C ∧ p 2 = 0}
def topSide (C : Set E) := {p | p ∈ C ∧ 0 < p 2}

lemma cloud_unit {n : ℕ} {X : Points n} (hc : Configuration X)
    {Q : O} {p : E} (hp : p ∈ cloud X Q) : ‖p‖ = 1 := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hp
  rw [Q.norm_map,hc.2 i]

lemma decompose {n : ℕ} {X : Points n} {w : E} {Q : O}
    (hc : Configuration X) (hm : Mirror X w) (hq : Q w = mirrorNormal) :
    let C := cloud X Q
    C = rim C ∪ (topSide C ∪ flipZ '' topSide C) ∧
    (rim C).ncard = (fixed X w).ncard ∧ (rim C).ncard + 2*(topSide C).ncard = n := by
  let C := cloud X Q
  have hflip {p : E} (hp : p ∈ C) : flipZ p ∈ C := by
    obtain ⟨x,hx,rfl⟩ := hp
    refine ⟨reflection w x,?_,equivariant hq x⟩
    rw [← hm.2]
    exact ⟨x,hx,rfl⟩
  have hmid : rim C = Q '' fixed X w := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      refine ⟨x,⟨hx,Q.injective ?_⟩,rfl⟩
      rw [equivariant hq, (flipFix _).mpr hz]
    · rintro ⟨x,⟨hx,he⟩,rfl⟩
      refine ⟨⟨x,hx,rfl⟩,(flipFix _).mp ?_⟩
      rw [← equivariant hq, he]
  have hs : C = rim C ∪ (topSide C ∪ flipZ '' topSide C) := by
    ext p
    constructor
    · intro hp
      rcases lt_trichotomy (p 2) 0 with h|h|h
      · exact Or.inr (Or.inr ⟨flipZ p,⟨hflip hp,by rw [flip3];linarith⟩,flipTwice p⟩)
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr (Or.inl ⟨hp,h⟩)
    · rintro (hp|hp|⟨x,hx,rfl⟩)
      · exact hp.1
      · exact hp.1
      · exact hflip hx.1
  have hf : C.Finite := (Set.finite_range X).image Q
  have hr : (rim C).Finite := hf.subset fun _ h => h.1
  have ht : (topSide C).Finite := hf.subset fun _ h => h.1
  have hd : Disjoint (topSide C) (flipZ '' topSide C) := by
    apply Set.disjoint_left.mpr
    rintro _ hp ⟨x,hx,rfl⟩
    have h := hp.2
    rw [flip3] at h
    linarith [hx.2]
  have he : Disjoint (rim C) (topSide C ∪ flipZ '' topSide C) := by
    apply Set.disjoint_left.mpr
    rintro _ hp (h|⟨x,hx,rfl⟩)
    · exact h.2.ne hp.2.symm
    · have hz := hp.2
      rw [flip3] at hz
      linarith [hx.2]
  refine ⟨hs, ?_, ?_⟩
  · rw [hmid,Set.ncard_image_of_injective _ Q.injective]
  · have hn : C.ncard = n := by
      unfold C cloud
      rw [Set.ncard_image_of_injective _ Q.injective,Set.ncard_range_of_injective hc.1]
      simp
    rw [hs,Set.ncard_union_eq he hr (ht.union (ht.image _)),
      Set.ncard_union_eq hd ht (ht.image _),
      Set.ncard_image_of_injective _ (show Function.Involutive flipZ from flipTwice).injective] at hn
    change (rim C).ncard + 2*(topSide C).ncard = n
    rw [two_mul]
    exact hn

lemma relabel {n : ℕ} {X Y : Points n} {Q : O} (hc : Configuration X)
    (h : cloud X Q = Set.range Y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Q (X (σ i)) = Y i := by
  have ex (i : Fin n) : ∃ j, Q (X j) = Y i := by
    have hi : Y i ∈ cloud X Q := h.symm ▸ Set.mem_range_self i
    obtain ⟨_,⟨j,rfl⟩,he⟩ := hi
    exact ⟨j,he⟩
  choose σ hσ using ex
  have surj : Function.Surjective σ := by
    intro i
    have hi : Q (X i) ∈ Set.range Y := h ▸ (show Q (X i) ∈ cloud X Q from
      ⟨_,⟨i,rfl⟩,rfl⟩)
    obtain ⟨j,hj⟩ := hi
    exact ⟨j,hc.1 (Q.injective ((hσ j).trans hj))⟩
  exact ⟨Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp surj),hσ⟩

noncomputable def proj (p : E) : ℂ := ⟨p 0,p 1⟩
noncomputable def rho (p : E) := ‖proj p‖
noncomputable def arg (p : E) : ℝ :=
  if 0 ≤ (proj p).arg then (proj p).arg else (proj p).arg+2*Real.pi
noncomputable def circle (t : ℝ) : E := xyz (Real.cos t) (Real.sin t) 0

lemma radius (p : E) : rho p ^ 2 + (p 2)^2 = ‖p‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner3, rho, Complex.sq_norm,Complex.normSq_apply]
  change p 0*p 0+p 1*p 1+(p 2)^2 = _
  ring

lemma polarData (p : E) :
    0 ≤ rho p ∧ 0 ≤ arg p ∧ arg p < 2*Real.pi ∧
      p = xyz (rho p*Real.cos (arg p)) (rho p*Real.sin (arg p)) (p 2) := by
  have hx : rho p * Real.cos (proj p).arg = p 0 := Complex.norm_mul_cos_arg _
  have hy : rho p * Real.sin (proj p).arg = p 1 := Complex.norm_mul_sin_arg _
  have hp := Real.pi_pos
  have hu := Complex.arg_le_pi (proj p)
  have hl := Complex.neg_pi_lt_arg (proj p)
  refine ⟨norm_nonneg _,?_⟩
  unfold arg
  split_ifs with h
  · refine ⟨h, by linarith, ?_⟩
    rw [hx,hy,xyz_eta]
  · refine ⟨by linarith, by linarith, ?_⟩
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi,hx,hy,xyz_eta]

lemma radUnit {p : E} (h : ‖p‖ = 1) :
    rho p ∈ Set.Icc (0:ℝ) 1 ∧ (p 2)^2=1-rho p^2 := by
  have hh := radius p
  rw [h] at hh
  exact ⟨⟨norm_nonneg _,by nlinarith [sq_nonneg (p 2)]⟩,by linarith⟩

lemma radRim {p : E} (h : ‖p‖=1) (hz : p 2=0) : rho p=1 := by
  obtain ⟨⟨h0,h1⟩,hs⟩ := radUnit h
  rw [hz] at hs
  nlinarith

lemma circleOf {p : E} (h : ‖p‖=1) (hz : p 2=0) : circle (arg p) = p := by
  have he := (polarData p).2.2.2
  rw [radRim h hz,one_mul,one_mul,hz] at he
  exact he.symm


lemma cap {X : Points 8} (h : MaxLt X 0.53) {Q : O} {p q : E}
    (hp : p ∈ cloud X Q) (hq : q ∈ cloud X Q) (he : p ≠ q) : ⟪p,q⟫ < 0.53 := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hp
  obtain ⟨_,⟨j,rfl⟩,rfl⟩ := hq
  have hh : i ≠ j := by rintro rfl; contradiction
  rw [Q.inner_map_map]
  rcases hh.lt_or_gt with hij | hij
  · exact h i j hij
  · rw [real_inner_comm]; exact h j i hij

lemma gap (x : ℝ) (hx : 0 ≤ x) (hc : Real.cos x < 0.53) : 1036/1024 ≤ x := by
  have step (a b t : ℝ) (ha : 0 ≤ a) (hab : b ≤ 2*a^2-1) (ht : a ≤ Real.cos t) :
      b ≤ Real.cos (2*t) := by
    rw [Real.cos_two_mul]
    nlinarith
  have h0 : 0.9980008 ≤ Real.cos ((1036/1024)/16) :=
    le_trans (by norm_num) Real.one_sub_sq_div_two_le_cos
  have h1 := step _ 0.9920111 _ (by norm_num) (by norm_num) h0
  have h2 := step _ 0.968172 _ (by norm_num) (by norm_num) h1
  have h3 := step _ 0.874714 _ (by norm_num) (by norm_num) h2
  have h4 := step _ 0.53 _ (by norm_num) (by norm_num) h3
  norm_num at h4
  by_contra! hl
  have he := Real.cos_le_cos_of_nonneg_of_le_pi hx
    (by linarith [Real.two_le_pi] : (1036:ℝ)/1024 ≤ Real.pi) hl.le
  rw [show (1036:ℝ)/1024 = 259/256 by norm_num] at he
  linarith only [hc,h4,he]

lemma circleDot (a b : ℝ) : ⟪circle a,circle b⟫ = Real.cos (b-a) := by
  rw [inner3, Real.cos_sub]
  change Real.cos a * Real.cos b + Real.sin a * Real.sin b + 0 * (0:ℝ) = _
  ring
lemma pairAngle {X : Points 8} {Q : O} {P : E}
    (hc : Configuration X) (h : MaxLt X 0.53)
    (hp : P ∈ topSide (cloud X Q)) (hn : flipZ P ∈ cloud X Q) :
    (1036:ℝ)/1024/2 ≤ Real.arccos (rho P) := by
  have hd : P ≠ flipZ P := fun e => hp.2.ne ((flipFix _).mp e.symm).symm
  have hx := cap h hp.1 hn hd
  have hu := cloud_unit hc hp.1
  obtain ⟨⟨ha,hb⟩,hs⟩ := radUnit hu
  have he : ⟪P,flipZ P⟫ = 2*(rho P)^2-1 := by
    have hh : ⟪P,P⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    unfold flipZ reflection
    rw [inner_sub_right,hh,real_inner_smul_right,dotN]
    linarith
  have hg := gap (2*Real.arccos (rho P))
    (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
    (by rw [Real.cos_two_mul,Real.cos_arccos (by linarith) hb,← he];exact hx)
  linarith

lemma radiusZ {P : E} (h : ‖P‖=1) (hz : 0 < P 2) :
    P 2 = rimRadius (rho P) := by
  unfold rimRadius
  rw [← (radUnit h).2,Real.sqrt_sq hz.le]

open Real
noncomputable section
def orth (a s h : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s h
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring

theorem turn_isometry (a s h : ℝ) (hs : Sign s) (hh : Sign h) :
    ∃ Q : O, (Q : E → E) = turn a s h := by
  have hn (x : E) : ‖orth a s h x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [orth,turn,xyz,Fin.sum_univ_three]
    rcases hs with rfl|rfl <;> rcases hh with rfl|rfl <;>
      linear_combination (x 0^2+x 1^2)*cos_sq_add_sin_sq a
  let R : E →ₗᵢ[ℝ] E := ⟨orth a s h,hn⟩
  exact ⟨R.toLinearIsometryEquiv rfl,rfl⟩

end
end M727Geometry
end Sphere.Proofs
