import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 1600000

namespace M534Work

-- Step table adapted from the project M589Work (CC BY-NC 4.0).
private lemma height :
    0 < codeQ ∧ codeQ < 1 ∧ (1 - codeQ) * (Real.sqrt 2 / 2) = 2 * codeQ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hd : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  unfold codeQ
  refine ⟨one_div_pos.mpr hd, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private noncomputable def steps (j : Fin 8) : ℝ :=
  ![1, codeQ, codeQ, -3*codeQ, 2*codeQ-1, -3*codeQ, codeQ, codeQ] j

-- The two heights have the same horizontal radius.
private lemma polar_dot {z w : ℝ} (a b : ℝ) (hz : z ^ 2 = codeQ) (hw : w ^ 2 = codeQ) :
    ⟪polar z a, polar w b⟫ = z * w + (1 - codeQ) * Real.cos (b - a) := by
  have hcoord (x y : E) : ⟪x, y⟫ = ∑ k : Fin 3, x k * y k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcoord, Fin.sum_univ_three]
  unfold polar
  rw [hz, hw, Real.cos_sub]
  let r := Real.sqrt (1 - codeQ)
  change r * Real.cos a * (r * Real.cos b) + r * Real.sin a * (r * Real.sin b) + z * w = _
  have hr : r ^ 2 = 1 - codeQ := Real.sq_sqrt (sub_nonneg.mpr height.2.1.le)
  rw [← hr]
  ring

private lemma step (d : Fin 8) : (-1 : ℝ) ^ d.val * codeQ +
    (1 - codeQ) * Real.cos (d.val * (Real.pi / 4)) = steps d := by
  have h2 : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h3 : Real.cos (3 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have h4 : Real.cos (4 * (Real.pi / 4)) = -1 := by
    rw [show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  have h5 : Real.cos (5 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_four]
  have h6 : Real.cos (6 * (Real.pi / 4)) = 0 := by
    rw [show 6 * (Real.pi / 4) = 2 * (Real.pi / 4) + Real.pi by ring,
      Real.cos_add_pi, h2, neg_zero]
  have h7 : Real.cos (7 * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
    rw [show 7 * (Real.pi / 4) = 3 * (Real.pi / 4) + Real.pi by ring,
      Real.cos_add_pi, h3, neg_neg]
  fin_cases d <;>
    norm_num [steps, Real.cos_pi_div_four, h2, h3, h4, h5, h6, h7] <;>
    linarith only [height.2.2]

private lemma forward (i j : Fin 8) (hij : i ≤ j) :
    ⟪optEight i, optEight j⟫ = steps (j - i) := by
  have hs (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hz (k : ℕ) : ((-1 : ℝ) ^ k * Real.sqrt codeQ) ^ 2 = codeQ := by
    rw [mul_pow, hs, Real.sq_sqrt height.1.le, one_mul]
  have hdiff : (j - i).val + i.val = j.val := by
    rw [Fin.sub_val_of_le hij, Nat.sub_add_cancel (show i.val ≤ j.val from hij)]
  have ha : (j.val : ℝ) * (Real.pi / 4) - i.val * (Real.pi / 4) =
      (j - i).val * (Real.pi / 4) := by
    have h : ((j - i).val : ℝ) + i.val = j.val := by exact_mod_cast hdiff
    rw [← h]; ring
  have hp : (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ (j - i).val * (-1 : ℝ) ^ i.val := by
    rw [← pow_add, hdiff]
  unfold optEight
  rw [polar_dot _ _ (hz _) (hz _), ha, ← step, hp]
  congr 1
  calc
    _ = (-1 : ℝ) ^ (j - i).val * ((-1 : ℝ) ^ i.val) ^ 2 * (Real.sqrt codeQ) ^ 2 := by ring
    _ = _ := by rw [hs, Real.sq_sqrt height.1.le, mul_one]

private lemma table (i j : Fin 8) : ⟪optEight i, optEight j⟫ = steps (j-i) := by
  rcases le_total i j with hij | hji
  · exact forward i j hij
  · have hs (d : Fin 8) : steps (-d) = steps d := by
      fin_cases d <;> rfl
    rw [real_inner_comm, forward j i hji, ← neg_sub j i, hs]

private lemma tripleSpan {F : Points 3} (hu : ∀ i, ⟪F i,F i⟫ = 1)
    (h : ∀ i j, i ≠ j → ⟪F i,F j⟫ = codeQ) : FullRank F := by
  have hI : LinearIndependent ℝ F := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have hs (j : Fin 3) : (1-codeQ)*c j + codeQ*(∑ k, c k) = 0 := by
      have he := congrArg (fun z : E => ⟪z, F j⟫) hc
      have hadd (k : Fin 3) : ⟪F k,F j⟫ = codeQ + (if k=j then 1-codeQ else 0) := by
        by_cases hk : k=j
        · subst k; rw [hu, ite_eq_left rfl]; ring
        · rw [h k j hk, ite_eq_right hk,add_zero]
      simp only [sum_inner, real_inner_smul_left, hadd, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, inner_zero_left] at he
      linarith
    have ht : (1+2*codeQ)*(∑ k, c k) = 0 := by
      rw [Fin.sum_univ_three]
      have h0 := hs 0
      have h1 := hs 1
      have h2 := hs 2
      rw [Fin.sum_univ_three] at h0 h1 h2
      linarith
    have hsum := (mul_eq_zero.mp ht).resolve_left (show 1+2*codeQ ≠ 0 by
      linarith [height.1])
    have hi := hs i
    rw [hsum, mul_zero, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr height.2.1.ne')
  exact hI.span_eq_top_of_card_eq_finrank (by simp [E])

private noncomputable def tri (j : Fin 8) : Points 3 := ![optEight j,optEight (j+1),optEight (j+2)]

private lemma one (j : Fin 8) : ⟪optEight j, optEight (j+1)⟫ = codeQ := by
  rw [table, add_sub_cancel_left]
  rfl

private lemma two (j : Fin 8) : ⟪optEight j, optEight (j+2)⟫ = codeQ := by
  rw [table, add_sub_cancel_left]
  rfl

private lemma triFull (j : Fin 8) : FullRank (tri j) := by
  apply tripleSpan
  · have h (k : Fin 8) : ⟪optEight k, optEight k⟫ = 1 := by
      rw [table, sub_self]
      rfl
    intro i
    fin_cases i
    · exact h j
    · exact h (j+1)
    · exact h (j+2)
  · have h := one (j+1)
    rw [add_assoc, show (1:Fin 8)+1=2 by decide] at h
    intro i k he
    fin_cases i <;> fin_cases k
    · contradiction
    · exact one j
    · exact two j
    · rw [real_inner_comm]; exact one j
    · contradiction
    · exact h
    · rw [real_inner_comm]; exact two j
    · rw [real_inner_comm]; exact h
    · contradiction

private lemma full : FullRank optEight := by
  unfold FullRank
  apply top_unique
  have h := triFull 0
  unfold FullRank at h
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

-- Rotate the horizontal projection, with independent choices of reflection
-- in the plane and in height.  The linear construction follows the one
-- for C3v in M517Aux (project contributors, CC BY-NC 4.0).
private noncomputable def turnLM (a s h : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s h
  map_add' p q := by ext k; fin_cases k <;> simp [turn, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [turn, xyz] <;> ring

private lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma turnNorm (a s h : ℝ) (hs : Sign s) (hh : h^2=1)
    (p : E) : ‖turn a s h p‖ = ‖p‖ := by
  have hs' : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner3, inner3]
  change (Real.cos a * p 0 - Real.sin a * (s * p 1)) *
    (Real.cos a * p 0 - Real.sin a * (s * p 1)) +
    (Real.sin a * p 0 + Real.cos a * (s * p 1)) *
    (Real.sin a * p 0 + Real.cos a * (s * p 1)) + (h * p 2) * (h * p 2) = _
  linear_combination (p 0^2 + s^2*p 1^2)* Real.cos_sq_add_sin_sq a +
    p 1^2 * hs' + p 2^2 * hh

private lemma signSq (j : Fin 8) : ((-1:ℝ)^j.val)^2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private noncomputable def move (j : Fin 8) (s : ℝ) (hs : Sign s) : O :=
  (LinearIsometry.mk (turnLM (j.val * (Real.pi/4)) s ((-1)^j.val))
    (turnNorm _ _ _ hs (signSq j))).toLinearIsometryEquiv rfl

private lemma turnPolar (a z t h : ℝ) (hh : h^2=1) :
    turn a 1 h (polar z t) = polar (h*z) (a+t) ∧
    turn a (-1) h (polar z t) = polar (h*z) (a-t) := by
  constructor <;> ext k <;> fin_cases k <;>
    simp [turn,polar,xyz,mul_pow,hh,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;> ring

private lemma polarPeriod (z t : ℝ) : polar z (t+2*Real.pi) = polar z t := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma movePos (j i : Fin 8) :
    move j 1 (Or.inl rfl) (optEight i) = optEight (j+i) := by
  change turn _ _ _ (optEight i) = _
  unfold optEight
  rw [(turnPolar _ _ _ _ (signSq j)).1, ← mul_assoc, ← pow_add]
  have hm : (j+i).val = (j.val+i.val)%8 := Fin.val_add _ _
  rcases (show j.val+i.val = (j+i).val ∨ j.val+i.val = (j+i).val+8 by omega) with he|he
  · have e : (j.val:ℝ)+i.val = (j+i).val := by exact_mod_cast he
    rw [he, ← add_mul, e]
  · have e : (j.val:ℝ)+i.val = (j+i).val+8 := by exact_mod_cast he
    rw [he, pow_add, ← add_mul, e,
      show (((j+i).val:ℝ)+8)*(Real.pi/4) = (j+i).val*(Real.pi/4)+2*Real.pi by ring,
      polarPeriod]
    norm_num

private lemma moveNeg (j i : Fin 8) :
    move j (-1) (Or.inr rfl) (optEight i) = optEight (j-i) := by
  change turn _ _ _ (optEight i) = _
  unfold optEight
  rw [(turnPolar _ _ _ _ (signSq j)).2, ← mul_assoc]
  have he : (-1:ℝ)^j.val * (-1)^i.val = (-1)^(j-i).val := by
    have hv := Fin.val_add (j-i) i
    rw [sub_add_cancel] at hv
    have hh : j.val = (j-i).val+i.val ∨ j.val+8 = (j-i).val+i.val := by omega
    have hval : (-1:ℝ)^j.val = (-1)^((j-i).val+i.val) := by
      rcases hh with hh|hh
      · rw [hh]
      · rw [← hh, pow_add]; norm_num
    rw [hval,pow_add,mul_assoc,←sq,signSq,mul_one]
  rw [he, ← sub_mul]
  have h : j.val = (j-i).val + i.val ∨ j.val+8 = (j-i).val+i.val := by
    have hv := Fin.val_add (j-i) i
    rw [sub_add_cancel] at hv
    omega
  rcases h with h|h
  · have e : (j.val:ℝ) = (j-i).val+i.val := by exact_mod_cast h
    rw [e, add_sub_cancel_right]
  · have e : (j.val:ℝ)+8 = (j-i).val+i.val := by exact_mod_cast h
    rw [← polarPeriod _ (((j.val:ℝ)-i.val)*(Real.pi/4))]
    congr 1
    rw [show ((j-i).val:ℝ) = (j.val:ℝ)-i.val+8 by linarith]
    ring

private lemma turns_preserve (j : Fin 8) (s : ℝ) (hs : Sign s) :
    Preserves optEight (move j s hs) := by
  unfold Preserves
  rcases hs with rfl | rfl
  · ext p
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨j+i,(movePos j i).symm⟩
    · rintro ⟨i,rfl⟩
      refine ⟨_,⟨i-j,rfl⟩,?_⟩
      rw [movePos]; congr 1; abel
  · ext p
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨j-i,(moveNeg j i).symm⟩
    · rintro ⟨i,rfl⟩
      refine ⟨_,⟨j-i,rfl⟩,?_⟩
      rw [moveNeg, sub_sub_cancel]

private lemma labels (σ : Fin 8 → Fin 8) (he : ∀ i j, steps (σ j-σ i) = steps (j-i)) :
    (σ 1 = σ 0+1 ∧ σ 2 = σ 0+2) ∨ (σ 1 = σ 0-1 ∧ σ 2 = σ 0-2) := by
  have hq : 1/5 < codeQ := by
    unfold codeQ
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hx := height.1
  have hy := height.2.1
  have c (a : Fin 8) (ha : steps a = codeQ) : a=1 ∨ a=2 ∨ a=6 ∨ a=7 := by
    fin_cases a <;> norm_num [steps] at ha ⊢ <;> linarith
  have f (a : Fin 8) (ha : steps a = 2*codeQ-1) : a=4 := by
    fin_cases a <;> norm_num [steps] at ha ⊢ <;> linarith
  have g (a : Fin 8) (ha : steps a = -3*codeQ) : a=3 ∨ a=5 := by
    fin_cases a <;> norm_num [steps] at ha ⊢ <;> linarith
  have h4 : σ 4-σ 0 = 4 := f _ (he 0 4)
  have h41 := g _ (he 1 4)
  have h42 := c _ (he 2 4)
  have h21 := c _ (he 1 2)
  rw [show σ 4-σ 1 = (σ 4-σ 0)-(σ 1-σ 0) by abel,h4] at h41
  rw [show σ 4-σ 2 = (σ 4-σ 0)-(σ 2-σ 0) by abel,h4] at h42
  rw [show σ 2-σ 1 = (σ 2-σ 0)-(σ 1-σ 0) by abel] at h21
  have test : ∀ a b : Fin 8, (a=1 ∨ a=2 ∨ a=6 ∨ a=7) →
      (b=1 ∨ b=2 ∨ b=6 ∨ b=7) → (4-a=3 ∨ 4-a=5) →
      (4-b=1 ∨ 4-b=2 ∨ 4-b=6 ∨ 4-b=7) →
      (b-a=1 ∨ b-a=2 ∨ b-a=6 ∨ b-a=7) →
      (a=1 ∧ b=2) ∨ (a= -1 ∧ b= -2) := by decide
  rcases test _ _ (c _ (he 0 1)) (c _ (he 0 2)) h41 h42 h21 with ⟨h1,h2⟩|⟨h1,h2⟩
  · left
    constructor
    · exact by calc
        _ = σ 0+(σ 1-σ 0) := by abel
        _ = _ := by rw [h1]
    · exact by calc
        _ = σ 0+(σ 2-σ 0) := by abel
        _ = _ := by rw [h2]
  · right
    constructor
    · exact by calc
        _ = σ 0+(σ 1-σ 0) := by abel
        _ = _ := by rw [h1, sub_eq_add_neg]
    · exact by calc
        _ = σ 0+(σ 2-σ 0) := by abel
        _ = _ := by rw [h2, sub_eq_add_neg]

private lemma group8 : FullGroup optEight = D4d := by
  ext g
  constructor
  · rintro ⟨⟨U,rfl⟩,hu⟩
    unfold Preserves at hu
    have ex (i : Fin 8) : ∃ j, optEight j = U (optEight i) := by
      change U (optEight i) ∈ Set.range optEight
      rw [← hu]
      exact ⟨_,⟨i,rfl⟩,rfl⟩
    choose σ hσ using ex
    have he (i j : Fin 8) : steps (σ j-σ i) = steps (j-i) := by
      rw [← table, ← table, hσ, hσ, U.inner_map_map]
    have aux (s : ℝ) (hs : Sign s) (h1 : U (optEight 1) = move (σ 0) s hs (optEight 1))
        (h2 : U (optEight 2) = move (σ 0) s hs (optEight 2)) :
        U = move (σ 0) s hs := by
      have h0 : U (optEight 0) = move (σ 0) s hs (optEight 0) := by
        rcases hs with rfl | rfl
        · rw [movePos, add_zero, hσ]
        · rw [moveNeg, sub_zero, hσ]
      have eq : U.toLinearEquiv.toLinearMap = (move (σ 0) s hs).toLinearEquiv.toLinearMap := by
        apply LinearMap.ext_on_range (triFull 0)
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      apply LinearIsometryEquiv.ext
      intro p
      exact LinearMap.congr_fun eq p
    rcases labels σ he with ⟨h1,h2⟩|⟨h1,h2⟩
    · refine ⟨σ 0, 1, Or.inl rfl, ?_⟩
      have hu' := aux 1 (Or.inl rfl) (by rw [movePos, ← h1,hσ]) (by rw [movePos, ← h2,hσ])
      exact congrArg (fun Q : O => (Q : E → E)) hu'
    · refine ⟨σ 0, -1, Or.inr rfl, ?_⟩
      have hu' := aux (-1) (Or.inr rfl) (by rw [moveNeg, ← h1,hσ]) (by rw [moveNeg, ← h2,hσ])
      exact congrArg (fun Q : O => (Q : E → E)) hu'
  · rintro ⟨j,s,hs,rfl⟩
    exact ⟨⟨move j s hs,rfl⟩,turns_preserve j s hs⟩

private lemma hasType8 (hc : Configuration optEight) : HasType optEight D4d [8] := by
  have horb : orbit (FullGroup optEight) (optEight 0) = Set.range optEight := by
    ext p
    constructor
    · rintro ⟨g,hg,rfl⟩
      rw [← hg.2]
      exact ⟨_,⟨0,rfl⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨move i 1 (Or.inl rfl), ⟨⟨_,rfl⟩,turns_preserve i 1 _⟩,?_⟩
      rw [movePos, add_zero]
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, group8⟩, fun _ => optEight 0, ?_,?_⟩
  · intro i
    refine ⟨⟨0,rfl⟩,?_⟩
    rw [horb, Set.ncard_range_of_injective hc.1]
    fin_cases i
    simp
  · intro p hp
    refine ⟨0, ?_,?_⟩
    · change p ∈ orbit (FullGroup optEight) (optEight 0)
      rw [horb]; exact hp
    · intro i _
      fin_cases i
      rfl

private noncomputable def c := 1+Real.sqrt 2

private lemma cpos : 0 < c := by unfold c; positivity

private lemma csq : c^2 = 2*c+1 := by
  unfold c
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

-- Resolve each of the two neighbouring vectors against its two
-- step-two neighbours, modulo the radial direction.
private lemma localZero :
    (2:ℝ) • optEight 1 + optEight 2 + c • optEight 6 =
      Real.sqrt 2 • optEight 0 ∧
    (2:ℝ) • optEight 7 + c • optEight 2 + optEight 6 =
      Real.sqrt 2 • optEight 0 := by
  have h2 : 2*(Real.pi/4)=Real.pi/2 := by ring
  have h6 : 6*(Real.pi/4)=Real.pi/2+Real.pi := by ring
  have h7 : 7*(Real.pi/4)=2*Real.pi-Real.pi/4 := by ring
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    norm_num [optEight,polar,xyz,PiLp.add_apply,PiLp.smul_apply,c,h2,h6,h7,
      Real.cos_two_pi_sub,Real.sin_two_pi_sub,Real.cos_pi_div_four,Real.sin_pi_div_four,
      Real.cos_add_pi,Real.sin_add_pi] <;> ring

private lemma localEq (i : Fin 8) :
    (2:ℝ) • optEight (i+1) + optEight (i+2) + c • optEight (i+6) =
      Real.sqrt 2 • optEight i ∧
    (2:ℝ) • optEight (i+7) + c • optEight (i+2) + optEight (i+6) =
      Real.sqrt 2 • optEight i := by
  constructor
  · have he := congrArg (move i 1 (Or.inl rfl)) localZero.1
    simpa only [map_add,map_smul,movePos,add_zero] using he
  · have he := congrArg (move i 1 (Or.inl rfl)) localZero.2
    simpa only [map_add,map_smul,movePos,add_zero] using he

private abbrev T8 := {v : Points 8 // Tangent optEight v}

private noncomputable def A (i : Fin 8) (v : T8) : ℝ :=
  edgeD optEight v.1 i (i+1)

private noncomputable def B (i : Fin 8) (v : T8) : ℝ :=
  edgeD optEight v.1 i (i+2)

private noncomputable def F (i : Fin 8) (v : T8) : ℝ := ⟪v.1 i, optEight (i+2)⟫
private noncomputable def G (i : Fin 8) (v : T8) : ℝ := ⟪v.1 i, optEight (i+6)⟫

private lemma express (i : Fin 8) (v : T8) :
    2 * A i v = -F i v - c * G i v - c * F (i+1) v - G (i+1) v := by
  have h (i : Fin 8) : ⟪v.1 i, optEight i⟫ = 0 := (real_inner_comm _ _).trans (v.2 i)
  have e1 := congrArg (fun z : E => ⟪v.1 i,z⟫) (localEq i).1
  have e2 := congrArg (fun z : E => ⟪v.1 (i+1),z⟫) (localEq (i+1)).2
  simp only [inner_add_right,real_inner_smul_right,h,mul_zero] at e1 e2
  rw [show i+1+7=i by rw [add_assoc, show (1:Fin 8)+7=0 by decide,add_zero]] at e2
  unfold A edgeD F G
  rw [real_inner_comm (v.1 (i+1)) (optEight i)]
  linarith only [e1,e2]

private lemma expressB (i : Fin 8) (v : T8) : B i v = F i v + G (i+2) v := by
  unfold B edgeD F G
  rw [show i+2+6=i by rw [add_assoc, show (2:Fin 8)+6=0 by decide,add_zero],
    real_inner_comm (v.1 (i+2)) (optEight i)]

-- Equilibrium of edge weights at every index gives a dependence.
private lemma shiftSum (f : Fin 8 → ℝ) (j : Fin 8) :
    ∑ i, f (i+j) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight j) f

private lemma stress (μ w : Fin 8 → ℝ)
    (hm : ∀ i, μ i + c * μ (i-1) = 2*w i)
    (hn : ∀ i, c * μ i + μ (i-1) = 2*w (i-2)) (v : T8) :
    (∑ i, μ i * A i v) + (∑ i, w i * B i v) = 0 := by
  have ht : (∑ i, μ i * (2*A i v)) + (∑ i, (2*w i) * B i v) = 0 := by
    have hx :
        (∑ i, μ i * (2*A i v)) =
        (∑ i, μ i * (-F i v - c * G i v)) +
        (∑ i, μ (i-1) * (-c * F i v - G i v)) := by
      rw [← shiftSum (fun i => μ (i-1) * (-c*F i v-G i v)) 1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [express, add_sub_cancel_right]
      ring
    have hy :
        (∑ i, (2*w i) * B i v) =
        (∑ i, (2*w i)*F i v) + (∑ i, (2*w (i-2))*G i v) := by
      rw [← shiftSum (fun i => (2*w (i-2))*G i v) 2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expressB, add_sub_cancel_right]
      ring
    rw [hx,hy,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hm, ← hn]
    ring
  apply (mul_eq_zero.mp (show 2*((∑ i, μ i * A i v) + (∑ i, w i * B i v)) = 0 from
    ?_)).resolve_left (by norm_num)
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← ht]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private lemma positive (v : T8) :
    (∑ i, 2 * A i v) + (∑ i, (1+c) * B i v) = 0 :=
  stress (fun _ => 2) (fun _ => 1+c) (fun _ => by ring) (fun _ => by ring) v

-- A velocity is prescribed by its pairings with the spanning family.
private lemma rotate {n : ℕ} {X v : Points n} (h : FullRank X)
    (hv : Tangent X v) (hd : ∀ i j, i < j → edgeD X v i j = 0) : Rotational X v := by
  have he (i j : Fin n) : ⟪v i,X j⟫ + ⟪X i,v j⟫ = 0 := by
    rcases lt_trichotomy i j with hl | rfl | hg
    · exact hd i j hl
    · rw [real_inner_comm (X i) (v i), hv, add_zero]
    · rw [real_inner_comm (X j) (v i), real_inner_comm (v j) (X i), add_comm]
      exact hd j i hg
  have mem (u : E) : u ∈ Submodule.span ℝ (Set.range X) := h.symm ▸ Submodule.mem_top
  have ex (u : E) : ∃ w : E, ∀ i, ⟪w, X i⟫ + ⟪u, v i⟫ = 0 := by
    induction mem u using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨v i, he i⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨wa, ha⟩ := ha
      obtain ⟨wb, hb⟩ := hb
      exact ⟨wa + wb, fun i => by simp only [inner_add_left]; linarith [ha i, hb i]⟩
    | smul r a _ ha =>
      obtain ⟨w, hw⟩ := ha
      exact ⟨r • w, fun i => by
        simp only [real_inner_smul_left, ← mul_add, hw, mul_zero]⟩
  choose A hA using ex
  have unique {a b : E} (hab : ∀ i, ⟪a,X i⟫ = ⟪b,X i⟫) : a = b := by
    have hh (z : E) : ⟪a-b,z⟫ = 0 := by
      induction mem z using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        rw [inner_sub_left, hab, sub_self]
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul _ _ _ ha => rw [real_inner_smul_right, ha, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hh _))
  let L : E →ₗ[ℝ] E := {
    toFun := A
    map_add' := fun a b => unique fun i => by
      rw [inner_add_left]
      have h := hA (a+b) i
      rw [inner_add_left] at h
      linarith [hA a i, hA b i]
    map_smul' := fun r a => unique fun i => by
      rw [RingHom.id_apply, real_inner_smul_left]
      have h := hA (r • a) i
      rw [real_inner_smul_left] at h
      linear_combination h - r * hA a i }
  have hL (i : Fin n) : v i = L (X i) := unique fun j => by
    change ⟪v i, X j⟫ = ⟪A (X i), X j⟫
    linarith [he i j, hA (X i) j]
  refine ⟨L, ?_, hL⟩
  intro a b
  induction mem b using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [← hL]
    exact hA a i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, inner_add_right, inner_add_right]; linarith
  | smul r x _ hx => rw [map_smul, real_inner_smul_right, real_inner_smul_right,
      ← mul_add, hx, mul_zero]

private lemma allZero (v : T8) (hv : contactD optEight codeQ v.1) :
    (∀ i, A i v = 0) ∧ (∀ i, B i v = 0) := by
  have le (i j : Fin 8) (h : i ≠ j) (ht : ⟪optEight i,optEight j⟫ = codeQ) :
      edgeD optEight v.1 i j ≤ 0 := by
    rcases h.lt_or_gt with h|h
    · exact hv _ _ h ht
    · have hm := hv j i h ((real_inner_comm _ _).trans ht)
      unfold edgeD at *
      rw [real_inner_comm (optEight j) (v.1 i), real_inner_comm (v.1 j) (optEight i), add_comm]
      exact hm
  have h1 : 0 < 1+c := by linarith [cpos]
  have ha (i : Fin 8) (_ : i ∈ (Finset.univ : Finset (Fin 8))) : 2*A i v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (le _ _ (fun e => absurd (add_left_cancel (show i+0=i+1 from (add_zero i).trans e))
        (by decide)) (one i))
  have hb (i : Fin 8) (_ : i ∈ (Finset.univ : Finset (Fin 8))) : (1+c)*B i v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1.le
      (le _ _ (fun e => absurd (add_left_cancel (show i+0=i+2 from (add_zero i).trans e))
        (by decide)) (two i))
  have hz := positive v
  have xa := Finset.sum_nonpos ha
  have xb := Finset.sum_nonpos hb
  have x := (Finset.sum_eq_zero_iff_of_nonpos ha).mp (by linarith only [hz,xa,xb])
  have y := (Finset.sum_eq_zero_iff_of_nonpos hb).mp (by linarith only [hz,xa,xb])
  exact ⟨fun i => (mul_eq_zero.mp (x i (Finset.mem_univ _))).resolve_left (by norm_num),
    fun i => (mul_eq_zero.mp (y i (Finset.mem_univ _))).resolve_left h1.ne'⟩

-- Consecutive triangles span E.  After removing the motion on the first
-- triangle, each new velocity pairs to zero with a spanning triple.
private lemma rigid8 (v : T8) (ha : ∀ i, A i v=0) (hb : ∀ i, B i v=0) :
    Rotational optEight v.1 := by
  let Y : Points 3 := ![v.1 0,v.1 1,v.1 2]
  have hY : Tangent (tri 0) Y := by
    intro i
    fin_cases i
    · exact v.2 0
    · exact v.2 1
    · exact v.2 2
  have he : ∀ i j, i < j → edgeD (tri 0) Y i j=0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
    · exact ha 0
    · exact hb 0
    · exact ha 1
  obtain ⟨L,hL,hy⟩ := rotate (triFull 0) hY he
  have nxt (i : Fin 8) (h0 : v.1 i = L (optEight i))
      (h1 : v.1 (i+1) = L (optEight (i+1))) :
      v.1 (i+2) = L (optEight (i+2)) := by
    let d := v.1 (i+2) - L (optEight (i+2))
    have hx (k : Fin 8) (hk : v.1 k = L (optEight k))
        (hd : edgeD optEight v.1 k (i+2) = 0) :
        ⟪optEight k, d⟫ = 0 := by
      unfold edgeD at hd
      rw [hk] at hd
      unfold d
      rw [inner_sub_right]
      linarith only [hd,hL (optEight k) (optEight (i+2))]
    have h2 : ⟪optEight (i+2), d⟫ = 0 := by
      have hs := hL (optEight (i+2)) (optEight (i+2))
      rw [real_inner_comm (optEight (i+2)) (L (optEight (i+2)))] at hs
      unfold d
      rw [inner_sub_right, v.2]
      linarith
    have htri (k : Fin 3) : ⟪tri i k,d⟫ = 0 := by
      fin_cases k
      · exact hx i h0 (hb i)
      · apply hx (i+1) h1
        have e := ha (i+1)
        unfold A at e
        rw [add_assoc, show (1:Fin 8)+1=2 by decide] at e
        exact e
      · exact h2
    have hd : d ∈ Submodule.span ℝ (Set.range (tri i)) := by
      rw [show Submodule.span ℝ (Set.range (tri i)) = ⊤ from triFull i]
      exact Submodule.mem_top
    have horth (x : E) (hx : x ∈ Submodule.span ℝ (Set.range (tri i))) : ⟪x,d⟫ = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨k,rfl⟩ := hx; exact htri k
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
      | smul _ _ _ hx => rw [real_inner_smul_left,hx,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth d hd))
  have h0 : v.1 0 = L (optEight 0) := hy 0
  have h1 : v.1 1 = L (optEight 1) := hy 1
  have h2 : v.1 2 = L (optEight 2) := hy 2
  have h3 := nxt 1 h1 h2
  have h4 := nxt 2 h2 h3
  have h5 := nxt 3 h3 h4
  have h6 := nxt 4 h4 h5
  have h7 := nxt 5 h5 h6
  refine ⟨L,hL,?_⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private noncomputable def rows (I : Set (Fin 8)) : Submodule ℝ (T8 → ℝ) :=
  Submodule.span ℝ (Set.range B ∪ A '' I)

private lemma reform (I : Set (Fin 8)) (r : ℕ) :
    contact8Rank I r ↔ Module.finrank ℝ (rows I) = r := by
  let S := {p : Fin 8 × Fin 8 | p.2=p.1+2 ∨ (p.1 ∈ I ∧ p.2=p.1+1)}
  let R := fun p : S => fun v : T8 => edgeD optEight v.1 p.1.1 p.1.2
  have h : Set.range R = Set.range B ∪ A '' I := by
    ext z
    constructor
    · rintro ⟨⟨⟨i,j⟩,h⟩,rfl⟩
      change j=i+2 ∨ i ∈ I ∧ j=i+1 at h
      rcases h with rfl|⟨hi,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,hi,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨⟨(i,i+2),Or.inl rfl⟩,rfl⟩
      · exact ⟨⟨(i,i+1),Or.inr ⟨hi,rfl⟩⟩,rfl⟩
  change Module.finrank ℝ (Submodule.span ℝ (Set.range R)) = r ↔ _
  rw [h]; rfl

private lemma monoRows {I J : Set (Fin 8)} (h : I ⊆ J) : rows I ≤ rows J :=
  Submodule.span_mono (Set.union_subset_union (Set.Subset.refl _) (Set.image_mono h))

private lemma memB (I : Set (Fin 8)) (i : Fin 8) : B i ∈ rows I :=
  Submodule.subset_span (Or.inl ⟨i,rfl⟩)

private lemma memA {I : Set (Fin 8)} {i : Fin 8} (hi : i ∈ I) : A i ∈ rows I :=
  Submodule.subset_span (Or.inr ⟨i,hi,rfl⟩)

private lemma eliminate (I : Set (Fin 8)) (j : Fin 8) (μ w : Fin 8 → ℝ)
    (hm : ∀ i, μ i + c * μ (i-1) = 2*w i)
    (hn : ∀ i, c * μ i + μ (i-1) = 2*w (i-2)) (hj : μ j = 1)
    (hz : ∀ i, i ≠ j → μ i = 0 ∨ i ∈ I) : A j ∈ rows I := by
  have he : (∑ i, μ i • A i) + (∑ i, w i • B i) = 0 := by
    funext v
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact stress μ w hm hn v
  have hs : ∑ i ∈ Finset.univ.erase j, μ i • A i ∈ rows I := by
    refine Submodule.sum_mem _ fun i hi => ?_
    rcases hz i (Finset.mem_erase.mp hi).1 with hp | hp
    · rw [hp, zero_smul]
      exact (rows I).zero_mem
    · exact (rows I).smul_mem _ (memA hp)
  have ht : ∑ i, w i • B i ∈ rows I :=
    Submodule.sum_mem _ fun i _ => (rows I).smul_mem _ (memB I i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, one_smul, add_assoc] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact (rows I).neg_mem ((rows I).add_mem hs ht)

private def J₀ : Finset (Fin 8) := {1,2,3,5,6}
private def J₁ : Finset (Fin 8) := {0,3,4,6,7}

private lemma drop0 : A 0 ∈ rows J₀ := by
  let μ : Fin 8 → ℝ := ![1, (-c+3)/2, (-c+3)/2, 1, 0, (c-1)/2, (c-1)/2, 0]
  let w : Fin 8 → ℝ := ![(1)/2, (c+3)/4, (1)/2, (c+1)/4, (c)/2, (c-1)/4, (c)/2, (c+1)/4]
  refine eliminate J₀ 0 μ w ?_ ?_ rfl ?_
  · intro i
    fin_cases i
    · change (1) + c * (0) = 2 * ((1)/2)
      ring
    · change ((-c+3)/2) + c * (1) = 2 * ((c+3)/4)
      ring
    · change ((-c+3)/2) + c * ((-c+3)/2) = 2 * ((1)/2)
      linear_combination (-1)/2 * csq
    · change (1) + c * ((-c+3)/2) = 2 * ((c+1)/4)
      linear_combination (-1)/2 * csq
    · change (0) + c * (1) = 2 * ((c)/2)
      ring
    · change ((c-1)/2) + c * (0) = 2 * ((c-1)/4)
      ring
    · change ((c-1)/2) + c * ((c-1)/2) = 2 * ((c)/2)
      linear_combination (1)/2 * csq
    · change (0) + c * ((c-1)/2) = 2 * ((c+1)/4)
      linear_combination (1)/2 * csq
  · intro i
    fin_cases i
    · change c * (1) + (0) = 2 * ((c)/2)
      ring
    · change c * ((-c+3)/2) + (1) = 2 * ((c+1)/4)
      linear_combination (-1)/2 * csq
    · change c * ((-c+3)/2) + ((-c+3)/2) = 2 * ((1)/2)
      linear_combination (-1)/2 * csq
    · change c * (1) + ((-c+3)/2) = 2 * ((c+3)/4)
      ring
    · change c * (0) + (1) = 2 * ((1)/2)
      ring
    · change c * ((c-1)/2) + (0) = 2 * ((c+1)/4)
      linear_combination (1)/2 * csq
    · change c * ((c-1)/2) + ((c-1)/2) = 2 * ((c)/2)
      linear_combination (1)/2 * csq
    · change c * (0) + ((c-1)/2) = 2 * ((c-1)/4)
      ring
  · intro i h
    fin_cases i
    · exact absurd rfl h
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl

private lemma drop1 : A 1 ∈ rows J₁ := by
  let μ : Fin 8 → ℝ := ![(-c+3)/2, 1, 0, (c-1)/2, (c-1)/2, 0, 1, (-c+3)/2]
  let w : Fin 8 → ℝ := ![(1)/2, (c+1)/4, (c)/2, (c-1)/4, (c)/2, (c+1)/4, (1)/2, (c+3)/4]
  refine eliminate J₁ 1 μ w ?_ ?_ rfl ?_
  · intro i
    fin_cases i
    · change ((-c+3)/2) + c * ((-c+3)/2) = 2 * ((1)/2)
      linear_combination (-1)/2 * csq
    · change (1) + c * ((-c+3)/2) = 2 * ((c+1)/4)
      linear_combination (-1)/2 * csq
    · change (0) + c * (1) = 2 * ((c)/2)
      ring
    · change ((c-1)/2) + c * (0) = 2 * ((c-1)/4)
      ring
    · change ((c-1)/2) + c * ((c-1)/2) = 2 * ((c)/2)
      linear_combination (1)/2 * csq
    · change (0) + c * ((c-1)/2) = 2 * ((c+1)/4)
      linear_combination (1)/2 * csq
    · change (1) + c * (0) = 2 * ((1)/2)
      ring
    · change ((-c+3)/2) + c * (1) = 2 * ((c+3)/4)
      ring
  · intro i
    fin_cases i
    · change c * ((-c+3)/2) + ((-c+3)/2) = 2 * ((1)/2)
      linear_combination (-1)/2 * csq
    · change c * (1) + ((-c+3)/2) = 2 * ((c+3)/4)
      ring
    · change c * (0) + (1) = 2 * ((1)/2)
      ring
    · change c * ((c-1)/2) + (0) = 2 * ((c+1)/4)
      linear_combination (1)/2 * csq
    · change c * ((c-1)/2) + ((c-1)/2) = 2 * ((c)/2)
      linear_combination (1)/2 * csq
    · change c * (0) + ((c-1)/2) = 2 * ((c-1)/4)
      ring
    · change c * (1) + (0) = 2 * ((c)/2)
      ring
    · change c * ((-c+3)/2) + (1) = 2 * ((c+1)/4)
      linear_combination (-1)/2 * csq
  · intro i h
    fin_cases i
    · exact Or.inr (by decide)
    · exact absurd rfl h
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)

private lemma drop2 : A 2 ∈ rows J₁ := by
  let μ : Fin 8 → ℝ := ![-1, 0, 1, -c+1, 1, 0, -1, c-1]
  let w : Fin 8 → ℝ := ![(c)/2, (-c)/2, (1)/2, (1)/2, (-c)/2, (c)/2, (-1)/2, (-1)/2]
  refine eliminate J₁ 2 μ w ?_ ?_ rfl ?_
  · intro i
    fin_cases i
    · change (-1) + c * (c-1) = 2 * ((c)/2)
      linear_combination 1 * csq
    · change (0) + c * (-1) = 2 * ((-c)/2)
      ring
    · change (1) + c * (0) = 2 * ((1)/2)
      ring
    · change (-c+1) + c * (1) = 2 * ((1)/2)
      ring
    · change (1) + c * (-c+1) = 2 * ((-c)/2)
      linear_combination -1 * csq
    · change (0) + c * (1) = 2 * ((c)/2)
      ring
    · change (-1) + c * (0) = 2 * ((-1)/2)
      ring
    · change (c-1) + c * (-1) = 2 * ((-1)/2)
      ring
  · intro i
    fin_cases i
    · change c * (-1) + (c-1) = 2 * ((-1)/2)
      ring
    · change c * (0) + (-1) = 2 * ((-1)/2)
      ring
    · change c * (1) + (0) = 2 * ((c)/2)
      ring
    · change c * (-c+1) + (1) = 2 * ((-c)/2)
      linear_combination -1 * csq
    · change c * (1) + (-c+1) = 2 * ((1)/2)
      ring
    · change c * (0) + (1) = 2 * ((1)/2)
      ring
    · change c * (-1) + (0) = 2 * ((-c)/2)
      ring
    · change c * (c-1) + (-1) = 2 * ((c)/2)
      linear_combination 1 * csq
  · intro i h
    fin_cases i
    · exact Or.inr (by decide)
    · exact Or.inl rfl
    · exact absurd rfl h
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)

private lemma drop4 : A 4 ∈ rows J₀ := by
  let μ : Fin 8 → ℝ := ![0, (c+1)/2, (-c+1)/2, 1, 1, (-c+1)/2, (c+1)/2, 0]
  let w : Fin 8 → ℝ := ![0, (c+1)/4, (c+1)/2, (-c+1)/4, (c+1)/2, (c+1)/4, 0, (3*c+1)/4]
  refine eliminate J₀ 4 μ w ?_ ?_ rfl ?_
  · intro i
    fin_cases i
    · change (0) + c * (0) = 2 * (0)
      ring
    · change ((c+1)/2) + c * (0) = 2 * ((c+1)/4)
      ring
    · change ((-c+1)/2) + c * ((c+1)/2) = 2 * ((c+1)/2)
      linear_combination (1)/2 * csq
    · change (1) + c * ((-c+1)/2) = 2 * ((-c+1)/4)
      linear_combination (-1)/2 * csq
    · change (1) + c * (1) = 2 * ((c+1)/2)
      ring
    · change ((-c+1)/2) + c * (1) = 2 * ((c+1)/4)
      ring
    · change ((c+1)/2) + c * ((-c+1)/2) = 2 * (0)
      linear_combination (-1)/2 * csq
    · change (0) + c * ((c+1)/2) = 2 * ((3*c+1)/4)
      linear_combination (1)/2 * csq
  · intro i
    fin_cases i
    · change c * (0) + (0) = 2 * (0)
      ring
    · change c * ((c+1)/2) + (0) = 2 * ((3*c+1)/4)
      linear_combination (1)/2 * csq
    · change c * ((-c+1)/2) + ((c+1)/2) = 2 * (0)
      linear_combination (-1)/2 * csq
    · change c * (1) + ((-c+1)/2) = 2 * ((c+1)/4)
      ring
    · change c * (1) + (1) = 2 * ((c+1)/2)
      ring
    · change c * ((-c+1)/2) + (1) = 2 * ((-c+1)/4)
      linear_combination (-1)/2 * csq
    · change c * ((c+1)/2) + ((-c+1)/2) = 2 * ((c+1)/2)
      linear_combination (1)/2 * csq
    · change c * (0) + ((c+1)/2) = 2 * ((c+1)/4)
      ring
  · intro i h
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact absurd rfl h
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl

private lemma drop5 : A 5 ∈ rows J₁ := by
  let μ : Fin 8 → ℝ := ![(c+1)/2, 0, 0, (c+1)/2, (-c+1)/2, 1, 1, (-c+1)/2]
  let w : Fin 8 → ℝ := ![0, (3*c+1)/4, 0, (c+1)/4, (c+1)/2, (-c+1)/4, (c+1)/2, (c+1)/4]
  refine eliminate J₁ 5 μ w ?_ ?_ rfl ?_
  · intro i
    fin_cases i
    · change ((c+1)/2) + c * ((-c+1)/2) = 2 * (0)
      linear_combination (-1)/2 * csq
    · change (0) + c * ((c+1)/2) = 2 * ((3*c+1)/4)
      linear_combination (1)/2 * csq
    · change (0) + c * (0) = 2 * (0)
      ring
    · change ((c+1)/2) + c * (0) = 2 * ((c+1)/4)
      ring
    · change ((-c+1)/2) + c * ((c+1)/2) = 2 * ((c+1)/2)
      linear_combination (1)/2 * csq
    · change (1) + c * ((-c+1)/2) = 2 * ((-c+1)/4)
      linear_combination (-1)/2 * csq
    · change (1) + c * (1) = 2 * ((c+1)/2)
      ring
    · change ((-c+1)/2) + c * (1) = 2 * ((c+1)/4)
      ring
  · intro i
    fin_cases i
    · change c * ((c+1)/2) + ((-c+1)/2) = 2 * ((c+1)/2)
      linear_combination (1)/2 * csq
    · change c * (0) + ((c+1)/2) = 2 * ((c+1)/4)
      ring
    · change c * (0) + (0) = 2 * (0)
      ring
    · change c * ((c+1)/2) + (0) = 2 * ((3*c+1)/4)
      linear_combination (1)/2 * csq
    · change c * ((-c+1)/2) + ((c+1)/2) = 2 * (0)
      linear_combination (-1)/2 * csq
    · change c * (1) + ((-c+1)/2) = 2 * ((c+1)/4)
      ring
    · change c * (1) + (1) = 2 * ((c+1)/2)
      ring
    · change c * ((-c+1)/2) + (1) = 2 * ((-c+1)/4)
      linear_combination (-1)/2 * csq
  · intro i h
    fin_cases i
    · exact Or.inr (by decide)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact absurd rfl h
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)

private lemma drop7 : A 7 ∈ rows J₀ := by
  let μ : Fin 8 → ℝ := ![0, -1, c-1, -1, 0, 1, -c+1, 1]
  let w : Fin 8 → ℝ := ![(c)/2, (-1)/2, (-1)/2, (c)/2, (-c)/2, (1)/2, (1)/2, (-c)/2]
  refine eliminate J₀ 7 μ w ?_ ?_ rfl ?_
  · intro i
    fin_cases i
    · change (0) + c * (1) = 2 * ((c)/2)
      ring
    · change (-1) + c * (0) = 2 * ((-1)/2)
      ring
    · change (c-1) + c * (-1) = 2 * ((-1)/2)
      ring
    · change (-1) + c * (c-1) = 2 * ((c)/2)
      linear_combination 1 * csq
    · change (0) + c * (-1) = 2 * ((-c)/2)
      ring
    · change (1) + c * (0) = 2 * ((1)/2)
      ring
    · change (-c+1) + c * (1) = 2 * ((1)/2)
      ring
    · change (1) + c * (-c+1) = 2 * ((-c)/2)
      linear_combination -1 * csq
  · intro i
    fin_cases i
    · change c * (0) + (1) = 2 * ((1)/2)
      ring
    · change c * (-1) + (0) = 2 * ((-c)/2)
      ring
    · change c * (c-1) + (-1) = 2 * ((c)/2)
      linear_combination 1 * csq
    · change c * (-1) + (c-1) = 2 * ((-1)/2)
      ring
    · change c * (0) + (-1) = 2 * ((-1)/2)
      ring
    · change c * (1) + (0) = 2 * ((c)/2)
      ring
    · change c * (-c+1) + (1) = 2 * ((-c)/2)
      linear_combination -1 * csq
    · change c * (1) + (-c+1) = 2 * ((1)/2)
      ring
  · intro i h
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact absurd rfl h

private lemma coverJ₀ : rows Set.univ ≤ rows J₀ := by
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,_,rfl⟩)
  · exact memB _ _
  · fin_cases i
    · exact drop0
    · exact memA (I := (↑J₀ : Set (Fin 8))) (i := 1) (by decide)
    · exact memA (I := (↑J₀ : Set (Fin 8))) (i := 2) (by decide)
    · exact memA (I := (↑J₀ : Set (Fin 8))) (i := 3) (by decide)
    · exact drop4
    · exact memA (I := (↑J₀ : Set (Fin 8))) (i := 5) (by decide)
    · exact memA (I := (↑J₀ : Set (Fin 8))) (i := 6) (by decide)
    · exact drop7

private lemma coverJ₁ : rows Set.univ ≤ rows J₁ := by
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,_,rfl⟩)
  · exact memB _ _
  · fin_cases i
    · exact memA (I := (↑J₁ : Set (Fin 8))) (i := 0) (by decide)
    · exact drop1
    · exact drop2
    · exact memA (I := (↑J₁ : Set (Fin 8))) (i := 3) (by decide)
    · exact memA (I := (↑J₁ : Set (Fin 8))) (i := 4) (by decide)
    · exact drop5
    · exact memA (I := (↑J₁ : Set (Fin 8))) (i := 6) (by decide)
    · exact memA (I := (↑J₁ : Set (Fin 8))) (i := 7) (by decide)

private noncomputable def family (I : Finset (Fin 8)) :
    Fin 8 ⊕ ↥I → T8 → ℝ := Sum.elim B (fun i => A i.1)

private lemma familySpan (I : Finset (Fin 8)) :
    rows I = Submodule.span ℝ (Set.range (family I)) := by
  unfold rows
  congr 1
  ext v
  constructor
  · rintro (⟨i,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr ⟨i,hi⟩,rfl⟩
  · rintro ⟨i|i,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i.1,i.2,rfl⟩

private lemma basisFamily (hM : M130) (hc : Configuration optEight)
    {I : Finset (Fin 8)} (hI : I.card = 5) (hcover : rows Set.univ ≤ rows I) :
    LinearIndependent ℝ (family I) := by
  classical
  obtain ⟨L,_,_,hL,hrange,_⟩ := hM 8 optEight hc full
  have hs (z : Vec 13) : normalSlice optEight (L z) := by
    change L z ∈ {v | normalSlice optEight v}
    rw [← hrange]
    exact ⟨z,rfl⟩
  let U : Vec 13 → T8 := fun x => ⟨L x, (hs x).1⟩
  let D : Vec 13 →ₗ[ℝ] (Fin 8 ⊕ ↥I → ℝ) := {
    toFun := fun x i => family I i (U x)
    map_add' := by
      intro x y
      funext i
      rcases i with i|i <;>
        simp only [family, Sum.elim_inl, Sum.elim_inr, B, A, edgeD, U, map_add, Pi.add_apply,
          inner_add_left, inner_add_right] <;> ring
    map_smul' := by
      intro r x
      funext i
      rcases i with i|i <;>
        simp only [family, Sum.elim_inl, Sum.elim_inr, B, A, edgeD, U, map_smul, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right] <;> ring }
  have hi : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hvan : rows Set.univ ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : T8 => ℝ)
        (U x)) := by
      apply le_trans hcover
      rw [familySpan,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact congrFun hx i
    have ha (i : Fin 8) : A i (U x) = 0 := hvan (memA (Set.mem_univ i))
    have hb (i : Fin 8) : B i (U x) = 0 := hvan (memB _ i)
    have hrot := rigid8 (U x) ha hb
    have hz := (hs x).2 (L x) hrot
    have ht (i : Fin 8) : L x i = 0 := by
      have hn (j : Fin 8) (_ : j ∈ (Finset.univ : Finset (Fin 8))) :
          0 ≤ ⟪L x j,L x j⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
      exact inner_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ _))
    apply hL
    rw [map_zero]
    exact funext ht
  have hd : Module.finrank ℝ (Vec 13) = Module.finrank ℝ (Fin 8 ⊕ ↥I → ℝ) := by
    simp [Vec,Fintype.card_sum,hI]
  have hf : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  apply Fintype.linearIndependent_iff.mpr
  intro a h j
  obtain ⟨x,hx⟩ := hf (fun i => if i=j then 1 else 0)
  have hj (i : Fin 8 ⊕ ↥I) : family I i (U x) = if i=j then 1 else 0 := congrFun hx i
  have he := congrFun h (U x)
  simpa [Finset.sum_apply, hj] using he

private lemma rankSubset {I J : Finset (Fin 8)} (hIJ : I ⊆ J)
    (hli : LinearIndependent ℝ (family J)) : contact8Rank I (8+I.card) := by
  let g : Fin 8 ⊕ ↥I → Fin 8 ⊕ ↥J := Sum.map id (fun i => ⟨i.1,hIJ i.2⟩)
  have hg : Function.Injective g := by
    rintro (i|i) (j|j) h <;> simp [g] at h ⊢
    · exact h
    · exact h
  have he : family I = family J ∘ g := by
    funext i
    rcases i with i|i <;> rfl
  rw [reform, familySpan, he, finrank_span_eq_card (hli.comp g hg)]
  simp

-- A Cayley step is enough; no smooth uniform choice of the quotient chart
-- is needed.  Applying I − tA/2 can only increase a norm.
private lemma cayley (A : E →ₗ[ℝ] E) (hA : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0)
    (t : ℝ) (ht : 0 < t) : ∃ Q : O, ∀ x v : E,
    ‖x + t • v - Q x‖ ≤ t * ‖v - A x - (t/2) • A v‖ := by
  let B : E →ₗ[ℝ] E := LinearMap.id - (t/2) • A
  let C : E →ₗ[ℝ] E := LinearMap.id + (t/2) • A
  have ortho (x : E) : ⟪x, (t/2) • A x⟫ = 0 := by
    rw [real_inner_smul_right]
    have h := hA x x
    rw [real_inner_comm x (A x)] at h
    rw [show ⟪x,A x⟫ = 0 by linarith, mul_zero]
  have eq (x : E) : ‖B x‖^2 = ‖x‖^2 + ‖(t/2) • A x‖^2 := by
    change ‖x - (t/2) • A x‖^2 = _
    rw [norm_sub_sq_real, ortho]; ring
  have hbc (x : E) : ‖B x‖ = ‖C x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [eq]
    change _ = ‖x + (t/2) • A x‖^2
    rw [norm_add_sq_real, ortho]; ring
  have hB (x : E) : ‖x‖ ≤ ‖B x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := hB x
    rw [hx, norm_zero] at h
    exact norm_le_zero_iff.mp h
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective B ⟨hinj, hsurj⟩
  let D := e.symm.toLinearMap.comp C
  have hD (x : E) : B (D x) = C x := e.apply_symm_apply _
  have hnorm (x : E) : ‖D x‖ = ‖x‖ := by
    have h2 (y : E) : ‖D (B y)‖ = ‖B y‖ := by
      have h3 : D (B y) = C y := by
        apply hinj
        rw [hD]
        change C (y - (t/2) • A y) = B (y + (t/2) • A y)
        rw [map_sub, map_smul, map_add, map_smul]
        change (y + (t/2) • A y) - (t/2) • (A y + (t/2) • A (A y)) =
          (y - (t/2) • A y) + (t/2) • (A y - (t/2) • A (A y))
        module
      rw [h3, hbc]
    obtain ⟨y, rfl⟩ := hsurj x
    exact h2 y
  let L : E →ₗᵢ[ℝ] E := ⟨D, hnorm⟩
  refine ⟨L.toLinearIsometryEquiv rfl, ?_⟩
  intro x v
  change ‖x + t • v - D x‖ ≤ _
  apply le_trans (hB _)
  rw [map_sub, map_add, map_smul, hD]
  change ‖(x - (t/2) • A x) + t • (v - (t/2) • A v) - (x + (t/2) • A x)‖ ≤ _
  rw [show (x - (t/2) • A x) + t • (v - (t/2) • A v) - (x + (t/2) • A x) =
    t • (v - A x - (t/2) • A v) by module]
  rw [norm_smul, Real.norm_of_nonneg ht.le]

private lemma bound_dot {n : ℕ} {Y : Points n} (hY : Configuration Y)
    {i j : Fin n} (h : i ≠ j) : ⟪Y i,Y j⟫ ≤ maxDot Y := by
  have hb : BddAbove (InnerValues Y) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u,v,_,rfl⟩
    have h := norm_sub_sq_real (Y u) (Y v)
    rw [hY.2 u, hY.2 v] at h
    change ⟪Y u,Y v⟫ ≤ 1
    nlinarith [sq_nonneg ‖Y u - Y v‖]
  apply le_csSup hb
  rcases h.lt_or_gt with hl | hg
  · exact ⟨i, j, hl, rfl⟩
  · exact ⟨j, i, hg, real_inner_comm _ _⟩

-- If no linear estimate worked, an optimally aligned displacement
-- would give an almost feasible velocity which no rotation improves.
private lemma bad {n : ℕ} {X : Points n} {q : ℝ} (hX : Configuration X)
    (hq : q ∈ InnerValues X) (hn : ¬ codeGrowth X q) (k : ℕ) :
    ∃ (t : ℝ) (v : Points n), 0 < t ∧ t ≤ 1/((k:ℝ)+1) ∧ ‖v‖ ≤ 1 ∧
      (∀ i, 2 * ⟪X i,v i⟫ + t*‖v i‖^2 = 0) ∧
      (∀ i j, i < j → ⟪X i,X j⟫ = q →
        edgeD X v i j + t*⟪v i,v j⟫ ≤ 1/((k:ℝ)+1)) ∧
      (∀ P : O, ¬ ∀ i, ‖X i + t • v i - P (X i)‖ ≤ t/2) := by
  let c := (k : ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨Y,hY,hy,hg⟩ : ∃ Y : Points n, Configuration Y ∧ dist X Y < 1/c ∧
      c * (maxDot Y-q) < dist (shape X) (shape Y) := by
    by_contra! hu
    exact hn ⟨c, 1/c, hc, one_div_pos.mpr hc, hu⟩
  let t := dist (shape X) (shape Y)
  have htle : 0 ≤ t := dist_nonneg
  obtain ⟨Q,σ,hm⟩ := (shape_dist_le_iff X Y htle).mp le_rfl
  let Z : Points n := fun i => Q (Y (σ i))
  have bound (i j : Fin n) (h : i < j) : ⟪Z i,Z j⟫ ≤ maxDot Y := by
    unfold Z
    rw [Q.inner_map_map]
    exact bound_dot hY (σ.injective.ne h.ne)
  have ht : 0 < t := by
    by_contra! h
    obtain ⟨i,j,hij,he⟩ := hq
    have eq (l : Fin n) : X l = Z l := sub_eq_zero.mp (norm_le_zero_iff.mp ((hm l).trans h))
    have hq' : q ≤ maxDot Y := by rw [he,eq i,eq j]; exact bound i j hij
    exact not_lt.mpr (h.trans (mul_nonneg hc.le (sub_nonneg.mpr hq'))) hg
  have ht' : t ≤ 1/c := by
    apply (shape_dist_le_iff X Y (one_div_pos.mpr hc).le).mpr
    refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
    change ‖X i-Y i‖ ≤ _
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist X Y i).trans hy.le
  let v : Points n := fun i => t⁻¹ • (Z i-X i)
  have he (i : Fin n) : Z i = X i + t • v i := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
  refine ⟨t,v,ht,ht',?_,?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), norm_sub_rev]
    apply le_trans (mul_le_mul_of_nonneg_left (hm i) (inv_nonneg.mpr ht.le))
    rw [inv_mul_cancel₀ ht.ne']
  · intro i
    have hnorm : ‖Z i‖ = 1 := (Q.norm_map _).trans (hY.2 _)
    have hs := congrArg (fun a : ℝ => a^2) hnorm
    rw [he, norm_add_sq_real, hX.2 i, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.le] at hs
    apply (mul_eq_zero.mp (show t * (2*⟪X i,v i⟫ + t*‖v i‖^2) = 0 from ?_)).resolve_left ht.ne'
    linarith only [hs]
  · intro i j hij heq
    have hg' : maxDot Y-q < t * (1/c) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ hc, mul_comm]
      exact hg
    have hi := bound i j hij
    rw [he i, he j] at hi
    simp only [inner_add_left, inner_add_right, heq,
      real_inner_smul_left, real_inner_smul_right] at hi
    apply (mul_le_mul_iff_right₀ ht).mp
    unfold edgeD
    change _ ≤ t * (1/c)
    linarith only [hi,hg']
  · intro P hp
    have h' : t ≤ t/2 := by
      apply (shape_dist_le_iff X Y (half_pos ht).le).mpr
      refine ⟨Q.trans P.symm, σ, fun i => ?_⟩
      rw [← P.norm_map, map_sub]
      change ‖P (X i) - P (P.symm (Z i))‖ ≤ t/2
      rw [P.apply_symm_apply, norm_sub_rev, he]
      exact hp i
    linarith

private lemma growth {n : ℕ} {X : Points n} {q : ℝ} (hX : Configuration X)
    (hq : q ∈ InnerValues X)
    (rigid : ∀ v, Tangent X v → contactD X q v → Rotational X v) :
    codeGrowth X q := by
  by_contra hn
  choose t V ht ht' hb htan hcont hmin using bad hX hq hn
  have hb' (k : ℕ) : V k ∈ Metric.closedBall (0 : Points n) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb k
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0 : Points n) 1).tendsto_subseq hb'
  have h0 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 : Tendsto (fun k => t (φ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0.comp hφ.tendsto_atTop)
      (fun k => (ht (φ k)).le) (fun k => ht' (φ k))
  have hv0 (i : Fin n) : Tendsto (fun k => V (φ k) i) atTop (𝓝 (v i)) :=
    tendsto_pi_nhds.mp hv i
  have htangent : Tangent X v := by
    intro i
    have hh : Tendsto (fun k => 2*⟪X i,V (φ k) i⟫ + t (φ k)*‖V (φ k) i‖^2)
        atTop (𝓝 (2*⟪X i,v i⟫ + 0 * ‖v i‖^2)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.inner (hv0 i))).add
        (ht0.mul ((hv0 i).norm.pow 2))
    have h' : 2*⟪X i,v i⟫ + 0 * ‖v i‖^2 = 0 := by
      exact tendsto_nhds_unique hh
        ((tendsto_const_nhds (x := (0:ℝ))).congr (fun k => (htan (φ k) i).symm))
    linarith
  have hcontact : contactD X q v := by
    intro i j hij he
    have hh : Tendsto (fun k =>
        edgeD X (V (φ k)) i j + t (φ k)*⟪V (φ k) i,V (φ k) j⟫)
        atTop (𝓝 (edgeD X v i j + 0 * ⟪v i,v j⟫)) :=
      (((hv0 i).inner tendsto_const_nhds).add (tendsto_const_nhds.inner (hv0 j))).add
        (ht0.mul ((hv0 i).inner (hv0 j)))
    simpa only [zero_mul,add_zero] using
      le_of_tendsto_of_tendsto' hh (h0.comp hφ.tendsto_atTop)
        (fun k => hcont (φ k) i j hij he)
  obtain ⟨A,hA,ha⟩ := rigid v htangent hcontact
  have hh : ∀ᶠ k in atTop, ∀ i,
      ‖V (φ k) i - A (X i) - (t (φ k)/2) • A (V (φ k) i)‖ ≤ 1/2 := by
    apply eventually_all.mpr
    intro i
    have hAi := (A.continuous_of_finiteDimensional.tendsto (v i)).comp (hv0 i)
    have hnorm : Tendsto (fun k =>
        ‖V (φ k) i - A (X i) - (t (φ k)/2) • A (V (φ k) i)‖) atTop (𝓝 0) := by
      have hh := (((hv0 i).sub (tendsto_const_nhds (x := A (X i)))).sub
        ((ht0.div_const 2).smul hAi)).norm
      simpa only [Function.comp_apply, zero_div, zero_smul, sub_zero,
        ← ha i, sub_self, norm_zero] using hh
    exact (hnorm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => h.le
  obtain ⟨k,hk⟩ := hh.exists
  obtain ⟨P,hP⟩ := cayley A hA (t (φ k)) (ht _)
  apply hmin (φ k) P
  intro i
  apply (hP _ _).trans
  exact (mul_le_mul_of_nonneg_left (hk i) (ht _).le).trans_eq (by ring)

end M534Work
open M534Work

theorem verifiedM534 (hM130 : M130) (hM146 : M146) (hM519 : M519) : M534 := by
  clear hM146
  have hc : Configuration optEight := hM519.1
  have hrig : ∀ v, Tangent optEight v → contactD optEight codeQ v → Rotational optEight v := by
    intro v hv he
    obtain ⟨ha,hb⟩ := allZero ⟨v,hv⟩ he
    exact rigid8 ⟨v,hv⟩ ha hb
  have h0 := basisFamily hM130 hc (I := J₀) (by decide) coverJ₀
  have h1 := basisFamily hM130 hc (I := J₁) (by decide) coverJ₁
  have hall : contact8Rank Set.univ 13 := by
    have hz := (reform _ _).mp (rankSubset (I := J₀) (fun _ hi => hi) h0)
    rw [reform, le_antisymm coverJ₀ (monoRows (Set.subset_univ _))]
    exact hz
  refine ⟨hasType8 hc, growth hc hM519.2.1.2 hrig, ?_, ?_, ?_, ?_, hall⟩
  · simpa using rankSubset (I := ∅) (Finset.empty_subset _) h0
  · intro j
    have ha (k : Fin 8) (h : ({k,k+4} : Finset (Fin 8)) ⊆ J₀) :
        contact8Rank {k,k+4} 10 := by
      have hk : k ≠ k+4 := fun e =>
        absurd (add_left_cancel (show k+0=k+4 from (add_zero k).trans e)) (by decide)
      simpa [hk] using rankSubset h h0
    have hb (k : Fin 8) (h : ({k,k+4} : Finset (Fin 8)) ⊆ J₁) :
        contact8Rank {k,k+4} 10 := by
      have hk : k ≠ k+4 := fun e =>
        absurd (add_left_cancel (show k+0=k+4 from (add_zero k).trans e)) (by decide)
      simpa [hk] using rankSubset h h1
    fin_cases j
    · exact hb 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact hb 3 (by decide)
    · exact hb 4 (by decide)
    · exact ha 5 (by decide)
    · exact ha 6 (by decide)
    · exact hb 7 (by decide)
  · have h := rankSubset (I := {1,2,5,6}) (by decide) h0
    simpa using h
  · let J : Set (Fin 8) := {1,2,3,5,6,7}
    have h : (↑J₀ : Set (Fin 8)) ⊆ J := by
      intro i hi
      fin_cases i <;> simp [J,J₀] at hi ⊢
    have e := le_antisymm (monoRows (Set.subset_univ J)) (coverJ₀.trans (monoRows h))
    exact (reform J 13).mpr (by rw [e]; exact (reform _ _).mp hall)

end Sphere.Proofs
