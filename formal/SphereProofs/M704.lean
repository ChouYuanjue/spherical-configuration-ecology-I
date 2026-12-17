import SphereTasks.Part1B
import SphereTasks.Part4
import SphereTasks.Part7
import SphereAudit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M704Proof

private lemma polarUnit {z : ℝ} (hz : z^2 < 1) (a : ℝ) : ‖polar z a‖ = 1 := by
  have h : ⟪polar z a, polar z a⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    let r := Real.sqrt (1-z^2)
    change r*Real.cos a*(r*Real.cos a) + r*Real.sin a*(r*Real.sin a) + z*z = 1
    calc
      _ = r^2*(Real.cos a^2 + Real.sin a^2) + z^2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, Real.sq_sqrt (sub_nonneg.mpr hz.le)]; ring
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (polar z a)]

private lemma longitude {z a b : ℝ} (hz : z^2 < 1) (ha : a ∈ Set.Ico 0 (2*Real.pi))
    (hb : b ∈ Set.Ico 0 (2*Real.pi)) (e : polar z a = polar z b) : a = b := by
  have hr := (Real.sqrt_pos.mpr (sub_pos.mpr hz)).ne'
  have x : Real.cos a = Real.cos b := mul_left_cancel₀ hr (congrArg (fun p : E => p 0) e)
  have y : Real.sin a = Real.sin b := mul_left_cancel₀ hr (congrArg (fun p : E => p 1) e)
  have eq : Real.cos (a-b) = 1 := by
    rw [Real.cos_sub, x, y, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp eq
  have hlo : (-1 : ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi)
    rw [hk]
    linarith [ha.1, hb.2]
  have hhi : (k : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi)
    rw [hk]
    linarith [hb.1, ha.2]
  have h0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hlo
    have : k < 1 := by exact_mod_cast hhi
    omega
  rw [h0, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk.symm

private lemma config {h : ℝ} (hp : 0 < h) (hq : h < 1) :
    Configuration (antiprism h) := by
  have hs : Real.sqrt h ^ 2 < 1 := by rwa [Real.sq_sqrt hp.le]
  have hn : (-Real.sqrt h)^2 < 1 := by rwa [neg_sq]
  have pi := Real.pi_pos
  have pos := Real.sqrt_pos.mpr hp
  have top (i : Fin 8) (hi : i.val < 4) :
      (i.val:ℝ) * (Real.pi/2) ∈ Set.Ico 0 (2*Real.pi) := by
    have : (i.val:ℝ) < 4 := by exact_mod_cast hi
    exact ⟨by positivity, by nlinarith⟩
  have bot (i : Fin 8) :
      ((i.val-4 : ℕ):ℝ) * (Real.pi/2) + Real.pi/4 ∈ Set.Ico 0 (2*Real.pi) := by
    have : ((i.val-4 : ℕ):ℝ) ≤ 3 := by exact_mod_cast (show i.val-4 ≤ 3 by omega)
    exact ⟨by positivity, by nlinarith⟩
  constructor
  · intro i j e
    unfold antiprism at e
    split_ifs at e with hi hj hj
    · have eq := longitude hs (top i hi) (top j hj) e
      exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (by positivity : Real.pi/2 ≠ 0) eq))
    · have : Real.sqrt h = -Real.sqrt h := congrArg (fun p : E => p 2) e
      linarith
    · have : -Real.sqrt h = Real.sqrt h := congrArg (fun p : E => p 2) e
      linarith
    · have eq := longitude hn (bot i) (bot j) e
      have : i.val-4 = j.val-4 := Nat.cast_injective
        (mul_right_cancel₀ (by positivity : Real.pi/2 ≠ 0) (add_right_cancel eq))
      omega
  · intro i
    unfold antiprism
    split
    · exact polarUnit hs _
    · exact polarUnit hn _

private lemma table {v : ℝ} (hv : v ∈ heightTable) : sqMin ≤ v ∧ v ≤ 1/3 := by
  have bound : sqMin ≤ 0.27 := by
    unfold sqMin
    rw [div_le_iff₀ (by positivity)]
    have hr : (7:ℝ)/5 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
    linarith
  simp only [heightTable, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> linarith

private lemma shifted (X : Points 8) :
    shiftSum X 1 = 28 + moment X 1 ∧
    shiftSum X 2 = 28 + 2*moment X 1 + moment X 2 ∧
    shiftSum X 3 = 28 + 3*moment X 1 + 3*moment X 2 + moment X 3 := by
  have size : (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (1:ℝ)) = 28 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum]
    have hc : (∑ i : Fin 8, (Finset.univ.filter (fun j => i < j)).card) = 28 := by decide
    rw [hc]; norm_num
  have two (t : ℝ) : (1+t)^2 = 1 + 2*t + t^2 := by ring
  have three (t : ℝ) : (1+t)^3 = 1 + 3*t + 3*t^2 + t^3 := by ring
  simp only [shiftSum, moment, Energy, dot, three, two, pow_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, size, and_self]

private lemma lower (hM121 : M121) (hM122 : M122) (hM416 : M416)
    (X : Points 8) (hx : UnitPoints X) {v : ℝ} (hv : v ∈ heightTable)
    (low : 48*(v-1/3)^2 ≤ moment X 1 + 4 + (moment X 2 - 20/3)) :
    Configuration (antiprism v) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 → shiftSum (antiprism v) k ≤ shiftSum X k := by
  obtain ⟨a, b⟩ := table hv
  have hy := config (lt_of_lt_of_le (by unfold sqMin; positivity) a) (b.trans_lt (by norm_num))
  obtain ⟨cent, hz, fr, _⟩ := hM416.2.2.2 v a b
  have tx : 0 ≤ tensorSq X 3 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ty : tensorSq (antiprism v) 3 = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    simp only [Fin.prod_univ_three]
    rw [hz (f 0) (f 1) (f 2), zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨x₁, _⟩ := hM122 _ _ hx
  obtain ⟨y₁, y₂⟩ := hM122 _ _ hy.2
  have x₃ := hM121 _ 3 X hx
  have y₃ := hM121 _ 3 _ hy.2
  unfold Centered at cent
  rw [cent, norm_zero] at y₁
  rw [fr] at y₂
  rw [ty] at y₃
  norm_num at x₁ y₁ y₂ x₃ y₃
  obtain ⟨p,q,r⟩ := shifted X
  obtain ⟨p',q',r'⟩ := shifted (antiprism v)
  refine ⟨hy, ?_⟩
  intro k hk hk'
  have nn := sq_nonneg ‖∑ i, X i‖
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl <;> linarith

private lemma compare (hm : M402) {X Y : Points 8} (hx : Configuration X)
    (hy : Configuration Y) (low : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → shiftSum Y k ≤ shiftSum X k)
    (high : ∀ k : ℕ, 4 ≤ k → shiftSum Y k < shiftSum X k) : ¬ Realizable X := by
  have chk (k : ℕ) :
      combinedTest X 0 (fun _ : Fin 1 => Y) (fun _ => 1) k =
      (shiftSum X (k+1)-shiftSum Y (k+1))/((k:ℝ)+1) := by
    simp [combinedTest, edgePowerD, edgeD]
  refine hm 8 1 X 0 (fun _ => Y) (fun _ => 1) hx (by intro i; simp)
    (fun _ => ⟨hy, le_of_lt zero_lt_one⟩) ?_ ⟨3, ?_⟩
  · intro k
    rw [chk]
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    by_cases h : k+1 ≤ 3
    · exact low _ (by omega) h
    · exact (high _ (by omega)).le
  · rw [chk]
    exact div_pos (sub_pos.mpr (high _ (by decide))) (by positivity)

end M704Proof

theorem verifiedM704 (hM702 : M702) (hM703 : M703) (hM121 : M121) (hM122 : M122) (hM402 : M402) (hM416 : M416) : M704 := by
  intro X hr ht
  obtain ⟨a, b, c, d, box, ba, cd, da, aa, e, cap⟩ := hM702 X hr ht
  refine ⟨?_, a,b,c,d,box,ba,cd,da,e⟩
  let Y := signedHeights a b c d
  obtain ⟨Q, σ, he⟩ := (shape_eq_iff Y X).mp e.symm
  have H : Configuration X := hr.choose_spec.2.1
  have hy : Configuration Y := by
    constructor
    · intro i j h
      rw [he i, he j] at h
      exact σ.injective (H.1 (Q.injective h))
    · intro i
      rw [he, Q.norm_map, H.2]
  have dotEq (i j : Fin 8) : ⟪Y i,Y j⟫ = ⟪X (σ i), X (σ j)⟫ := by
    rw [he, he, Q.inner_map_map]
  have upper : MaxLe Y (121/200) := by
    intro i j hij
    rw [dotEq]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h
    · exact (cap _ _ h).le
    · rw [real_inner_comm]
      exact (cap _ _ h).le
  intro i j hij
  by_contra! bad
  have bound : (2:ℝ)/5 ≤ maxDot Y := by
    have hb : BddAbove (InnerValues Y) := by
      refine ⟨121/200, ?_⟩
      rintro _ ⟨r,s,rs,rfl⟩
      exact upper _ _ rs
    apply bad.trans
    apply le_csSup hb
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hij.ne) with h | h
    · exact ⟨_, _, h, by rw [dotEq, σ.apply_symm_apply, σ.apply_symm_apply]⟩
    · exact ⟨_, _, h, by rw [dotEq, σ.apply_symm_apply, σ.apply_symm_apply, real_inner_comm]⟩
  obtain ⟨v, hv, lo, hi⟩ := hM703 a b c d box.2.1.le ba.le box.2.2.1.le cd.le da aa upper bound
  obtain ⟨conf, chk⟩ := M704Proof.lower hM121 hM122 hM416 Y hy.2 hv lo
  exact M704Proof.compare hM402 hy conf chk hi (realizable_of_shape_eq hy e.symm hr)

end Sphere.Proofs
