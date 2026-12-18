/- The weighted power inequality is adapted from Ying, M430 at
6e3f21424ba2d3518db2aa7e4eae2bdc404b0971, under CC BY-NC 4.0. -/
import SphereTasks.Part4
import Mathlib.Analysis.MeanInequalities

namespace Sphere.Work.M722
open Sphere.Tasks
open scoped BigOperators

private theorem tangent_power (z r : ℝ) (hz : 0 ≤ z) (hr : 0 < r) (hr1 : r ≤ 1) :
    z - 1 + r ≤ r * z ^ (1/r) := by
  have hexp : 1 ≤ 1/r := (one_le_div₀ hr).2 hr1
  have hs : -1 ≤ z - 1 := by linarith
  have hbase := one_add_mul_self_le_rpow_one_add hs hexp
  have harg : 1 + (z - 1) = z := by ring
  rw [harg] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase hr.le
  have hsimp : r * (1 + 1/r * (z - 1)) = z - 1 + r := by
    field_simp
    ring
  rw [hsimp] at hmul
  exact hmul

private theorem holder_conjugate {a : ℕ} (ha : 1 < a) :
    ((a:ℝ)/((a:ℝ)-1)).HolderConjugate (a:ℝ) := by
  rw [Real.holderConjugate_iff]
  constructor
  · have haR : (1:ℝ) < (a:ℝ) := by exact_mod_cast ha
    have ha1 : 0 < (a:ℝ)-1 := by linarith
    rw [one_lt_div₀ ha1]
    linarith
  · have haR : (1:ℝ) < (a:ℝ) := by exact_mod_cast ha
    field_simp
    ring

set_option maxHeartbeats 2000000 in
private theorem weightedM : M430 := by
  intro m a k z w ha hak hw
  let r : ℝ := (a:ℝ)/k
  let p : ℝ := (a:ℝ)/((a:ℝ)-1)
  let B : ℝ := (∑ i, (w i)^p)^(1/p)
  have ha' : 1 < (a:ℝ) := by exact_mod_cast ha
  have hk : (a:ℝ) ≤ (k:ℝ) := by exact_mod_cast hak
  have haPos : (0:ℝ) < (a:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hkPos : (0:ℝ) < (k:ℝ) := lt_of_lt_of_le haPos hk
  have hrpos : 0 < r := by dsimp [r]; exact div_pos haPos hkPos
  have hrle : r ≤ 1 := by dsimp [r]; exact (div_le_one hkPos).2 hk
  have hp : 1 < p := by
    dsimp [p]
    have ha1 : 0 < (a:ℝ)-1 := by linarith
    rw [one_lt_div₀ ha1]
    linarith
  have hqpos : 0 < 1/p := by positivity
  have hmain : (∑ i, w i*(z i-1+r)) ≤
      r * B * (∑ i, (z i)^k)^((1:ℝ)/a) := by
    calc
      _ ≤ r * ∑ i, w i * (z i)^(1/r) := by
        calc
          _ ≤ ∑ i, r * (w i * (z i)^(1/r)) := by
            apply Finset.sum_le_sum
            intro i _
            have hi := tangent_power (z i) r (hw i).1 hrpos hrle
            nlinarith [mul_le_mul_of_nonneg_left hi (hw i).2]
          _ = _ := by rw [Finset.mul_sum]
      _ ≤ r * ((∑ i, (w i)^p)^(1/p) * (∑ i, ((z i)^(1/r))^(a:ℝ))^(1/(a:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hrpos.le
        exact Real.inner_le_Lp_mul_Lq_of_nonneg
          (s := Finset.univ) (f := w) (g := fun i => (z i)^(1/r))
          (p := p) (q := (a:ℝ)) (by simpa [p] using holder_conjugate ha)
          (fun i _ => (hw i).2) (fun i _ => Real.rpow_nonneg (hw i).1 _)
      _ = _ := by
        have hsum : (∑ i, ((z i)^(1/r))^(a:ℝ)) = ∑ i, (z i)^k := by
          apply Finset.sum_congr rfl
          intro i _
          have hrid : (1/r) * (a:ℝ) = (k:ℝ) := by dsimp [r]; field_simp
          calc
            ((z i)^(1/r))^(a:ℝ) = (z i)^((1/r)*(a:ℝ)) := by
              rw [← Real.rpow_mul (hw i).1]
            _ = (z i)^k := by rw [hrid, Real.rpow_natCast]
        rw [hsum]
        have hroot : (1/(a:ℝ)) = (1:ℝ)/a := rfl
        rw [hroot]
        dsimp [B]
        ring
  refine ⟨hmain, ?_⟩
  intro hws hwz
  have hleft : r ≤ ∑ i, w i*(z i-1+r) := by
    have heq : (∑ i, w i*(z i-1+r)) =
        (∑ i, w i*z i) - (∑ i, w i) + r*(∑ i, w i) := by
      calc
        _ = ∑ i, (w i*z i - w i + w i*r) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
    rw [heq, hws]
    linarith [hwz]
  have hwp : 0 ≤ ∑ i, w i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i).2 _
  have hnonneg : 0 ≤ B := by dsimp [B]; exact Real.rpow_nonneg hwp _
  have hresult : 1 ≤ B * (∑ i, z i^k)^((1:ℝ)/a) := by
    have := hleft.trans hmain
    nlinarith [hrpos]
  have hzsum : 0 ≤ ∑ i, z i^k := Finset.sum_nonneg fun i _ => pow_nonneg (hw i).1 _
  have hfactor : 0 ≤ (∑ i, z i^k)^((1:ℝ)/a) := Real.rpow_nonneg hzsum _
  have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hresult (by positivity : 0 ≤ (a:ℝ))
  have hmul : (B * (∑ i, z i^k)^((1:ℝ)/a))^(a:ℝ) = B^a * (∑ i, z i^k) := by
    rw [Real.mul_rpow hnonneg hfactor]
    rw [← Real.rpow_natCast B a]
    rw [← Real.rpow_mul hzsum]
    have hpowexp : ((1:ℝ)/a) * (a:ℝ) = 1 := by field_simp
    rw [hpowexp, Real.rpow_one, Real.rpow_natCast]
  rw [hmul] at hpow
  have hpInv : 1/p = ((a:ℝ)-1)/(a:ℝ) := by
    dsimp [p]
    field_simp
  simpa [B, hpInv] using hpow

noncomputable section

private def baseWeight (i : Fin 12) : ℝ := if i.val < 4 then 1 / 6 else 1 / 24

def edgeAverage (t : Fin 12 → ℝ) : ℝ := ∑ i, baseWeight i * t i

private def movedWeight (lo hi : Fin 12) (i : Fin 12) : ℝ :=
  baseWeight i + (if i = hi then 1 / 50 else 0) - (if i = lo then 1 / 50 else 0)

private lemma base_cases (i : Fin 12) : baseWeight i = 1/6 ∨ baseWeight i = 1/24 := by
  unfold baseWeight
  split <;> simp

private lemma base_sum : (∑ i, baseWeight i) = 1 := by
  norm_num [Fin.sum_univ_succ, baseWeight]

lemma edgeAverage_values (t : Fin 12 → ℝ) :
    edgeAverage t = (t 0 + t 1 + t 2 + t 3) / 6 +
      (t 4 + t 5 + t 6 + t 7 + t 8 + t 9 + t 10 + t 11) / 24 := by
  norm_num [edgeAverage, Fin.sum_univ_succ, baseWeight] <;> ring

private lemma moved_nonneg (lo hi i : Fin 12) : 0 ≤ movedWeight lo hi i := by
  have hb : (1/24:ℝ) ≤ baseWeight i := by
    rcases base_cases i with hw | hw <;> rw [hw] <;> norm_num
  have hh : 0 ≤ (if i=hi then (1/50:ℝ) else 0) := by split <;> norm_num
  have hl : (if i=lo then (1/50:ℝ) else 0) ≤ 1/50 := by split <;> norm_num
  unfold movedWeight
  linarith

private lemma moved_sum (lo hi : Fin 12) : (∑ i, movedWeight lo hi i) = 1 := by
  simp [movedWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib, base_sum]

private lemma moved_average (t : Fin 12 → ℝ) (lo hi : Fin 12) :
    (∑ i, movedWeight lo hi i * t i) = edgeAverage t + (t hi - t lo)/50 := by
  simp only [movedWeight, edgeAverage, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, zero_mul]
  simp <;> ring

private def moment (x : ℝ) : ℝ := x ^ (3/2 : ℝ)

private lemma moment_eq {x : ℝ} (hx : 0 < x) : moment x = x * Real.sqrt x := by
  rw [moment, show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, Real.sqrt_eq_rpow]

private lemma base_moment :
    (∑ i, moment (baseWeight i)) = 4 * moment (1/6) + 8 * moment (1/24) := by
  norm_num [Fin.sum_univ_succ, baseWeight] <;> ring

private lemma bounds_moment :
    4 * moment (1/6) + 8 * moment (1/24) < (0.3403 : ℝ) ∧
    moment ((1/6:ℝ)+1/50) - moment (1/6) < 0.0127 ∧
    moment ((1/24:ℝ)+1/50) - moment (1/24) < 0.0127 ∧
    moment (1/6) - moment ((1/6:ℝ)-1/50) > 0.0052 ∧
    moment (1/24) - moment ((1/24:ℝ)-1/50) > 0.0052 := by
  have h₆ : (0.4082:ℝ) < Real.sqrt (1/6) ∧ Real.sqrt (1/6) < 0.4083 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h₂₄ : (0.2041:ℝ) < Real.sqrt (1/24) ∧ Real.sqrt (1/24) < 0.2042 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hup₆ : Real.sqrt ((1/6:ℝ)+1/50) < 0.4321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hup₂₄ : Real.sqrt ((1/24:ℝ)+1/50) < 0.2484 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdown₆ : Real.sqrt ((1/6:ℝ)-1/50) < 0.383 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdown₂₄ : Real.sqrt ((1/24:ℝ)-1/50) < 0.1472 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [moment_eq (by norm_num : (0:ℝ) < 1/6), moment_eq (by norm_num : (0:ℝ) < 1/24),
    moment_eq (by norm_num : (0:ℝ) < 1/6+1/50),
    moment_eq (by norm_num : (0:ℝ) < 1/24+1/50),
    moment_eq (by norm_num : (0:ℝ) < 1/6-1/50),
    moment_eq (by norm_num : (0:ℝ) < 1/24-1/50)]
  exact ⟨by linarith [h₆.2,h₂₄.2], by linarith [hup₆,h₆.1], by linarith [hup₂₄,h₂₄.1],
    by linarith [h₆.1,hdown₆], by linarith [h₂₄.1,hdown₂₄]⟩

private lemma moved_moment (lo hi : Fin 12) : (∑ i, moment (movedWeight lo hi i)) < 0.348 := by
  obtain ⟨hbase, hg₆, hg₂₄, hl₆, hl₂₄⟩ := bounds_moment
  by_cases heq : lo = hi
  · subst hi
    have hw : movedWeight lo lo = baseWeight := by
      funext i
      unfold movedWeight
      ring
    rw [hw, base_moment]
    linarith
  · have hplus : moment (baseWeight hi + 1/50) - moment (baseWeight hi) < 0.0127 := by
      rcases base_cases hi with h | h <;> rw [h] <;> assumption
    have hminus : moment (baseWeight lo) - moment (baseWeight lo - 1/50) > 0.0052 := by
      rcases base_cases lo with h | h <;> rw [h] <;> assumption
    have hw (i : Fin 12) : moment (movedWeight lo hi i) = moment (baseWeight i) +
        (if i = hi then moment (baseWeight hi + 1/50) - moment (baseWeight hi) else 0) -
        (if i = lo then moment (baseWeight lo) - moment (baseWeight lo - 1/50) else 0) := by
      by_cases hh : i = hi
      · subst i
        simp [movedWeight, Ne.symm heq] <;> ring
      · by_cases hl : i = lo
        · subst i
          simp [movedWeight, heq] <;> ring
        · simp [movedWeight, hh, hl]
    simp only [hw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [base_moment]
    linarith

private theorem power_of_mean (z w : Fin 12 → ℝ) (n : ℕ) (hn : 3 ≤ n)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hm : 1 ≤ ∑ i, w i * z i) (hsmall : (∑ i, moment (w i)) < 0.348) :
    (8.25 : ℝ) < ∑ i, z i ^ n := by
  have h := (weightedM 12 3 n z w (by decide) hn (fun i => ⟨hz i, hw i⟩)).2 hs hm
  change 1 ≤ ((∑ i, (w i) ^ ((3:ℝ)/(3-1))) ^ (1/((3:ℝ)/(3-1))))^(3:ℕ) *
      (∑ i, z i^n) at h
  rw [show (1:ℝ)/(3/(3-1)) = 2/3 by norm_num, show ((3:ℝ)/(3-1)) = 3/2 by norm_num] at h
  let A : ℝ := ∑ i, moment (w i)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hw i) _)
  have hB : 0 ≤ ∑ i, z i ^ n := Finset.sum_nonneg (fun i _ => pow_nonneg (hz i) _)
  change 1 ≤ (A ^ (2/3:ℝ)) ^ (3:ℕ) * (∑ i, z i ^ n) at h
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA,
    show (2/3:ℝ) * (3:ℕ) = (2:ℕ) by norm_num, Real.rpow_natCast] at h
  by_contra! hp
  have ha : A ^ 2 ≤ (0.348:ℝ)^2 := pow_le_pow_left₀ hA hsmall.le 2
  have hle := mul_le_mul ha hp hB (by norm_num : (0:ℝ) ≤ (0.348:ℝ)^2)
  norm_num at hle
  linarith

theorem edge_power (t : Fin 12 → ℝ) (lo hi : Fin 12) {height : ℝ} {n : ℕ}
    (hn : 3 ≤ n) (hh : 0 < 1 + height) (ht : ∀ i, 0 ≤ 1 + t i)
    (hm : height ≤ edgeAverage t + (t hi - t lo)/50) :
    (8.25 : ℝ) * (1 + height)^n < ∑ i, (1 + t i)^n := by
  let w := movedWeight lo hi
  let z : Fin 12 → ℝ := fun i => (1 + t i) / (1 + height)
  have hmean : 1 ≤ ∑ i, w i * z i := by
    change 1 ≤ ∑ i, w i * ((1 + t i)/(1+height))
    simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, mul_one, Finset.sum_add_distrib, w]
    rw [moved_sum lo hi, moved_average t lo hi]
    exact (le_div_iff₀ hh).mpr (by linarith)
  have hp := power_of_mean z w n hn (fun i => div_nonneg (ht i) hh.le)
    (moved_nonneg lo hi) (moved_sum lo hi) hmean (moved_moment lo hi)
  simp only [z, div_pow, ← Finset.sum_div] at hp
  exact (lt_div_iff₀ (pow_pos hh n)).mp hp

end
end Sphere.Work.M722
