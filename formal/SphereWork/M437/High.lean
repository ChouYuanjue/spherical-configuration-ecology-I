import SphereWork.M437.Polar
import SphereWork.M437.Tail
import SphereWork.M437.Reference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace Sphere.Proofs.M437High
open Sphere.Tasks Sphere.Proofs.M437Cycle Sphere.Proofs.M437Polar
  Sphere.Proofs.M437Tail Sphere.Proofs.M437Reference
open scoped BigOperators RealInnerProductSpace

private lemma arcsin_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    0 ≤ Real.arcsin z ∧ Real.arcsin z ≤ Real.pi/6 := by
  refine ⟨Real.arcsin_nonneg.mpr hz,?_⟩
  apply (Real.arcsin_le_iff_le_sin ⟨by linarith,by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
  rwa [Real.sin_pi_div_six]

private lemma mid_sin_bound (a b : ℝ)
    (ha : 0 ≤ a ∧ a ≤ Real.pi/6) (hb : 0 ≤ b ∧ b ≤ Real.pi/6) :
    0 ≤ Real.sin ((a+b)/2) ∧ Real.sin ((a+b)/2) ≤ 1/2 ∧
    0 ≤ Real.cos ((a-b)/2) ∧ 2*Real.sin ((a+b)/2) ≤ Real.cos ((a-b)/2) := by
  let m := (a+b)/2
  let d := (a-b)/2
  let M := max a b
  have h0 : Real.pi > 0 := Real.pi_pos
  have hm : 0 ≤ m ∧ m ≤ Real.pi/6 := by dsimp [m]; constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hd : -(Real.pi/2) ≤ d ∧ d ≤ Real.pi/2 := by
    dsimp [d]; constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hd' : |d| ≤ Real.pi := by
    exact abs_le.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hM : 0 ≤ M ∧ M ≤ Real.pi/6 := ⟨ha.1.trans (le_max_left _ _),max_le ha.2 hb.2⟩
  have hmM : m = M-|d| := by
    dsimp [m,M,d]
    rcases le_total a b with h | h
    · rw [max_eq_right h,abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h,abs_of_nonneg (by linarith)]; ring
  have hMono (x : ℝ) (hx : 0 ≤ x ∧ x ≤ Real.pi/6) : Real.sin x ≤ (1:ℝ)/2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith,by linarith⟩ hx.2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hm.1 (by linarith [hm.2])
  have hc := Real.cos_nonneg_of_mem_Icc hd
  have hcc : 0 ≤ Real.cos M := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hM.1],by linarith [hM.2]⟩
  have hsd : 0 ≤ Real.sin |d| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hd'
  have h := mul_le_mul_of_nonneg_right (hMono M hM) hc
  have hh : 2*Real.sin m ≤ Real.cos d := by
    rw [hmM,Real.sin_sub,Real.cos_abs]
    linarith only [h, mul_nonneg hcc hsd]
  exact ⟨hs,hMono m hm,hc,hh⟩

private def normalizedEnergy (X : Points 8) (k : ℕ) : ℝ :=
  Energy (dot (fun t => ((3/4:ℝ)*(1+t))^k)) X

private lemma normalized_eq (X : Points 8) (k : ℕ) :
    normalizedEnergy X k = (3/4:ℝ)^k * shiftSum X k := by
  simp only [normalizedEnergy, shiftSum, Energy, dot, Finset.mul_sum, ← mul_pow]

lemma high_lt (hM405 : M405) (hM436 : M436) (hM427 : M427)
    (X : Points 8) (hX : Configuration X) (P : Polar X) (k : ℕ) (hk : 20 ≤ k) :
    shiftSum qEight k < shiftSum X k := by
  let u : Fin 6 → ℝ := fun i => (3/4)*(1+|P.height i|)
  let v : Fin 6 → ℝ := fun i => (3/4)*(1+⟪X (P.C.site i), X (P.C.site (step i))⟫)
  have hu (i : Fin 6) : 0 ≤ u i := by dsimp [u]; positivity
  have hv (i : Fin 6) : 0 ≤ v i := by
    have h := (I_bound X hX (P.C.site i,P.C.site (step i))).1
    change -1 ≤ ⟪X (P.C.site i), X (P.C.site (step i))⟫ at h
    dsimp [v]; linarith
  have he (r : ℕ) : (∑ i, u i^r) + (∑ i, v i^r) ≤ (3/4:ℝ)^r * shiftSum X r := by
    rw [← normalized_eq]
    have HH := near_and_cycle (near P) (near_pole P) (fun t => ((3/4:ℝ)*(1+t))^r) X
      (fun e => pow_nonneg (by linarith only [(I_bound X hX e).1]) r)
    simpa only [near_inner,u,v,normalizedEnergy] using HH
  by_cases hbig : ∃ i : Fin 6, (1:ℝ)/2 ≤ |P.height i|
  · obtain ⟨i,hi⟩ := hbig
    have huz : (9:ℝ)/8 ≤ u i := by dsimp [u]; linarith
    refine tail_of_large_edge hM405 hM427 X (u i) huz (fun r => ?_) k hk
    have h1 : u i^r ≤ ∑ j : Fin 6, u j^r :=
      Finset.single_le_sum (f := fun j => u j^r) (fun j _ => pow_nonneg (hu j) _) (Finset.mem_univ i)
    have hn : 0 ≤ ∑ j : Fin 6, v j^r := Finset.sum_nonneg (fun j _ => pow_nonneg (hv j) _)
    exact h1.trans ((le_add_of_nonneg_right hn).trans (he r))
  · have ha (i : Fin 6) : |P.height i| ≤ (1:ℝ)/2 := by
      exact le_of_not_ge (fun h => hbig ⟨i,h⟩)
    let α : Fin 6 → ℝ := fun i => Real.arcsin |P.height i|
    have hα (i : Fin 6) : 0 ≤ α i ∧ α i ≤ Real.pi/6 := arcsin_bounds (abs_nonneg _) (ha i)
    have hsin (i : Fin 6) : Real.sin (α i) = |P.height i| := by
      dsimp [α]
      exact Real.sin_arcsin (by linarith [abs_nonneg (P.height i)]) (P.height_bound i)
    have hcos (i : Fin 6) : Real.cos (α i) = Real.sqrt (1-P.height i^2) := by
      have hh : 1-P.height i^2 = (Real.cos (α i))^2 := by
        have h := Real.sin_sq_add_cos_sq (α i)
        rw [hsin,sq_abs] at h
        linarith
      rw [hh,Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hα i).1,Real.pi_pos],
        by linarith [(hα i).2,Real.pi_pos]⟩)]
    let a : Fin 6 → ℝ := fun i => Real.sin ((α i+α (step i))/2)
    have hm (i : Fin 6) := mid_sin_bound (α i) (α (step i)) (hα i) (hα (step i))
    have ham (i : Fin 6) : a i ∈ Set.Icc 0 (1/2) := ⟨(hm i).1,(hm i).2.1⟩
    have hup (i : Fin 6) : (3*(1+a i)/4)^20 ≤ (u i^20+u (step i)^20)/2 := by
      apply pow20_of_mid_sq hM427 (by have := (ham i).1; linarith)
      have h := sin_midpoint_square (α i) (α (step i)) (hm i).1 (hm i).2.2.1 (hm i).2.2.2
      rw [hsin,hsin] at h
      change (1+a i)^2 ≤ _ at h
      dsimp [u]
      nlinarith only [h]
    have hvp (i : Fin 6) : (3*(1-a i^2)*(1+Real.cos (Real.pi*P.gap i))/4)^20 ≤ v i^20 := by
      have han : 0 ≤ 1-a i^2 := by
        have hh := pow_le_pow_left₀ (ham i).1 (show a i ≤ 1 by linarith [(ham i).2]) 2
        linarith
      have hc : 0 ≤ 1+Real.cos (Real.pi*P.gap i) := by linarith [Real.neg_one_le_cos (Real.pi*P.gap i)]
      refine pow_le_pow_left₀ (by positivity) ?_ 20
      have h := signed_height_midpoint (α i) (α (step i)) (Real.cos (Real.pi*P.gap i)) (Real.cos_le_one _)
      rw [hcos,hcos,hsin,hsin,← abs_mul] at h
      change (1-a i^2)*Real.cos (Real.pi*P.gap i)-a i^2 ≤ _ at h
      dsimp [v]
      rw [P.adjacent]
      nlinarith only [h,neg_abs_le (P.height i*P.height (step i))]
    have h20 := twenty_lower hM436 step a P.gap u v ham P.gap_nonneg P.gap_sum hup hvp
    let e : (Fin 6 ⊕ Fin 6) ≃ Fin 12 := Fintype.equivFinOfCardEq (by simp)
    let z : Fin 12 → ℝ := Sum.elim u v ∘ e.symm
    have hz (i : Fin 12) : 0 ≤ z i := by
      change 0 ≤ Sum.elim u v (e.symm i)
      cases e.symm i with
      | inl j => exact hu j
      | inr j => exact hv j
    have hzsum (r : ℕ) : (∑ i, z i^r) = (∑ i, u i^r)+(∑ i, v i^r) := by
      rw [← Equiv.sum_comp e (fun i => z i^r)]
      simp [z,Fintype.sum_sum_type]
    exact tail_of_twelve hM427 X z hz (by rwa [hzsum]) ((J20_lt_nine hM405).trans (by norm_num))
      (fun r => by rw [hzsum]; exact he r) k hk

end Sphere.Proofs.M437High
