import SphereWork.M581.AtomEstimates

namespace Sphere.Proofs.M581Work

noncomputable section

private theorem abs_minus_le (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le a 0 b)

private theorem abs_mul_mono {x a b : ℝ} (hx : |x| ≤ 1) (h : |a| ≤ b) :
    |x*a| ≤ b := by
  rw [abs_mul]
  calc
    _ ≤ 1*|a| := mul_le_mul_of_nonneg_right hx (abs_nonneg a)
    _ ≤ _ := by simpa only [one_mul] using h

theorem weight_perturbation (q x y u v d u₀ v₀ d₀ e : ℝ)
    (hxy : x ≠ y) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hδ : |x-y| ≤ 1) (he : 0 ≤ e)
    (hu : |sourceTerm q x u-sourceTerm q x u₀| ≤ e)
    (hv : |sourceTerm q y v-sourceTerm q y v₀| ≤ e)
    (hd : |d-d₀| ≤ e) :
    |weightFlat q x y u v d - weightFlat q x y u₀ v₀ d₀| * |x-y| ≤ 6*e ∧
    |weightTall q x y u v d - weightTall q x y u₀ v₀ d₀| * |x-y| ≤ 6*e := by
  let δ := |x-y|
  have hbound (p : ℝ) (hp : |p| ≤ e) : |p*δ| ≤ e := by
    rw [mul_comm]
    apply abs_mul_mono _ hp
    rwa [abs_of_nonneg (abs_nonneg _)]
  have hs₀ : |(slope q x y u v - slope q x y u₀ v₀) * (x-y)| ≤ 2*e := by
    rw [sub_mul, slope_mul _ _ _ _ _ hxy, slope_mul _ _ _ _ _ hxy]
    rw [show sourceTerm q x u-sourceTerm q y v-(sourceTerm q x u₀-sourceTerm q y v₀) =
      (sourceTerm q x u-sourceTerm q x u₀)-(sourceTerm q y v-sourceTerm q y v₀) by ring]
    linarith [abs_minus_le (sourceTerm q x u-sourceTerm q x u₀)
      (sourceTerm q y v-sourceTerm q y v₀)]
  have hs : |(slope q x y u v-slope q x y u₀ v₀)*δ| ≤ 2*e := by
    rw [abs_mul,abs_of_nonneg (abs_nonneg _)]
    simpa only [abs_mul] using hs₀
  have hu' := hbound _ hu
  have hd' := hbound _ hd
  have hx' : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have hx'' : |1-x| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hb₁ := abs_mul_mono hx' hs
  have hb₂ := abs_mul_mono hx'' hs
  have hZ : |(coeffZ q x y u v-coeffZ q x y u₀ v₀)*δ| ≤ 6*e := by
    rw [show (coeffZ q x y u v-coeffZ q x y u₀ v₀)*δ =
        2*(x*((slope q x y u v-slope q x y u₀ v₀)*δ) -
            (sourceTerm q x u-sourceTerm q x u₀)*δ) by unfold coeffZ; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [abs_minus_le (x*((slope q x y u v-slope q x y u₀ v₀)*δ))
      ((sourceTerm q x u-sourceTerm q x u₀)*δ)]
  have hXY : |(coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ| ≤ 3*e := by
    rw [show (coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ =
        (1-x)*((slope q x y u v-slope q x y u₀ v₀)*δ) +
        (sourceTerm q x u-sourceTerm q x u₀)*δ by unfold coeffXY coeffZ; ring]
    linarith [abs_add_le ((1-x)*((slope q x y u v-slope q x y u₀ v₀)*δ))
      ((sourceTerm q x u-sourceTerm q x u₀)*δ)]
  constructor
  · change |weightFlat q x y u v d-weightFlat q x y u₀ v₀ d₀| * δ ≤ 6*e
    rw [← abs_of_nonneg (show 0 ≤ δ from abs_nonneg (x-y)), ← abs_mul]
    change |(weightFlat q x y u v d-weightFlat q x y u₀ v₀ d₀)*δ| ≤ 6*e
    rw [show (weightFlat q x y u v d-weightFlat q x y u₀ v₀ d₀)*δ =
        (1/2)*(((coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ +
                (coeffZ q x y u v-coeffZ q x y u₀ v₀)*δ)-2*((d-d₀)*δ))
      by unfold weightFlat; ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hd'' : |2*((d-d₀)*δ)| ≤ 2*e := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
    have hxz := abs_add_le ((coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ)
                         ((coeffZ q x y u v-coeffZ q x y u₀ v₀)*δ)
    have ht := abs_minus_le (((coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ) +
                           ((coeffZ q x y u v-coeffZ q x y u₀ v₀)*δ)) (2*((d-d₀)*δ))
    linarith
  · change |weightTall q x y u v d-weightTall q x y u₀ v₀ d₀| * δ ≤ 6*e
    rw [← abs_of_nonneg (show 0 ≤ δ from abs_nonneg (x-y)), ← abs_mul]
    change |(weightTall q x y u v d-weightTall q x y u₀ v₀ d₀)*δ| ≤ 6*e
    rw [show (weightTall q x y u v d-weightTall q x y u₀ v₀ d₀)*δ =
        (coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ-(d-d₀)*δ by unfold weightTall; ring]
    linarith [abs_minus_le ((coeffXY q x y u v-coeffXY q x y u₀ v₀)*δ) ((d-d₀)*δ)]

def orbitDiff (s x : ℝ) : ℝ := atomDeriv s (2*x-1) - atomDeriv s (-x)

def edgeDiff (s q : ℝ) : ℝ := atomDeriv s q - atomDeriv s (-3*q)

private theorem orbit_source_error {s q x : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : (8:ℝ)/25 < q) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |sourceTerm q x (orbitDiff s x)-sourceTerm q x (quadraticSource x)| ≤ 16*s := by
  have hf : 0 ≤ flatSq x := by unfold flatSq; linarith
  have hf₁ : flatSq x ≤ 1/2 := by unfold flatSq; linarith
  have hq' : 0 < q := by linarith
  have hc : (2/q)*flatSq x*x ≤ 4 := by
    have hb : flatSq x*x ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left hx₁ hf).trans (by simpa only [mul_one] using hf₁)
    have hk : (2/q)*flatSq x*x ≤ 1/q := by
      rw [mul_assoc]
      have h := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2/q)
      convert h using 1; ring
    exact hk.trans (by apply (div_le_iff₀ hq').2; linarith)
  have ho : |orbitDiff s x - quadraticSource x| ≤ 4*s := by
    unfold orbitDiff quadraticSource
    rw [show 3*x-1 = (2*x-1)-(-x) by ring]
    apply diff_deriv_error hs hs₁ <;> apply abs_le.mpr <;> constructor <;> linarith
  rw [show sourceTerm q x (orbitDiff s x)-sourceTerm q x (quadraticSource x) =
    ((2/q)*flatSq x*x)*(orbitDiff s x-quadraticSource x) by unfold sourceTerm; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2/q)*flatSq x*x)]
  nlinarith only [mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ (2/q)*flatSq x*x),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*s)]

theorem positive_weights {ε q x y : ℝ}
    (hε : 0 < ε) (he : ε < 1/75) (hscale : 0 < atomScale ε)
    (hsmall : 256*atomScale ε < ε*Real.sqrt ε)
    (hq : q = 1/3-ε) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hs : x+y=1-3*q^2) (hp : x*y=q^2) :
    0 < weightFlat q x y (orbitDiff (atomScale ε) x) (orbitDiff (atomScale ε) y)
        (edgeDiff (atomScale ε) q) ∧
    0 < weightTall q x y (orbitDiff (atomScale ε) x) (orbitDiff (atomScale ε) y)
        (edgeDiff (atomScale ε) q) := by
  have hq₀ : (8:ℝ)/25 < q := by linarith
  have hq₁ : q < 1/3 := by linarith
  have hqp : 0 < q := by linarith
  have hδ := absolute_root_gap hε hqp hq hs hp
  have hδp : 0 < |x-y| := (Real.sqrt_pos.2 hε).trans_le hδ
  have hxy : x ≠ y := sub_ne_zero.mp (abs_pos.1 hδp)
  have hδ₁ : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  let s := atomScale ε
  have hs₁ : s ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_left hδ hε.le
    have ht := mul_le_mul_of_nonneg_left hδ₁ hε.le
    change 256*s < ε*Real.sqrt ε at hsmall
    linarith
  have hd : |edgeDiff s q - 8*q| ≤ 16*s := by
    unfold edgeDiff
    rw [show 8*q = 2*(q-(-3*q)) by ring]
    have hu : |q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv : |-3*q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h' := diff_deriv_error hscale hs₁ hu hv
    linarith
  have hc := weight_perturbation q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
    (quadraticSource x) (quadraticSource y) (8*q) (16*s) hxy hx.1 hx.2 hδ₁
    (by positivity) (orbit_source_error hscale hs₁ hq₀ hx.1 hx.2)
    (orbit_source_error hscale hs₁ hq₀ hy.1 hy.2) hd
  obtain ⟨hf,ht⟩ := quadratic_weights q x y hqp.ne' hxy hs hp
  rw [hf,ht] at hc
  have hbound : 6*(16*s) < ε*|x-y| := by
    calc
      _ ≤ 256*s := by linarith
      _ < ε*Real.sqrt ε := hsmall
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ hε.le
  have hbase : ε ≤ 2*q*(1-9*q^2) := by
    have hz : (1:ℝ) ≤ 6*q*(1+3*q) := by nlinarith only [sq_nonneg q,hq₀]
    have hp' := mul_le_mul_of_nonneg_left hz hε.le
    rw [show 1-9*q^2 = (3*ε)*(1+3*q) by rw [← show 1-3*q=3*ε by linarith]; ring]
    nlinarith only [hp']
  have hbase' : ε ≤ 8*q*(1-9*q^2) := by linarith
  change 0 < weightFlat q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q) ∧
    0 < weightTall q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
  have step {m m₀ : ℝ} (h : |m-m₀| * |x-y| ≤ 6*(16*s)) (h₀ : ε ≤ m₀) : 0 < m := by
    have hr := lt_of_mul_lt_mul_right (h.trans_lt hbound) hδp.le
    have hh := neg_abs_le (m-m₀)
    linarith
  exact ⟨step hc.1 hbase, step hc.2 hbase'⟩

end
end Sphere.Proofs.M581Work
