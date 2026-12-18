import SphereWork.M581.MultiplierAlgebra
import Mathlib.Analysis.Complex.Exponential

namespace Sphere.Proofs.M581Work

open Sphere.Tasks Filter
open scoped Topology

noncomputable section

def atomScale (ε : ℝ) : ℝ := ε ^ (7/4 : ℝ)

theorem atomScale_pos {ε : ℝ} (hε : 0 < ε) : 0 < atomScale ε :=
  Real.rpow_pos_of_pos hε _

theorem atomScale_sq_div {ε : ℝ} (hε : 0 < ε) :
    (atomScale ε)^2 / ε^3 = Real.sqrt ε := by
  have h₃ : ε ^ (3 : ℝ) = ε ^ (3 : ℕ) := Real.rpow_natCast ε 3
  unfold atomScale
  rw [← Real.rpow_mul_natCast hε.le, ← h₃, ← Real.rpow_sub hε, Real.sqrt_eq_rpow]
  norm_num

theorem atomScale_small : smallPath atomScale := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  refine ⟨hp.mono fun ε hε => (atomScale_pos hε).le, ?_⟩
  have h : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  exact h.congr' (hp.mono fun ε hε => (atomScale_sq_div hε).symm)

theorem absolute_root_gap {ε q x y : ℝ} (he : 0 < ε)
    (hq : 0 < q) (hqt : q = 1/3 - ε) (hs : x+y=1-3*q^2) (hp : x*y=q^2) :
    Real.sqrt ε ≤ |x-y| := by
  have hq' : q < 1/3 := by linarith
  have hsq : (x-y)^2 = (3*ε)*((1+q)*((1-q)*(1+3*q))) := by
    calc
      _ = (x+y)^2-4*(x*y) := by ring
      _ = (1-3*q)*(1+q)*((1-q)*(1+3*q)) := by rw [hs,hp]; ring
      _ = _ := by rw [show 1-3*q = 3*ε by linarith, mul_assoc]
  have hcore : 2/3 ≤ (1-q)*(1+3*q) := by
    calc
      2/3 ≤ 1-q := by linarith
      _ = (1-q)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hprod : (2:ℝ)/3 ≤ (1+q)*((1-q)*(1+3*q)) := by
    calc
      2/3 ≤ (1-q)*(1+3*q) := hcore
      _ = 1*((1-q)*(1+3*q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith [hcore])
  have hge : ε ≤ (x-y)^2 := by
    rw [hsq]
    have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 3*ε by positivity)
    linarith
  calc
    Real.sqrt ε ≤ Real.sqrt ((x-y)^2) := Real.sqrt_le_sqrt hge
    _ = _ := Real.sqrt_sq_eq_abs _

def atomDeriv (s t : ℝ) : ℝ := (2/s) * Real.exp (s*t)

theorem leftAtom_deriv {ε t : ℝ} (hε : 0 < ε) :
    deriv (leftAtom ε) t = atomDeriv (atomScale ε) t := by
  let s := atomScale ε
  have hs : s ≠ 0 := (atomScale_pos hε).ne'
  have hlin : HasDerivAt (fun z : ℝ => s*z) s t := by
    simpa only [mul_one, id_eq] using! (hasDerivAt_id t).const_mul s
  have h := (hlin.exp.const_mul (2/s^2)).deriv
  change deriv (fun z : ℝ => 2/s^2 * Real.exp (s*z)) t = (2/s)*Real.exp (s*t)
  rw [h]
  field_simp [hs]

theorem deriv_error {s t : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (ht : |t| ≤ 1) :
    |atomDeriv s t - (2/s + 2*t)| ≤ 2*s := by
  have hb : |s*t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left ht hs.le).trans (by simpa using hs₁)
  have hf := Real.abs_exp_sub_one_sub_id_le hb
  have ha : atomDeriv s t - (2/s + 2*t) = (2/s)*(Real.exp (s*t)-1-s*t) := by
    unfold atomDeriv
    field_simp [hs.ne']; ring
  have hts : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t, mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg t)]
  rw [ha,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/s)]
  calc
    _ ≤ (2/s)*(s*t)^2 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (2*s)*t^2 := by field_simp [hs.ne']
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ 2*s)

theorem diff_deriv_error {s u v : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(atomDeriv s u-atomDeriv s v)-2*(u-v)| ≤ 4*s := by
  rw [show (atomDeriv s u-atomDeriv s v)-2*(u-v)
    = (atomDeriv s u-(2/s+2*u))-(atomDeriv s v-(2/s+2*v)) by ring]
  apply le_trans (abs_sub_le _ 0 _)
  simp only [sub_zero,zero_sub,abs_neg]
  linarith [deriv_error hs hs₁ hu,deriv_error hs hs₁ hv]

theorem eventual_small_ratio :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1/75 ∧
      0 < atomScale ε ∧ 256*atomScale ε < ε*Real.sqrt ε := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1/75 :=
    (gt_mem_nhds (show (0:ℝ) < 1/75 by norm_num)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (atomScale ε)^2 / ε^3 < 1/(256:ℝ)^2 :=
    (atomScale_small.2.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(256:ℝ)^2)))
  filter_upwards [hε,hh,ht] with ε hpos hhi ht
  change 0 < ε at hpos
  have ha := atomScale_pos hpos
  have h1 := (div_lt_iff₀ (by positivity : 0 < ε^3)).mp ht
  have h2 : (256*atomScale ε)^2 < (ε*Real.sqrt ε)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
    nlinarith only [h1]
  refine ⟨hpos,hhi,ha,?_⟩
  by_contra! hn
  have hbad : (ε*Real.sqrt ε)^2 ≤ (256*atomScale ε)^2 :=
    pow_le_pow_left₀ (by positivity) hn 2
  exact (not_le_of_gt h2) hbad

end
end Sphere.Proofs.M581Work
