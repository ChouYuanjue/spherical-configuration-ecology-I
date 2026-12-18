import SphereTasks.Part4
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section

open scoped BigOperators
open Sphere.Tasks Filter Topology

namespace Sphere.Proofs
namespace M452Curv

/-- Local version of the second derivative of a composition. -/
private lemma comp2_local {F F1 F2 γ γ' : ℝ → ℝ} {γ0 γ'0 γ''0 ε : ℝ}
    (hε : 0 < ε)
    (hγ0 : γ 0 = γ0) (hγ'0 : γ' 0 = γ'0)
    (hγmem : ∀ t ∈ Set.Ioo (-ε) ε, |γ t| < 1)
    (hγ1 : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (γ' t) t)
    (hγ2 : HasDerivAt γ' γ''0 0)
    (hF : ∀ s, |s| < 1 → HasDerivAt F (F1 s) s)
    (hF1 : ∀ s, |s| < 1 → HasDerivAt F1 (F2 s) s) :
    (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (fun t => F (γ t)) (F1 (γ t) * γ' t) t) ∧
    HasDerivAt (fun t => F1 (γ t) * γ' t) (F2 γ0 * γ'0 ^ 2 + F1 γ0 * γ''0) 0 := by
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  refine ⟨fun t ht => (hF (γ t) (hγmem t ht)).comp t (hγ1 t ht), ?_⟩
  have hγ0mem : |γ0| < 1 := by rw [← hγ0]; exact hγmem 0 h0mem
  have hc1 := (hF1 (γ 0) (by rw [hγ0]; exact hγ0mem)).comp 0 (hγ1 0 h0mem)
  convert hc1.mul hγ2 using 1
  · ext t; rfl
  · simp only [Function.comp_def, hγ0, hγ'0]; ring

private lemma iteratedDeriv_two_of_nhds {φ φ' : ℝ → ℝ} {ε φ''₀ : ℝ} (hε : 0 < ε)
    (h1 : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (φ' t) t)
    (h2 : HasDerivAt φ' φ''₀ 0) :
    iteratedDeriv 2 φ 0 = φ''₀ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv φ =ᶠ[nhds 0] φ' := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    exact (h1 t ht).deriv
  rw [heq.deriv_eq, h2.deriv]

/-- Bound for the cross-ring inner products when the two heights have distinct absolute values. -/
lemma cross_abs_lt_one {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hxy : |x| < |y|) :
    |-(x * y) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2| < 1 ∧
    |-(x * y) - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)| < 1 := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, abs_lt.mp hx |>.1, abs_lt.mp hx |>.2]
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y, abs_lt.mp hy |>.1, abs_lt.mp hy |>.2]
  let s : ℝ := Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)
  have hs0 : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs_sq : s ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hx2.le, Real.sq_sqrt hy2.le]
  have hxabs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hyabs : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hsep : 0 < |y| - |x| := sub_pos.mpr hxy
  have hprod : |x * y| = |x| * |y| := abs_mul x y
  have hlt : s < 1 - |x| * |y| := by
    have hsqlt : s ^ 2 < (1 - |x| * |y|) ^ 2 := by
      rw [hs_sq, hxabs, hyabs]
      nlinarith [sq_nonneg (|y| - |x|)]
    have hright_pos : 0 < 1 - |x| * |y| := by
      have h1 : |x| < 1 := hx
      have h2 : |y| < 1 := hy
      have hx0 := abs_nonneg x
      have hy0 := abs_nonneg y
      nlinarith [mul_nonneg hx0 hy0, abs_lt.mp hx |>.1, abs_lt.mp hx |>.2,
        abs_lt.mp hy |>.1, abs_lt.mp hy |>.2]
    nlinarith [hs0, hsqlt, hright_pos]
  constructor
  · have h1 : |-(x * y) + s / 2| ≤ |x * y| + s / 2 := by
      calc |-(x * y) + s / 2| ≤ |-(x * y)| + |s / 2| := abs_add_le _ _
        _ = |x * y| + s / 2 := by
          rw [abs_neg]
          congr 1
          exact abs_of_nonneg (by linarith [hs0])
    have h2 : |x * y| + s / 2 < 1 := by
      have : s / 2 ≤ s := by linarith
      linarith
    exact lt_of_le_of_lt h1 h2
  · have h1 : |-(x * y) - s| ≤ |x * y| + s := by
      calc |-(x * y) - s| = |-(x * y) + (-s)| := by ring_nf
        _ ≤ |-(x * y)| + |-s| := abs_add_le _ _
        _ = |x * y| + s := by rw [abs_neg, abs_neg, abs_of_nonneg hs0]
    have h2 : |x * y| + s < 1 := by linarith
    exact lt_of_le_of_lt h1 h2

lemma quad_node_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    |(3 * x ^ 2 - 1) / 2| < 1 := by
  have hx2 : x ^ 2 < 1 := by
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x, abs_lt.mp hx |>.1, abs_lt.mp hx |>.2]
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- The second derivative of `ringEnergy F` along the line `(a + t u, -(b + t v))`
at `t = 0`, written in terms of `F`, `deriv F` and `iteratedDeriv 2 F` at the six
inner-product nodes. -/
lemma ringCurvature_eq_nodes {a b u v : ℝ}
    (ha : a ∈ Set.Icc (0.21 : ℝ) (0.31))
    (hb : b ∈ Set.Icc (0.58 : ℝ) (0.69))
    {F F1 F2 : ℝ → ℝ}
    (hF : ∀ s : ℝ, |s| < 1 → HasDerivAt F (F1 s) s)
    (hF1 : ∀ s : ℝ, |s| < 1 → HasDerivAt F1 (F2 s) s) :
    let r := Real.sqrt (1 - a ^ 2)
    let R := Real.sqrt (1 - b ^ 2)
    let w := r * R
    let A := a * R / r
    let B := b * r / R
    let ua := (3 * a ^ 2 - 1) / 2
    let vb := (3 * b ^ 2 - 1) / 2
    let c := -a * b + w / 2
    let d := -a * b - w
    let p := b + A / 2
    let q := a + B / 2
    let hA := R / (2 * r ^ 3)
    let hB := r / (2 * R ^ 3)
    let hC := 1 - a * b / (2 * w)
    ringCurvature F a b u v =
      3 * ((F2 a * u ^ 2 + F1 a * 0) + (F2 (-b) * (-v) ^ 2 + F1 (-b) * 0) +
        (F2 ua * (3 * a * u) ^ 2 + F1 ua * (3 * u ^ 2)) +
        (F2 vb * (3 * b * v) ^ 2 + F1 vb * (3 * v ^ 2)) +
        2 * (F2 c * (-p * u - q * v) ^ 2 + F1 c * (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB)) +
        (F2 d * ((-b + A) * u + (-a + B) * v) ^ 2 +
          F1 d * (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB)))) := by
  intro r R w A B ua vb c d p q hA hB hC
  have ha0 : (0.21 : ℝ) ≤ a := ha.1
  have ha1 : a ≤ 0.31 := ha.2
  have hb0 : (0.58 : ℝ) ≤ b := hb.1
  have hb1 : b ≤ 0.69 := hb.2
  have habs_a_le : |a| ≤ 0.31 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have habs_b_ge : 0.58 ≤ |b| := by linarith [hb0, le_abs_self b]
  have hsep_ab : |a| < |b| := by linarith
  have h1a : 0 < 1 - a ^ 2 := by
    have hsq : a ^ 2 ≤ (0.31 : ℝ) ^ 2 := by nlinarith [ha0, ha1]
    have hlt : (0.31 : ℝ) ^ 2 < 1 := by norm_num
    linarith
  have h1b : 0 < 1 - b ^ 2 := by
    have hsq : b ^ 2 ≤ (0.69 : ℝ) ^ 2 := by nlinarith [hb0, hb1]
    have hlt : (0.69 : ℝ) ^ 2 < 1 := by norm_num
    linarith
  have habs_a : |a| < 1 := by linarith [habs_a_le, habs_b_ge]
  have habs_b : |b| < 1 := by
    have hb0' : 0 ≤ b := by linarith
    have hb_le : b ≤ 0.69 := by linarith
    rw [abs_of_nonneg hb0']; linarith
  let ε : ℝ := min (min ((1 - |a|) / (|u| + 1)) ((1 - |b|) / (|v| + 1)))
    ((|b| - |a|) / (2 * (|u| + |v| + 1)))
  have hε : 0 < ε := by
    apply lt_min
    · apply lt_min
      · exact div_pos (sub_pos.mpr habs_a) (by positivity)
      · exact div_pos (sub_pos.mpr habs_b) (by positivity)
    · exact div_pos (sub_pos.mpr hsep_ab) (by positivity)
  let α : ℝ → ℝ := fun t => a + t * u
  let β : ℝ → ℝ := fun t => b + t * v
  have hβ_bounds : ∀ t ∈ Set.Ioo (-ε) ε, |β t| < 1 := by
    intro t ht
    have htabs : |t| < ε := abs_lt.mpr ht
    have htv : |t * v| < 1 - |b| := by
      have h1 : |t| < (1 - |b|) / (|v| + 1) :=
        lt_of_lt_of_le htabs (le_trans (min_le_left _ _) (min_le_right _ _))
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg v, show (0 : ℝ) < |v| + 1 by positivity,
        mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < |v| + 1 by positivity),
        mul_div_cancel₀ (1 - |b|) (show |v| + 1 ≠ 0 by positivity)]
    calc |b + t * v| ≤ |b| + |t * v| := abs_add_le _ _
      _ < |b| + (1 - |b|) := by linarith
      _ = 1 := by ring
  have hα_bounds : ∀ t ∈ Set.Ioo (-ε) ε, |α t| < 1 ∧ |α t| < |β t| := by
    intro t ht
    have htabs : |t| < ε := abs_lt.mpr ht
    have htu : |t * u| < 1 - |a| := by
      have h1 : |t| < (1 - |a|) / (|u| + 1) :=
        lt_of_lt_of_le htabs (le_trans (min_le_left _ _) (min_le_left _ _))
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg u, show (0 : ℝ) < |u| + 1 by positivity,
        mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < |u| + 1 by positivity),
        mul_div_cancel₀ (1 - |a|) (show |u| + 1 ≠ 0 by positivity)]
    have hαabs : |α t| < 1 := by
      calc |a + t * u| ≤ |a| + |t * u| := abs_add_le _ _
        _ < |a| + (1 - |a|) := by linarith
        _ = 1 := by ring
    have htv : |t * v| < 1 - |b| := by
      have h1 : |t| < (1 - |b|) / (|v| + 1) :=
        lt_of_lt_of_le htabs (le_trans (min_le_left _ _) (min_le_right _ _))
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg v, show (0 : ℝ) < |v| + 1 by positivity,
        mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < |v| + 1 by positivity),
        mul_div_cancel₀ (1 - |b|) (show |v| + 1 ≠ 0 by positivity)]
    have hsep_t : |t| * (|u| + |v|) < (|b| - |a|) / 2 := by
      have hle : |t| < (|b| - |a|) / (2 * (|u| + |v| + 1)) :=
        lt_of_lt_of_le htabs (min_le_right _ _)
      have hpos : 0 < 2 * (|u| + |v| + 1) := by positivity
      have hmul := mul_lt_mul_of_pos_right hle hpos
      have hv : |t| * (2 * (|u| + |v| + 1)) < |b| - |a| := by
        calc |t| * (2 * (|u| + |v| + 1))
            < ((|b| - |a|) / (2 * (|u| + |v| + 1))) * (2 * (|u| + |v| + 1)) := hmul
          _ = |b| - |a| := by field_simp [hpos.ne']
      nlinarith [abs_nonneg t, abs_nonneg u, abs_nonneg v]
    have hαabsβ : |α t| < |β t| := by
      have h1 : |α t| ≤ |a| + |t * u| := abs_add_le _ _
      have h2 : |t * u| + |t * v| = |t| * (|u| + |v|) := by
        rw [abs_mul, abs_mul]
        ring
      have hb_le : |b| ≤ |β t| + |t * v| := by
        have hb_eq : |b| = |β t + (-(t * v))| := by
          congr 1
          simp [β]
        calc |b| = |β t + (-(t * v))| := hb_eq
          _ ≤ |β t| + |-(t * v)| := abs_add_le _ _
          _ = |β t| + |t * v| := by simp
      have h3' : |b| - |t * v| ≤ |β t| := by linarith
      have hsum : |α t| - |β t| ≤ |a| - |b| + |t| * (|u| + |v|) := by
        linarith [h1, h3', h2]
      nlinarith [hsum, hsep_t, hsep_ab]
    exact ⟨hαabs, hαabsβ⟩
  have hα_pos : ∀ t ∈ Set.Ioo (-ε) ε, 0 < 1 - (α t) ^ 2 := by
    intro t ht
    have h := (hα_bounds t ht).1
    have hsq : (α t) ^ 2 = |α t| ^ 2 := (sq_abs (α t)).symm
    nlinarith [abs_nonneg (α t), abs_lt.mp h |>.2, abs_lt.mp h |>.1]
  have hβ_pos : ∀ t ∈ Set.Ioo (-ε) ε, 0 < 1 - (β t) ^ 2 := by
    intro t ht
    have h := hβ_bounds t ht
    have hsq : (β t) ^ 2 = |β t| ^ 2 := (sq_abs (β t)).symm
    nlinarith [abs_nonneg (β t), abs_lt.mp h |>.2, abs_lt.mp h |>.1]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1a
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h1b
  have hw_pos : 0 < w := mul_pos hr_pos hR_pos
  have hr2 : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
  have hR2 : R ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b.le
  have hαd : ∀ t, HasDerivAt α u t := fun t => by
    simpa [α] using ((hasDerivAt_id t).mul_const u).const_add a
  have hβd : ∀ t, HasDerivAt β v t := fun t => by
    simpa [β] using ((hasDerivAt_id t).mul_const v).const_add b
  let s1 : ℝ → ℝ := fun t => Real.sqrt (1 - (α t) ^ 2)
  let s2 : ℝ → ℝ := fun t => Real.sqrt (1 - (β t) ^ 2)
  let s1' : ℝ → ℝ := fun t => -(α t * u) / s1 t
  let s2' : ℝ → ℝ := fun t => -(β t * v) / s2 t
  have hs1d : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt s1 (s1' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => 1 - (α x) ^ 2) (-2 * α t * u) t := by
      have hp := ((hαd t).pow 2).const_sub (1 : ℝ)
      convert hp using 1
      ring
    have hs := HasDerivAt.sqrt h1 (hα_pos t ht).ne'
    have hs0 : s1 t ≠ 0 := (Real.sqrt_pos.mpr (hα_pos t ht)).ne'
    convert hs using 1
    field_simp [hs0]; ring
  have hs2d : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt s2 (s2' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => 1 - (β x) ^ 2) (-2 * β t * v) t := by
      have hp := ((hβd t).pow 2).const_sub (1 : ℝ)
      convert hp using 1
      ring
    have hs := HasDerivAt.sqrt h1 (hβ_pos t ht).ne'
    have hs0 : s2 t ≠ 0 := (Real.sqrt_pos.mpr (hβ_pos t ht)).ne'
    convert hs using 1
    field_simp [hs0]; ring
  have hs1'' : HasDerivAt s1' (-(u ^ 2) / r ^ 3) 0 := by
    have hnum : HasDerivAt (fun t => -(α t * u)) (-(u ^ 2)) 0 := by
      convert ((hαd 0).mul_const u).neg using 1
      ring
    have hs1_0 : HasDerivAt s1 (s1' 0) 0 := hs1d 0 ⟨neg_lt_zero.mpr hε, hε⟩
    have hs10_ne : s1 0 ≠ 0 := by simpa [s1, α] using hr_pos.ne'
    have hd := hnum.div hs1_0 hs10_ne
    convert hd using 1
    simp only [α, s1, s1', zero_mul, add_zero]
    change _ = ((-u ^ 2) * r - -(a * u) * (-(a * u) / r)) / r ^ 2
    field_simp [hr_pos.ne']
    nlinarith [hr2]
  have hs2'' : HasDerivAt s2' (-(v ^ 2) / R ^ 3) 0 := by
    have hnum : HasDerivAt (fun t => -(β t * v)) (-(v ^ 2)) 0 := by
      convert ((hβd 0).mul_const v).neg using 1
      ring
    have hs2_0 : HasDerivAt s2 (s2' 0) 0 := hs2d 0 ⟨neg_lt_zero.mpr hε, hε⟩
    have hs20_ne : s2 0 ≠ 0 := by simpa [s2, β] using hR_pos.ne'
    have hd := hnum.div hs2_0 hs20_ne
    convert hd using 1
    simp only [β, s2, s2', zero_mul, add_zero]
    change _ = ((-v ^ 2) * R - -(b * v) * (-(b * v) / R)) / R ^ 2
    field_simp [hR_pos.ne']
    nlinarith [hR2]
  let W : ℝ → ℝ := fun t => s1 t * s2 t
  let W' : ℝ → ℝ := fun t => s1' t * s2 t + s1 t * s2' t
  have hWd : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt W (W' t) t := fun t ht =>
    (hs1d t ht).mul (hs2d t ht)
  have hW'' : HasDerivAt W' (-u ^ 2 * (R / r ^ 3) + 2 * u * v * (a * b / w) - v ^ 2 * (r / R ^ 3)) 0 := by
    have h1 := hs1''.mul (hs2d 0 ⟨neg_lt_zero.mpr hε, hε⟩)
    have h2 := (hs1d 0 ⟨neg_lt_zero.mpr hε, hε⟩).mul hs2''
    convert h1.add h2 using 1
    simp only [s1, s2, s1', s2', α, β, zero_mul, add_zero]
    change _ = -(u ^ 2) / r ^ 3 * R + -(a * u) / r * (-(b * v) / R) + (-(a * u) / r * (-(b * v) / R) + r * (-(v ^ 2) / R ^ 3))
    field_simp [hr_pos.ne', hR_pos.ne', hw_pos.ne']
    ring
  -- node functions
  let g_u : ℝ → ℝ := fun t => (3 * (α t) ^ 2 - 1) / 2
  let g_u' : ℝ → ℝ := fun t => 3 * α t * u
  let g_v : ℝ → ℝ := fun t => (3 * (β t) ^ 2 - 1) / 2
  let g_v' : ℝ → ℝ := fun t => 3 * β t * v
  let abp : ℝ → ℝ := fun t => -(α t * β t)
  let abp' : ℝ → ℝ := fun t => -(u * β t + α t * v)
  let g_c : ℝ → ℝ := fun t => abp t + W t / 2
  let g_c' : ℝ → ℝ := fun t => abp' t + W' t / 2
  let g_d : ℝ → ℝ := fun t => abp t - W t
  let g_d' : ℝ → ℝ := fun t => abp' t - W' t
  have habd : ∀ t, HasDerivAt abp (abp' t) t := fun t => ((hαd t).mul (hβd t)).neg
  have hab'' : HasDerivAt abp' (-(2 * u * v)) 0 := by
    have h1 := ((hasDerivAt_const 0 u).mul (hβd 0)).add ((hαd 0).mul (hasDerivAt_const 0 v))
    convert h1.neg using 1; simp; ring
  have hc'0 : g_c' 0 = -p * u - q * v := by
    simp only [g_c', abp', W', s1', s2', s1, s2, α, β, zero_mul, add_zero, p, q, A, B]
    field_simp [hr_pos.ne', hR_pos.ne']; ring
  have hc''0 : HasDerivAt g_c' (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB) 0 := by
    convert hab''.add (hW''.div_const 2) using 1
    simp only [hA, hB, hC]; ring
  have hd'0 : g_d' 0 = (-b + A) * u + (-a + B) * v := by
    simp only [g_d', abp', W', s1', s2', s1, s2, α, β, zero_mul, add_zero, A, B]
    field_simp [hr_pos.ne', hR_pos.ne']; ring
  have hd''0 : HasDerivAt g_d' (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB)) 0 := by
    convert hab''.sub hW'' using 1
    simp only [hA, hB]; ring
  -- membership of all nodes in (-1,1)
  have hnode_abs : ∀ t ∈ Set.Ioo (-ε) ε,
      |α t| < 1 ∧ |β t| < 1 ∧ |g_u t| < 1 ∧ |g_v t| < 1 ∧ |g_c t| < 1 ∧ |g_d t| < 1 := by
    intro t ht
    have hα := hα_bounds t ht
    have hβ := hβ_bounds t ht
    constructor
    · exact hα.1
    constructor
    · exact hβ
    constructor
    · simpa [g_u] using quad_node_abs_lt_one hα.1
    constructor
    · simpa [g_v] using quad_node_abs_lt_one hβ
    constructor
    · -- g_c = abp + W/2
      have hW : W t = Real.sqrt (1 - (α t) ^ 2) * Real.sqrt (1 - (β t) ^ 2) := rfl
      have hcross := cross_abs_lt_one hα.1 hβ hα.2
      have hgc_eq : g_c t = -(α t * β t) + Real.sqrt (1 - (α t) ^ 2) * Real.sqrt (1 - (β t) ^ 2) / 2 := by
        simp [g_c, abp, W, s1, s2]
      rw [hgc_eq]
      exact hcross.1
    · have hcross := cross_abs_lt_one hα.1 hβ hα.2
      have hgd_eq : g_d t = -(α t * β t) - Real.sqrt (1 - (α t) ^ 2) * Real.sqrt (1 - (β t) ^ 2) := by
        simp [g_d, abp, W, s1, s2]
      rw [hgd_eq]
      exact hcross.2
  -- apply comp2_local
  have hα_mem : ∀ t ∈ Set.Ioo (-ε) ε, |α t| < 1 := fun t ht => (hnode_abs t ht).1
  have hβ_mem : ∀ t ∈ Set.Ioo (-ε) ε, |(-β) t| < 1 := fun t ht => by
    simpa [abs_neg] using (hnode_abs t ht).2.1
  have hgu_mem : ∀ t ∈ Set.Ioo (-ε) ε, |g_u t| < 1 := fun t ht => (hnode_abs t ht).2.2.1
  have hgv_mem : ∀ t ∈ Set.Ioo (-ε) ε, |g_v t| < 1 := fun t ht => (hnode_abs t ht).2.2.2.1
  have hgc_mem : ∀ t ∈ Set.Ioo (-ε) ε, |g_c t| < 1 := fun t ht => (hnode_abs t ht).2.2.2.2.1
  have hgd_mem : ∀ t ∈ Set.Ioo (-ε) ε, |g_d t| < 1 := fun t ht => (hnode_abs t ht).2.2.2.2.2
  have ha_2 := comp2_local (F := F) (F1 := F1) (F2 := F2) (γ := α) (γ' := fun _ => u)
    (γ0 := a) (γ'0 := u) (γ''0 := 0) hε (by simp [α]) rfl hα_mem
    (fun t _ => hαd t) (hasDerivAt_const 0 u) hF hF1
  have hb_2 := comp2_local (F := F) (F1 := F1) (F2 := F2) (γ := fun t => -β t) (γ' := fun _ => -v)
    (γ0 := -b) (γ'0 := -v) (γ''0 := 0) hε (by simp [β]) rfl hβ_mem
    (fun t _ => (hβd t).neg) (hasDerivAt_const 0 (-v)) hF hF1
  have hgu_2 := comp2_local (F := F) (F1 := F1) (F2 := F2) (γ := g_u) (γ' := g_u')
    (γ0 := ua) (γ'0 := 3 * a * u) (γ''0 := 3 * u ^ 2) hε
    (by simp [g_u, α, ua]) (by simp [g_u', α]) hgu_mem
    (fun t _ => by convert (((hαd t).pow 2).const_mul 3 |>.sub_const 1).div_const 2 using 1; dsimp only [g_u']; ring)
    (by convert ((hαd 0).const_mul 3).mul_const u using 1; ring) hF hF1
  have hgv_2 := comp2_local (F := F) (F1 := F1) (F2 := F2) (γ := g_v) (γ' := g_v')
    (γ0 := vb) (γ'0 := 3 * b * v) (γ''0 := 3 * v ^ 2) hε
    (by simp [g_v, β, vb]) (by simp [g_v', β]) hgv_mem
    (fun t _ => by convert (((hβd t).pow 2).const_mul 3 |>.sub_const 1).div_const 2 using 1; dsimp only [g_v']; ring)
    (by convert ((hβd 0).const_mul 3).mul_const v using 1; ring) hF hF1
  have hgc_2 := comp2_local (F := F) (F1 := F1) (F2 := F2) (γ := g_c) (γ' := g_c')
    (γ0 := c) (γ'0 := -p * u - q * v) (γ''0 := -u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB) hε
    (by simp [g_c, abp, W, s1, s2, α, β, c, w, r, R]) hc'0 hgc_mem
    (fun t ht => (habd t).add ((hWd t ht).div_const 2)) hc''0 hF hF1
  have hgd_2 := comp2_local (F := F) (F1 := F1) (F2 := F2) (γ := g_d) (γ' := g_d')
    (γ0 := d) (γ'0 := (-b + A) * u + (-a + B) * v)
    (γ''0 := u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB)) hε
    (by simp [g_d, abp, W, s1, s2, α, β, d, w, r, R]) hd'0 hgd_mem
    (fun t ht => (habd t).sub (hWd t ht)) hd''0 hF hF1
  let E : ℝ → ℝ := fun t =>
    3 * (F (α t) + F (-β t) + F (g_u t) + F (g_v t) + 2 * F (g_c t) + F (g_d t))
  let E' : ℝ → ℝ := fun t =>
    3 * (F1 (α t) * u + F1 (-β t) * (-v) + F1 (g_u t) * g_u' t + F1 (g_v t) * g_v' t +
      2 * (F1 (g_c t) * g_c' t) + F1 (g_d t) * g_d' t)
  have hEfun : (fun t => ringEnergy F (a + t * u) (-(b + t * v))) = E := by
    ext t
    have hsq : (-(b + t * v)) ^ 2 = (b + t * v) ^ 2 := by ring
    have hc_eq : (a + t * u) * (-(b + t * v)) +
        Real.sqrt (1 - (a + t * u) ^ 2) * Real.sqrt (1 - (-(b + t * v)) ^ 2) / 2 = g_c t := by
      simp only [g_c, abp, W, s1, s2, α, β, hsq]; ring
    have hd_eq : (a + t * u) * (-(b + t * v)) -
        Real.sqrt (1 - (a + t * u) ^ 2) * Real.sqrt (1 - (-(b + t * v)) ^ 2) = g_d t := by
      simp only [g_d, abp, W, s1, s2, α, β, hsq]; ring
    have hu_eq : (3 * (a + t * u) ^ 2 - 1) / 2 = g_u t := by simp only [g_u, α]
    have hv_eq : (3 * (-(b + t * v)) ^ 2 - 1) / 2 = g_v t := by simp only [g_v, β, hsq]
    simp only [ringEnergy, E, α, β]
    rw [hc_eq, hd_eq, hu_eq, hv_eq]
  have hE1 : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt E (E' t) t := by
    intro t ht
    exact (((((ha_2.1 t ht).add (hb_2.1 t ht)).add (hgu_2.1 t ht)).add (hgv_2.1 t ht)).add
      ((hgc_2.1 t ht).const_mul 2)).add (hgd_2.1 t ht) |>.const_mul 3
  have hE2 : HasDerivAt E'
      (3 * ((F2 a * u ^ 2 + F1 a * 0) + (F2 (-b) * (-v) ^ 2 + F1 (-b) * 0) +
        (F2 ua * (3 * a * u) ^ 2 + F1 ua * (3 * u ^ 2)) +
        (F2 vb * (3 * b * v) ^ 2 + F1 vb * (3 * v ^ 2)) +
        2 * (F2 c * (-p * u - q * v) ^ 2 + F1 c * (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB)) +
        (F2 d * ((-b + A) * u + (-a + B) * v) ^ 2 +
          F1 d * (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB))))) 0 :=
    (((((ha_2.2.add hb_2.2).add hgu_2.2).add hgv_2.2).add (hgc_2.2.const_mul 2)).add hgd_2.2).const_mul 3
  unfold ringCurvature
  rw [hEfun, iteratedDeriv_two_of_nhds hε hE1 hE2]

end M452Curv
end Sphere.Proofs
