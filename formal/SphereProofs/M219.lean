import SphereTasks.Part2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

namespace Sphere.Proofs
open Sphere.Tasks

namespace M219Aux

variable {l r x y a b : ℝ} {m : ℕ → ℝ}

/-- Evaluating the two pencils on an affine polynomial. -/
lemma pencil (hm : ∀ k : ℕ, k ≤ 3 → m k = a*x^k + b*y^k) :
    momentCone l r m ↔ ∀ u v : ℝ,
      l * (a*(u+v*x)^2 + b*(u+v*y)^2) ≤ a*x*(u+v*x)^2 + b*y*(u+v*y)^2 ∧
      a*x*(u+v*x)^2 + b*y*(u+v*y)^2 ≤ r * (a*(u+v*x)^2 + b*(u+v*y)^2) := by
  unfold momentCone
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  dsimp
  rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide)]
  ring_nf

lemma affine_zero (x y : ℝ) (h : ∀ z, 0 ≤ 2*z*x+y) : x = 0 := by
  by_contra hn
  have e : 2 * (-(y+1)/(2*x)) * x + y = -1 := by field_simp; ring
  have := h (-(y+1)/(2*x))
  rw [e] at this
  norm_num at this

lemma nodes (hc : momentCone l r m) (ha : 0 < a) (hb : 0 < b) (hxy : x < y)
    (hm : ∀ k : ℕ, k ≤ 3 → m k = a*x^k + b*y^k) : x ∈ Set.Icc l r ∧ y ∈ Set.Icc l r := by
  have h := (pencil hm).mp hc
  have hx := h (-y) 1
  have hy := h (-x) 1
  have h1 : 0 < a*(-y+x)^2 := mul_pos ha (sq_pos_of_ne_zero (by linarith))
  have h2 : 0 < b*(-x+y)^2 := mul_pos hb (sq_pos_of_ne_zero (by linarith))
  simp only [one_mul, neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    zero_add] at hx hy
  refine ⟨⟨le_of_mul_le_mul_right ?_ h1,le_of_mul_le_mul_right ?_ h1⟩,
    ⟨le_of_mul_le_mul_right ?_ h2,le_of_mul_le_mul_right ?_ h2⟩⟩
  · linarith only [hx.1]
  · linarith only [hx.2]
  · linarith only [hy.1]
  · linarith only [hy.2]

/-- In mean-centered coordinates the offsets have prescribed product and difference. -/
lemma offsets {V : ℝ} (hp : 0 < V) (d : ℝ) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u*v = V ∧ v-u = d := by
  let s := Real.sqrt (d^2 + 4*V)
  have h1 : d < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have h2 : -d < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have he : s^2 = d^2 + 4*V := Real.sq_sqrt (by positivity)
  refine ⟨(s-d)/2,(s+d)/2,by linarith,by linarith,?_,by ring⟩
  nlinarith

/-- The centered third moment fixes the asymmetry left after matching the variance. -/
lemma represent (hc : momentCone l r m) (hlr : l < r) :
    ∃ x y a b : ℝ, x ∈ Set.Icc l r ∧ y ∈ Set.Icc l r ∧
      0 ≤ a ∧ 0 ≤ b ∧ ∀ k : ℕ, k ≤ 3 → m k = a*x^k + b*y^k := by
  have hpos (u v : ℝ) : 0 ≤ u^2*m 0 + 2*u*v*m 1 + v^2*m 2 := by
    exact nonneg_of_mul_nonneg_right
      (by rw [sub_mul]; exact sub_nonneg.mpr ((hc u v).1.trans (hc u v).2))
      (sub_pos.mpr hlr)
  have h0 : 0 ≤ m 0 := by simpa using hpos 1 0
  rcases h0.eq_or_lt with hz | hp
  · have h1 : m 1 = 0 := by
      apply affine_zero _ (m 2)
      intro z
      simpa [← hz] using hpos z 1
    have h2 : m 2 = 0 := by
      apply affine_zero _ (m 3 - l*m 2)
      intro z
      have h := (hc z 1).1
      simp [← hz,h1] at h
      linarith
    have h3 : m 3 = 0 := by
      have h := hc 0 1
      simp [h2] at h
      linarith
    refine ⟨l,l,0,0,⟨le_rfl,hlr.le⟩,⟨le_rfl,hlr.le⟩,le_rfl,le_rfl,?_⟩
    intro k hk
    interval_cases k <;> simp [← hz,h1,h2,h3]
  let t := m 1 / m 0
  have ht : m 1 = t * m 0 := (div_mul_cancel₀ _ hp.ne').symm
  have htr : t ∈ Set.Icc l r := by
    have h := hc 1 0
    simp only [one_pow, zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,one_mul,ht] at h
    exact ⟨le_of_mul_le_mul_right h.1 hp,le_of_mul_le_mul_right h.2 hp⟩
  let q := m 2 - t^2*m 0
  have hq : 0 ≤ q := by
    have h := hpos (-t) 1
    rw [ht] at h
    unfold q
    linarith
  rcases hq.eq_or_lt with hz | hq
  · have h2 : m 2 = t^2*m 0 := sub_eq_zero.mp hz.symm
    have h3 : m 3 = t^3*m 0 := by
      have h := hc (-t) 1
      dsimp at h
      rw [ht,h2] at h
      linarith
    refine ⟨t,t,m 0,0,htr,htr,hp.le,le_rfl,?_⟩
    intro k hk
    interval_cases k <;> simp only [ht,h2,h3,pow_zero] <;> ring
  let d := (m 3 - t^3*m 0 - 3*t*q) / q
  obtain ⟨u,v,hu,hv,hprod,hd⟩ := offsets (div_pos hq hp) d
  have hqeq : q = u*v*m 0 := ((eq_div_iff hp.ne').mp hprod).symm
  have h2 : m 2 = t^2*m 0 + u*v*m 0 := by unfold q at hqeq; linarith
  have h3 : m 3 = t^3*m 0 + 3*t*(u*v*m 0) + (v-u)*(u*v*m 0) := by
    have h := (eq_div_iff hq.ne').mp hd
    rw [hqeq] at h
    linarith
  let a := m 0 * v / (u+v)
  let b := m 0 * u / (u+v)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hm : ∀ k : ℕ, k ≤ 3 → m k = a*(t-u)^k + b*(t+v)^k := by
    intro k hk
    unfold a b
    interval_cases k <;> simp only [ht,h2,h3,pow_zero] <;> field_simp <;> ring
  obtain ⟨hx,hy⟩ := nodes hc ha hb (by linarith : t-u < t+v) hm
  exact ⟨t-u,t+v,a,b,hx,hy,ha.le,hb.le,hm⟩

end M219Aux

theorem verifiedM219 : M219 := by
  intro l r m hlr
  refine ⟨fun h => M219Aux.represent h hlr,?_⟩
  rintro ⟨x,y,a,b,hx,hy,ha,hb,hm⟩
  apply (M219Aux.pencil hm).mpr
  intro u v
  have h₁ := mul_nonneg ha (sq_nonneg (u+v*x))
  have h₂ := mul_nonneg hb (sq_nonneg (u+v*y))
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hx.1 h₁,mul_le_mul_of_nonneg_right hy.1 h₂]
  · linarith only [mul_le_mul_of_nonneg_right hx.2 h₁,mul_le_mul_of_nonneg_right hy.2 h₂]

end Sphere.Proofs
