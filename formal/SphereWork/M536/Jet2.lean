import SphereTasks.Part5
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Sphere.Work.M536

noncomputable section

open scoped Topology
open Filter

structure Jet2 (f : ℝ → ℝ) where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  f1 : ℝ → ℝ
  hf0 : ∀ᶠ x in 𝓝 0, HasDerivAt f (f1 x) x
  hf1 : HasDerivAt f1 c2 0
  hc0 : f 0 = c0
  hc1 : f1 0 = c1

namespace Jet2

lemma eq_iteratedDeriv_two {f : ℝ → ℝ} (j : Jet2 f) :
    iteratedDeriv 2 f 0 = j.c2 := by
  have h1 : deriv f =ᶠ[𝓝 0] j.f1 := j.hf0.mono fun x hx => hx.deriv
  have h2 : deriv (deriv f) 0 = j.c2 :=
    (HasDerivAt.congr_of_eventuallyEq j.hf1 h1).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h2

def congr {f g : ℝ → ℝ} (hfg : ∀ x, f x = g x) (j : Jet2 g) : Jet2 f where
  c0 := j.c0
  c1 := j.c1
  c2 := j.c2
  f1 := j.f1
  hf0 := j.hf0.mono fun _ hx => hx.congr_of_eventuallyEq (Eventually.of_forall fun y => hfg y)
  hf1 := j.hf1
  hc0 := by rw [hfg]; exact j.hc0
  hc1 := j.hc1

def const (a : ℝ) : Jet2 (fun _ => a) where
  c0 := a
  c1 := 0
  c2 := 0
  f1 := fun _ => 0
  hf0 := Eventually.of_forall fun x => hasDerivAt_const x a
  hf1 := hasDerivAt_const 0 0
  hc0 := rfl
  hc1 := rfl

def idJet : Jet2 (fun x => x) where
  c0 := 0
  c1 := 1
  c2 := 0
  f1 := fun _ => 1
  hf0 := Eventually.of_forall fun x => hasDerivAt_id x
  hf1 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  hc0 := rfl
  hc1 := rfl

def add {f g : ℝ → ℝ} (jf : Jet2 f) (jg : Jet2 g) : Jet2 (fun x => f x + g x) where
  c0 := jf.c0 + jg.c0
  c1 := jf.c1 + jg.c1
  c2 := jf.c2 + jg.c2
  f1 := fun x => jf.f1 x + jg.f1 x
  hf0 := (jf.hf0.and jg.hf0).mono fun _ hx => hx.1.fun_add hx.2
  hf1 := jf.hf1.fun_add jg.hf1
  hc0 := by rw [jf.hc0, jg.hc0]
  hc1 := by rw [jf.hc1, jg.hc1]

def sub {f g : ℝ → ℝ} (jf : Jet2 f) (jg : Jet2 g) : Jet2 (fun x => f x - g x) where
  c0 := jf.c0 - jg.c0
  c1 := jf.c1 - jg.c1
  c2 := jf.c2 - jg.c2
  f1 := fun x => jf.f1 x - jg.f1 x
  hf0 := (jf.hf0.and jg.hf0).mono fun _ hx => hx.1.fun_sub hx.2
  hf1 := jf.hf1.fun_sub jg.hf1
  hc0 := by rw [jf.hc0, jg.hc0]
  hc1 := by rw [jf.hc1, jg.hc1]

def neg {f : ℝ → ℝ} (jf : Jet2 f) : Jet2 (fun x => -f x) where
  c0 := -jf.c0
  c1 := -jf.c1
  c2 := -jf.c2
  f1 := fun x => -jf.f1 x
  hf0 := jf.hf0.mono fun _ hx => hx.fun_neg
  hf1 := jf.hf1.fun_neg
  hc0 := by rw [jf.hc0]
  hc1 := by rw [jf.hc1]

def smul (a : ℝ) {f : ℝ → ℝ} (jf : Jet2 f) : Jet2 (fun x => a * f x) where
  c0 := a * jf.c0
  c1 := a * jf.c1
  c2 := a * jf.c2
  f1 := fun x => a * jf.f1 x
  hf0 := jf.hf0.mono fun _ hx => hx.const_mul a
  hf1 := jf.hf1.const_mul a
  hc0 := by rw [jf.hc0]
  hc1 := by rw [jf.hc1]

def mul {f g : ℝ → ℝ} (jf : Jet2 f) (jg : Jet2 g) : Jet2 (fun x => f x * g x) where
  c0 := jf.c0 * jg.c0
  c1 := jf.c1 * jg.c0 + jf.c0 * jg.c1
  c2 := jf.c2 * jg.c0 + 2 * jf.c1 * jg.c1 + jf.c0 * jg.c2
  f1 := fun x => jf.f1 x * g x + f x * jg.f1 x
  hf0 := (jf.hf0.and jg.hf0).mono fun _ hx => hx.1.fun_mul hx.2
  hf1 := by
    have hfp : HasDerivAt f jf.c1 0 := by simpa only [jf.hc1] using jf.hf0.self_of_nhds
    have hgp : HasDerivAt g jg.c1 0 := by simpa only [jg.hc1] using jg.hf0.self_of_nhds
    have t1 := jf.hf1.fun_mul hgp
    have t2 := hfp.fun_mul jg.hf1
    refine (t1.fun_add t2).congr_deriv ?_
    rw [jf.hc0, jg.hc0, jf.hc1, jg.hc1]
    ring
  hc0 := by rw [jf.hc0, jg.hc0]
  hc1 := by rw [jf.hc0, jg.hc0, jf.hc1, jg.hc1]

def sqrt {g : ℝ → ℝ} (jg : Jet2 g) (hg0 : 0 < jg.c0) : Jet2 (fun x => Real.sqrt (g x)) where
  c0 := Real.sqrt jg.c0
  c1 := jg.c1 / (2 * Real.sqrt jg.c0)
  c2 := (2 * jg.c0 * jg.c2 - jg.c1 ^ 2) / (4 * jg.c0 * Real.sqrt jg.c0)
  f1 := fun x => jg.f1 x / (2 * Real.sqrt (g x))
  hf0 := by
    have hcont : ContinuousAt g 0 := jg.hf0.self_of_nhds.continuousAt
    have hpos : ∀ᶠ x in 𝓝 0, 0 < g x := hcont.eventually (Ioi_mem_nhds (by simpa only [jg.hc0] using hg0))
    exact (jg.hf0.and hpos).mono fun x hx => ((Real.hasDerivAt_sqrt hx.2.ne').comp x hx.1).congr_deriv (by ring)
  hf1 := by
    have hg_pos0 : 0 < g 0 := by simpa only [jg.hc0] using hg0
    have hgp : HasDerivAt g jg.c1 0 := by simpa only [jg.hc1] using jg.hf0.self_of_nhds
    have hsqrt : HasDerivAt (fun x => Real.sqrt (g x)) (jg.c1 / (2 * Real.sqrt (g 0))) 0 :=
      ((Real.hasDerivAt_sqrt hg_pos0.ne').comp 0 hgp).congr_deriv (by ring)
    have hden : HasDerivAt (fun x => 2 * Real.sqrt (g x)) (2 * (jg.c1 / (2 * Real.sqrt (g 0)))) 0 :=
      hsqrt.const_mul 2
    have hden_ne : 2 * Real.sqrt (g 0) ≠ 0 := by positivity
    have hq := jg.hf1.fun_div hden hden_ne
    refine hq.congr_deriv ?_
    rw [jg.hc0, jg.hc1]
    have hsq : Real.sqrt jg.c0 ^ 2 = jg.c0 := Real.sq_sqrt hg0.le
    have hsr_ne : Real.sqrt jg.c0 ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
    field_simp [hsr_ne, hg0.ne']
    nlinarith only [hsq]
  hc0 := by rw [jg.hc0]
  hc1 := by rw [jg.hc0, jg.hc1]

def cosLin (θ ω : ℝ) : Jet2 (fun x => Real.cos (θ + ω * x)) where
  c0 := Real.cos θ
  c1 := -ω * Real.sin θ
  c2 := -(ω ^ 2) * Real.cos θ
  f1 := fun x => -ω * Real.sin (θ + ω * x)
  hf0 := Eventually.of_forall fun x => by
    have h1 : HasDerivAt (fun t => θ + ω * t) ω x := by
      simpa using (hasDerivAt_const x θ).fun_add ((hasDerivAt_id x).const_mul ω)
    simpa [mul_comm, mul_neg, neg_mul] using h1.cos
  hf1 := by
    have h1 : HasDerivAt (fun t => θ + ω * t) ω 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) θ).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul ω)
    have h2 := h1.sin.const_mul (-ω)
    refine h2.congr_deriv ?_; simp [sq]; ring
  hc0 := by simp
  hc1 := by simp

def sinLin (θ ω : ℝ) : Jet2 (fun x => Real.sin (θ + ω * x)) where
  c0 := Real.sin θ
  c1 := ω * Real.cos θ
  c2 := -(ω ^ 2) * Real.sin θ
  f1 := fun x => ω * Real.cos (θ + ω * x)
  hf0 := Eventually.of_forall fun x => by
    have h1 : HasDerivAt (fun t => θ + ω * t) ω x := by
      simpa using (hasDerivAt_const x θ).fun_add ((hasDerivAt_id x).const_mul ω)
    simpa [mul_comm] using h1.sin
  hf1 := by
    have h1 : HasDerivAt (fun t => θ + ω * t) ω 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) θ).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul ω)
    have h2 := h1.cos.const_mul ω
    refine h2.congr_deriv ?_; simp [sq]; ring
  hc0 := by simp
  hc1 := by simp

def expLin (a ω : ℝ) : Jet2 (fun x => a * Real.exp (ω * x)) where
  c0 := a
  c1 := a * ω
  c2 := a * ω ^ 2
  f1 := fun x => a * ω * Real.exp (ω * x)
  hf0 := Eventually.of_forall fun x => by
    have h1 : HasDerivAt (fun t => ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    simpa [mul_assoc, mul_comm] using (h1.exp.const_mul a).congr_deriv (by ring)
  hf1 := by
    have h1 : HasDerivAt (fun t => ω * t) ω 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    have h2 := h1.exp.const_mul (a * ω)
    refine h2.congr_deriv ?_
    simp [Real.exp_zero]; ring
  hc0 := by simp
  hc1 := by simp

def softExpComp (s : ℝ) (hs : s ≠ 0) {g : ℝ → ℝ} (jg : Jet2 g) :
    Jet2 (fun x => (Real.exp (s * g x) - 1) / s) where
  c0 := (Real.exp (s * jg.c0) - 1) / s
  c1 := jg.c1 * Real.exp (s * jg.c0)
  c2 := (jg.c2 + s * jg.c1 ^ 2) * Real.exp (s * jg.c0)
  f1 := fun x => jg.f1 x * Real.exp (s * g x)
  hf0 := jg.hf0.mono fun x hx => by
    have he := (hx.const_mul s).exp
    have hd := ((he.sub_const 1).div_const s)
    refine hd.congr_deriv ?_
    field_simp [hs]
  hf1 := by
    have hgp : HasDerivAt g jg.c1 0 := by simpa only [jg.hc1] using jg.hf0.self_of_nhds
    have he := (hgp.const_mul s).exp
    have hp := jg.hf1.fun_mul he
    refine hp.congr_deriv ?_
    rw [jg.hc0, jg.hc1]
    ring
  hc0 := by rw [jg.hc0]
  hc1 := by rw [jg.hc0, jg.hc1]

end Jet2
end
end Sphere.Work.M536
