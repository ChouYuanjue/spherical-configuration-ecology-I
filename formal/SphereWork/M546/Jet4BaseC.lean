-- Adapted from formal/SphereWork/M547/Jet4BaseC.lean at 51f875e1d5f9121d7e5706634e5beea0a985829f.
-- ChouYuanjue, repository CC BY-NC 4.0. Moved to the independent M546 namespace.
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

namespace Sphere.Work.M546.Reused

noncomputable section

open Filter Topology

structure Jet4 (f : ℝ → ℝ) where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  f1 : ℝ → ℝ
  f2 : ℝ → ℝ
  f3 : ℝ → ℝ
  h0 : f 0 = c0
  h1 : f1 0 = c1
  h2 : f2 0 = c2
  h3 : f3 0 = c3
  df0 : ∀ᶠ x in 𝓝 0, HasDerivAt f (f1 x) x
  df1 : ∀ᶠ x in 𝓝 0, HasDerivAt f1 (f2 x) x
  df2 : ∀ᶠ x in 𝓝 0, HasDerivAt f2 (f3 x) x
  df3 : HasDerivAt f3 c4 0

namespace Jet4

lemma deriv_eventually {f : ℝ → ℝ} (J : Jet4 f) : deriv f =ᶠ[𝓝 0] J.f1 :=
  J.df0.mono fun _ hx => hx.deriv

lemma deriv2_eventually {f : ℝ → ℝ} (J : Jet4 f) : deriv (deriv f) =ᶠ[𝓝 0] J.f2 := by
  have h1 : deriv (deriv f) =ᶠ[𝓝 0] deriv J.f1 :=
    J.deriv_eventually.eventually_nhds.mono fun _ hx => Filter.EventuallyEq.deriv_eq hx
  have h2 : deriv J.f1 =ᶠ[𝓝 0] J.f2 := J.df1.mono fun _ hx => hx.deriv
  exact h1.trans h2

lemma deriv3_eventually {f : ℝ → ℝ} (J : Jet4 f) :
    deriv (deriv (deriv f)) =ᶠ[𝓝 0] J.f3 := by
  have h1 : deriv (deriv (deriv f)) =ᶠ[𝓝 0] deriv J.f2 :=
    J.deriv2_eventually.eventually_nhds.mono fun _ hx => Filter.EventuallyEq.deriv_eq hx
  have h2 : deriv J.f2 =ᶠ[𝓝 0] J.f3 := J.df2.mono fun _ hx => hx.deriv
  exact h1.trans h2

lemma eq_iteratedDeriv_two {f : ℝ → ℝ} (J : Jet4 f) : iteratedDeriv 2 f 0 = J.c2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact J.deriv2_eventually.self_of_nhds.trans J.h2

lemma eq_iteratedDeriv_four {f : ℝ → ℝ} (J : Jet4 f) : iteratedDeriv 4 f 0 = J.c4 := by
  have h3 : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, h3]
  rw [J.deriv3_eventually.deriv_eq]
  exact J.df3.deriv

def congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) (J : Jet4 g) : Jet4 f where
  c0 := J.c0; c1 := J.c1; c2 := J.c2; c3 := J.c3; c4 := J.c4
  f1 := J.f1; f2 := J.f2; f3 := J.f3
  h0 := (h 0).trans J.h0
  h1 := J.h1; h2 := J.h2; h3 := J.h3
  df0 := J.df0.mono fun _ hx => hx.congr_of_eventuallyEq (Eventually.of_forall fun y => h y)
  df1 := J.df1
  df2 := J.df2
  df3 := J.df3

def const (a : ℝ) : Jet4 (fun _ => a) where
  c0 := a; c1 := 0; c2 := 0; c3 := 0; c4 := 0
  f1 := fun _ => 0; f2 := fun _ => 0; f3 := fun _ => 0
  h0 := rfl; h1 := rfl; h2 := rfl; h3 := rfl
  df0 := Eventually.of_forall fun x => hasDerivAt_const x a
  df1 := Eventually.of_forall fun x => hasDerivAt_const x 0
  df2 := Eventually.of_forall fun x => hasDerivAt_const x 0
  df3 := hasDerivAt_const 0 0

def idJet : Jet4 (fun x : ℝ => x) where
  c0 := 0; c1 := 1; c2 := 0; c3 := 0; c4 := 0
  f1 := fun _ => 1; f2 := fun _ => 0; f3 := fun _ => 0
  h0 := rfl; h1 := rfl; h2 := rfl; h3 := rfl
  df0 := Eventually.of_forall fun x => hasDerivAt_id x
  df1 := Eventually.of_forall fun x => hasDerivAt_const x 1
  df2 := Eventually.of_forall fun x => hasDerivAt_const x 0
  df3 := hasDerivAt_const 0 0

def add {f g : ℝ → ℝ} (Jf : Jet4 f) (Jg : Jet4 g) : Jet4 (fun x => f x + g x) where
  c0 := Jf.c0 + Jg.c0
  c1 := Jf.c1 + Jg.c1
  c2 := Jf.c2 + Jg.c2
  c3 := Jf.c3 + Jg.c3
  c4 := Jf.c4 + Jg.c4
  f1 := fun x => Jf.f1 x + Jg.f1 x
  f2 := fun x => Jf.f2 x + Jg.f2 x
  f3 := fun x => Jf.f3 x + Jg.f3 x
  h0 := by simp [Jf.h0, Jg.h0]
  h1 := by simp [Jf.h1, Jg.h1]
  h2 := by simp [Jf.h2, Jg.h2]
  h3 := by simp [Jf.h3, Jg.h3]
  df0 := (Jf.df0.and Jg.df0).mono fun _ hx => hx.1.add hx.2
  df1 := (Jf.df1.and Jg.df1).mono fun _ hx => hx.1.add hx.2
  df2 := (Jf.df2.and Jg.df2).mono fun _ hx => hx.1.add hx.2
  df3 := Jf.df3.add Jg.df3

def sub {f g : ℝ → ℝ} (Jf : Jet4 f) (Jg : Jet4 g) : Jet4 (fun x => f x - g x) where
  c0 := Jf.c0 - Jg.c0
  c1 := Jf.c1 - Jg.c1
  c2 := Jf.c2 - Jg.c2
  c3 := Jf.c3 - Jg.c3
  c4 := Jf.c4 - Jg.c4
  f1 := fun x => Jf.f1 x - Jg.f1 x
  f2 := fun x => Jf.f2 x - Jg.f2 x
  f3 := fun x => Jf.f3 x - Jg.f3 x
  h0 := by simp [Jf.h0, Jg.h0]
  h1 := by simp [Jf.h1, Jg.h1]
  h2 := by simp [Jf.h2, Jg.h2]
  h3 := by simp [Jf.h3, Jg.h3]
  df0 := (Jf.df0.and Jg.df0).mono fun _ hx => hx.1.sub hx.2
  df1 := (Jf.df1.and Jg.df1).mono fun _ hx => hx.1.sub hx.2
  df2 := (Jf.df2.and Jg.df2).mono fun _ hx => hx.1.sub hx.2
  df3 := Jf.df3.sub Jg.df3

def neg {f : ℝ → ℝ} (Jf : Jet4 f) : Jet4 (fun x => -f x) where
  c0 := -Jf.c0; c1 := -Jf.c1; c2 := -Jf.c2; c3 := -Jf.c3; c4 := -Jf.c4
  f1 := fun x => -Jf.f1 x; f2 := fun x => -Jf.f2 x; f3 := fun x => -Jf.f3 x
  h0 := by simp [Jf.h0]
  h1 := by simp [Jf.h1]
  h2 := by simp [Jf.h2]
  h3 := by simp [Jf.h3]
  df0 := Jf.df0.mono fun _ hx => hx.neg
  df1 := Jf.df1.mono fun _ hx => hx.neg
  df2 := Jf.df2.mono fun _ hx => hx.neg
  df3 := Jf.df3.neg

def smul (k : ℝ) {f : ℝ → ℝ} (Jf : Jet4 f) : Jet4 (fun x => k * f x) where
  c0 := k * Jf.c0; c1 := k * Jf.c1; c2 := k * Jf.c2; c3 := k * Jf.c3; c4 := k * Jf.c4
  f1 := fun x => k * Jf.f1 x; f2 := fun x => k * Jf.f2 x; f3 := fun x => k * Jf.f3 x
  h0 := by simp [Jf.h0]
  h1 := by simp [Jf.h1]
  h2 := by simp [Jf.h2]
  h3 := by simp [Jf.h3]
  df0 := Jf.df0.mono fun _ hx => hx.const_mul k
  df1 := Jf.df1.mono fun _ hx => hx.const_mul k
  df2 := Jf.df2.mono fun _ hx => hx.const_mul k
  df3 := Jf.df3.const_mul k

def mul {f g : ℝ → ℝ} (Jf : Jet4 f) (Jg : Jet4 g) : Jet4 (fun x => f x * g x) where
  c0 := Jf.c0 * Jg.c0
  c1 := Jf.c1 * Jg.c0 + Jf.c0 * Jg.c1
  c2 := Jf.c2 * Jg.c0 + 2 * (Jf.c1 * Jg.c1) + Jf.c0 * Jg.c2
  c3 := Jf.c3 * Jg.c0 + 3 * (Jf.c2 * Jg.c1) + 3 * (Jf.c1 * Jg.c2) + Jf.c0 * Jg.c3
  c4 := Jf.c4 * Jg.c0 + 4 * (Jf.c3 * Jg.c1) + 6 * (Jf.c2 * Jg.c2) +
        4 * (Jf.c1 * Jg.c3) + Jf.c0 * Jg.c4
  f1 := fun x => Jf.f1 x * g x + f x * Jg.f1 x
  f2 := fun x => Jf.f2 x * g x + 2 * (Jf.f1 x * Jg.f1 x) + f x * Jg.f2 x
  f3 := fun x => Jf.f3 x * g x + 3 * (Jf.f2 x * Jg.f1 x) +
        3 * (Jf.f1 x * Jg.f2 x) + f x * Jg.f3 x
  h0 := by simp [Jf.h0, Jg.h0]
  h1 := by simp [Jf.h0, Jg.h0, Jf.h1, Jg.h1]
  h2 := by simp [Jf.h0, Jg.h0, Jf.h1, Jg.h1, Jf.h2, Jg.h2]
  h3 := by simp [Jf.h0, Jg.h0, Jf.h1, Jg.h1, Jf.h2, Jg.h2, Jf.h3, Jg.h3]
  df0 := (Jf.df0.and Jg.df0).mono fun _ hx => hx.1.fun_mul hx.2
  df1 := (Jf.df0.and Jg.df0 |>.and (Jf.df1.and Jg.df1)).mono fun _ h => by
    have hmul1 := h.2.1.fun_mul h.1.2
    have hmul2 := h.1.1.fun_mul h.2.2
    exact (hmul1.add hmul2).congr_deriv (by ring)
  df2 := (Jf.df0.and Jg.df0 |>.and (Jf.df1.and Jg.df1) |>.and (Jf.df2.and Jg.df2)).mono fun _ h => by
    obtain ⟨⟨⟨hf, hg⟩, ⟨hf1, hg1⟩⟩, ⟨hf2, hg2⟩⟩ := h
    have t1 := hf2.fun_mul hg
    have t2 := (hf1.fun_mul hg1).const_mul 2
    have t3 := hf.fun_mul hg2
    exact ((t1.add t2).add t3).congr_deriv (by ring)
  df3 := by
    have hf := Jf.df0.self_of_nhds
    have hg := Jg.df0.self_of_nhds
    have hf1 := Jf.df1.self_of_nhds
    have hg1 := Jg.df1.self_of_nhds
    have hf2 := Jf.df2.self_of_nhds
    have hg2 := Jg.df2.self_of_nhds
    have t1 := Jf.df3.fun_mul hg
    have t2 := (hf2.fun_mul hg1).const_mul 3
    have t3 := (hf1.fun_mul hg2).const_mul 3
    have t4 := hf.fun_mul Jg.df3
    exact (((t1.add t2).add t3).add t4).congr_deriv (by
      rw [Jf.h0, Jg.h0, Jf.h1, Jg.h1, Jf.h2, Jg.h2, Jf.h3, Jg.h3]; ring)

def expJet {g : ℝ → ℝ} (Jg : Jet4 g) : Jet4 (fun x => Real.exp (g x)) where
  c0 := Real.exp Jg.c0
  c1 := Jg.c1 * Real.exp Jg.c0
  c2 := (Jg.c2 + Jg.c1 ^ 2) * Real.exp Jg.c0
  c3 := (Jg.c3 + 3 * Jg.c1 * Jg.c2 + Jg.c1 ^ 3) * Real.exp Jg.c0
  c4 := (Jg.c4 + 4 * Jg.c1 * Jg.c3 + 3 * Jg.c2 ^ 2 +
          6 * Jg.c1 ^ 2 * Jg.c2 + Jg.c1 ^ 4) * Real.exp Jg.c0
  f1 := fun x => Jg.f1 x * Real.exp (g x)
  f2 := fun x => (Jg.f2 x + Jg.f1 x ^ 2) * Real.exp (g x)
  f3 := fun x => (Jg.f3 x + 3 * (Jg.f1 x * Jg.f2 x) + Jg.f1 x ^ 3) * Real.exp (g x)
  h0 := by simp [Jg.h0]
  h1 := by simp [Jg.h0, Jg.h1]
  h2 := by simp [Jg.h0, Jg.h1, Jg.h2]
  h3 := by simp [Jg.h0, Jg.h1, Jg.h2, Jg.h3]; ring
  df0 := Jg.df0.mono fun x hx => by
    have he := hx.exp
    exact he.congr_deriv (by ring)
  df1 := (Jg.df0.and Jg.df1).mono fun x hx => by
    have he := hx.1.exp
    have hd := hx.2.fun_mul he
    exact hd.congr_deriv (by ring)
  df2 := (Jg.df0.and Jg.df1 |>.and Jg.df2).mono fun x hx => by
    obtain ⟨⟨hg, hg1⟩, hg2⟩ := hx
    have he := hg.exp
    have hcoef := hg2.fun_add (hg1.fun_pow 2)
    have hd := hcoef.fun_mul he
    exact hd.congr_deriv (by ring)
  df3 := by
    have hg := Jg.df0.self_of_nhds
    have hg1 := Jg.df1.self_of_nhds
    have hg2 := Jg.df2.self_of_nhds
    have he := hg.exp
    have hA : HasDerivAt (fun x => Jg.f3 x + 3 * (Jg.f1 x * Jg.f2 x) + Jg.f1 x ^ 3)
        (Jg.c4 + 3 * Jg.c2 ^ 2 + 3 * Jg.c1 * Jg.c3 + 3 * Jg.c1 ^ 2 * Jg.c2) 0 := by
      have h2 := (hg1.fun_mul hg2).const_mul 3
      have h3 := hg1.fun_pow 3
      have h := (Jg.df3.add h2).add h3
      have hfun : HasDerivAt (fun x => Jg.f3 x + 3 * (Jg.f1 x * Jg.f2 x) + Jg.f1 x ^ 3)
          (Jg.c4 + 3 * (Jg.f2 0 * Jg.f2 0 + Jg.f1 0 * Jg.f3 0) + (3 : ℝ) * Jg.f1 0 ^ (3 - 1) * Jg.f2 0) 0 :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
          simp only [Pi.add_apply])
      refine hfun.congr_deriv ?_
      simp only [Jg.h1, Jg.h2, Jg.h3]
      norm_num
      ring
    have hd := hA.fun_mul he
    refine hd.congr_deriv ?_
    rw [Jg.h0, Jg.h1, Jg.h2, Jg.h3]
    ring

end Jet4


namespace Jet4

/-- Jet of `sqrt ∘ g` up to order 4. -/
def sqrtJet {g : ℝ → ℝ} (Jg : Jet4 g) (hg0 : 0 < Jg.c0) : Jet4 (fun x => Real.sqrt (g x)) :=
  let s0 := Real.sqrt Jg.c0
  let s1 := Jg.c1 / (2 * s0)
  let s2 := (2 * Jg.c0 * Jg.c2 - Jg.c1 ^ 2) / (4 * Jg.c0 * s0)
  let s3 := (4 * Jg.c0 ^ 2 * Jg.c3 - 6 * Jg.c0 * Jg.c1 * Jg.c2 + 3 * Jg.c1 ^ 3) /
              (8 * Jg.c0 ^ 2 * s0)
  let s4 := (Jg.c4 - 8 * s1 * s3 - 6 * s2 ^ 2) / (2 * s0)
  { c0 := s0
    c1 := s1
    c2 := s2
    c3 := s3
    c4 := s4
    f1 := fun x => Jg.f1 x / (2 * Real.sqrt (g x))
    f2 := fun x => (2 * g x * Jg.f2 x - Jg.f1 x ^ 2) / (4 * g x * Real.sqrt (g x))
    f3 := fun x => (4 * g x ^ 2 * Jg.f3 x - 6 * (g x * Jg.f1 x * Jg.f2 x) + 3 * Jg.f1 x ^ 3) /
                    (8 * g x ^ 2 * Real.sqrt (g x))
    h0 := by simp [s0, Jg.h0]
    h1 := by simp [s1, s0, Jg.h0, Jg.h1]
    h2 := by simp [s2, s1, s0, Jg.h0, Jg.h1, Jg.h2]
    h3 := by simp [s3, s2, s1, s0, Jg.h0, Jg.h1, Jg.h2, Jg.h3]; ring
    df0 := by
      have hpos : ∀ᶠ x in 𝓝 0, 0 < g x :=
        Jg.df0.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [Jg.h0]; exact hg0))
      exact (Jg.df0.and hpos).mono fun x hx => hx.1.sqrt hx.2.ne'
    df1 := by
      have hpos : ∀ᶠ x in 𝓝 0, 0 < g x :=
        Jg.df0.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [Jg.h0]; exact hg0))
      exact (Jg.df0.and Jg.df1 |>.and hpos).mono fun x h => by
        have hgx_pos := h.2
        have hs_pos : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgx_pos
        have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgx_pos.le
        have hden : HasDerivAt (fun y => 2 * Real.sqrt (g y)) (2 * (Jg.f1 x / (2 * Real.sqrt (g x)))) x :=
          (h.1.1.sqrt hgx_pos.ne').const_mul 2
        have hd := h.1.2.div hden (by positivity)
        refine hd.congr_deriv ?_
        field_simp [hgx_pos.ne', hs_pos.ne']
        rw [hsq]; ring
    df2 := by
      have hpos : ∀ᶠ x in 𝓝 0, 0 < g x :=
        Jg.df0.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [Jg.h0]; exact hg0))
      filter_upwards [Jg.df0, Jg.df1, Jg.df2, hpos] with x hg hg1 hg2 hgx_pos
      have hs_pos : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgx_pos
      have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgx_pos.le
      have hnum := ((hg.const_mul 2).fun_mul hg2).fun_sub (hg1.fun_pow 2)
      have hden := (hg.const_mul 4).fun_mul (hg.sqrt hgx_pos.ne')
      have hne : 4 * g x * Real.sqrt (g x) ≠ 0 := by positivity
      have hd := hnum.fun_div hden hne
      refine hd.congr_deriv ?_
      field_simp [hgx_pos.ne', hs_pos.ne']
      rw [hsq]
      ring
    df3 := by
      have hg0_val : g 0 = Jg.c0 := Jg.h0
      have hgx_pos : 0 < g 0 := hg0_val ▸ hg0
      have hs_pos : 0 < Real.sqrt (g 0) := Real.sqrt_pos.mpr hgx_pos
      have hsq : Real.sqrt (g 0) ^ 2 = g 0 := Real.sq_sqrt hgx_pos.le
      have hg := Jg.df0.self_of_nhds
      have hg1 := Jg.df1.self_of_nhds
      have hg2 := Jg.df2.self_of_nhds
      have hsq_deriv : HasDerivAt (fun x => Real.sqrt (g x)) (Jg.f1 0 / (2 * Real.sqrt (g 0))) 0 :=
        hg.sqrt hgx_pos.ne'
      have hnum : HasDerivAt (fun x => 4 * g x ^ 2 * Jg.f3 x - 6 * (g x * Jg.f1 x * Jg.f2 x) + 3 * Jg.f1 x ^ 3)
          (4 * (2 * g 0 * Jg.f1 0) * Jg.f3 0 + 4 * g 0 ^ 2 * Jg.c4 -
            (6 * ((Jg.f1 0 * Jg.f1 0 + g 0 * Jg.f2 0) * Jg.f2 0 + g 0 * Jg.f1 0 * Jg.f3 0)) +
            3 * (3 * Jg.f1 0 ^ 2 * Jg.f2 0)) 0 := by
        have hA : HasDerivAt (fun x => g x ^ 2) (2 * g 0 * Jg.f1 0) 0 := by
          simpa using hg.fun_pow 2
        have hB : HasDerivAt (fun x => 4 * g x ^ 2 * Jg.f3 x)
            (4 * (2 * g 0 * Jg.f1 0) * Jg.f3 0 + 4 * g 0 ^ 2 * Jg.c4) 0 :=
          (hA.const_mul 4).fun_mul Jg.df3
        have hC : HasDerivAt (fun x => g x * Jg.f1 x * Jg.f2 x)
            ((Jg.f1 0 * Jg.f1 0 + g 0 * Jg.f2 0) * Jg.f2 0 + g 0 * Jg.f1 0 * Jg.f3 0) 0 :=
          (hg.fun_mul hg1).fun_mul hg2
        have hD : HasDerivAt (fun x => 6 * (g x * Jg.f1 x * Jg.f2 x))
            (6 * ((Jg.f1 0 * Jg.f1 0 + g 0 * Jg.f2 0) * Jg.f2 0 + g 0 * Jg.f1 0 * Jg.f3 0)) 0 :=
          hC.const_mul 6
        have hE : HasDerivAt (fun x => 3 * Jg.f1 x ^ 3) (3 * (3 * Jg.f1 0 ^ 2 * Jg.f2 0)) 0 :=
          (hg1.fun_pow 3).const_mul 3
        exact (hB.fun_sub hD).fun_add hE
      have hden : HasDerivAt (fun x => 8 * g x ^ 2 * Real.sqrt (g x))
          (8 * (2 * g 0 * Jg.f1 0) * Real.sqrt (g 0) +
            8 * g 0 ^ 2 * (Jg.f1 0 / (2 * Real.sqrt (g 0)))) 0 := by
        have hA : HasDerivAt (fun x => g x ^ 2) (2 * g 0 * Jg.f1 0) 0 := by
          simpa using hg.fun_pow 2
        exact (hA.const_mul 8).fun_mul hsq_deriv
      have hne : 8 * g 0 ^ 2 * Real.sqrt (g 0) ≠ 0 := by positivity
      have hd := hnum.fun_div hden hne
      refine hd.congr_deriv ?_
      rw [Jg.h0, Jg.h1, Jg.h2, Jg.h3]
      have hs_pos' : 0 < Real.sqrt Jg.c0 := Real.sqrt_pos.mpr hg0
      have hsq' : Real.sqrt Jg.c0 ^ 2 = Jg.c0 := Real.sq_sqrt hg0.le
      simp only [s4, s3, s2, s1, s0]
      field_simp [hg0.ne', hs_pos'.ne']
      rw [hsq']
      ring
}

end Jet4
end
end Sphere.Work.M546.Reused

namespace Sphere.Work.M546.Reused
noncomputable section
open Filter Topology

namespace Jet4

private lemma hasDerivAt_lin (b c x : ℝ) :
    HasDerivAt (fun y : ℝ => b + 2 * c * y) (2 * c) x := by
  exact ((hasDerivAt_const x b).fun_add ((hasDerivAt_id x).const_mul (2 * c))).congr_deriv (by ring)

private lemma hasDerivAt_quad (θ b c x : ℝ) :
    HasDerivAt (fun y : ℝ => θ + b * y + c * y ^ 2) (b + 2 * c * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => θ + b * y) b x :=
    ((hasDerivAt_const x θ).fun_add ((hasDerivAt_id x).const_mul b)).congr_deriv (by ring)
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun y : ℝ => c * y ^ 2) (2 * c * x) x :=
    (hp.const_mul c).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- Jet of `cos (θ + b t + c t^2)`. -/
def cosQuadJet (θ b c : ℝ) : Jet4 (fun x : ℝ => Real.cos (θ + b * x + c * x ^ 2)) where
  c0 := Real.cos θ
  c1 := -b * Real.sin θ
  c2 := -(b ^ 2) * Real.cos θ - 2 * c * Real.sin θ
  c3 := -6 * b * c * Real.cos θ + b ^ 3 * Real.sin θ
  c4 := (b ^ 4 - 12 * c ^ 2) * Real.cos θ + 12 * b ^ 2 * c * Real.sin θ
  f1 := fun x => -(b + 2 * c * x) * Real.sin (θ + b * x + c * x ^ 2)
  f2 := fun x => -2 * c * Real.sin (θ + b * x + c * x ^ 2) -
      (b + 2 * c * x) ^ 2 * Real.cos (θ + b * x + c * x ^ 2)
  f3 := fun x => -6 * c * (b + 2 * c * x) * Real.cos (θ + b * x + c * x ^ 2) +
      (b + 2 * c * x) ^ 3 * Real.sin (θ + b * x + c * x ^ 2)
  h0 := by ring
  h1 := by ring
  h2 := by ring
  h3 := by ring
  df0 := Eventually.of_forall fun x => by
    exact (hasDerivAt_quad θ b c x).cos.congr_deriv (by ring)
  df1 := Eventually.of_forall fun x => by
    have hlin := hasDerivAt_quad θ b c x
    have hneg := (hasDerivAt_lin b c x).fun_neg
    exact (hneg.fun_mul hlin.sin).congr_deriv (by ring)
  df2 := Eventually.of_forall fun x => by
    have hlin := hasDerivAt_quad θ b c x
    have hs := hlin.sin
    have hc := hlin.cos
    have hsq : HasDerivAt (fun y : ℝ => (b + 2 * c * y) ^ 2)
        (2 * (b + 2 * c * x) * (2 * c)) x :=
      ((hasDerivAt_lin b c x).fun_pow 2).congr_deriv (by norm_num)
    exact ((hs.const_mul (-2 * c)).fun_sub (hsq.fun_mul hc)).congr_deriv (by ring)
  df3 := by
    have hlin := hasDerivAt_quad θ b c 0
    have hs := hlin.sin
    have hc := hlin.cos
    have hlin' := hasDerivAt_lin b c 0
    have hprod1 : HasDerivAt
        (fun y : ℝ => -6 * c * (b + 2 * c * y) * Real.cos (θ + b * y + c * y ^ 2))
        ((-6 * c) * (2 * c) * Real.cos θ + (-6 * c * b) * (-Real.sin θ * b)) 0 :=
      ((hlin'.const_mul (-6 * c)).fun_mul hc).congr_deriv (by ring)
    have hbase : HasDerivAt (fun y : ℝ => (b + 2 * c * y) ^ 3)
        (3 * b ^ 2 * (2 * c)) 0 :=
      (hlin'.fun_pow 3).congr_deriv (by norm_num)
    have hprod2 : HasDerivAt
        (fun y : ℝ => (b + 2 * c * y) ^ 3 * Real.sin (θ + b * y + c * y ^ 2))
        (3 * b ^ 2 * (2 * c) * Real.sin θ + b ^ 3 * (Real.cos θ * b)) 0 :=
      (hbase.fun_mul hs).congr_deriv (by ring)
    exact (hprod1.fun_add hprod2).congr_deriv (by ring)

/-- Jet of `sin (θ + b t + c t^2)`. -/
def sinQuadJet (θ b c : ℝ) : Jet4 (fun x : ℝ => Real.sin (θ + b * x + c * x ^ 2)) where
  c0 := Real.sin θ
  c1 := b * Real.cos θ
  c2 := -(b ^ 2) * Real.sin θ + 2 * c * Real.cos θ
  c3 := -6 * b * c * Real.sin θ - b ^ 3 * Real.cos θ
  c4 := (b ^ 4 - 12 * c ^ 2) * Real.sin θ - 12 * b ^ 2 * c * Real.cos θ
  f1 := fun x => (b + 2 * c * x) * Real.cos (θ + b * x + c * x ^ 2)
  f2 := fun x => 2 * c * Real.cos (θ + b * x + c * x ^ 2) -
      (b + 2 * c * x) ^ 2 * Real.sin (θ + b * x + c * x ^ 2)
  f3 := fun x => -6 * c * (b + 2 * c * x) * Real.sin (θ + b * x + c * x ^ 2) -
      (b + 2 * c * x) ^ 3 * Real.cos (θ + b * x + c * x ^ 2)
  h0 := by ring
  h1 := by ring
  h2 := by ring
  h3 := by ring
  df0 := Eventually.of_forall fun x => by
    exact (hasDerivAt_quad θ b c x).sin.congr_deriv (by ring)
  df1 := Eventually.of_forall fun x => by
    have hlin := hasDerivAt_quad θ b c x
    have hc := hlin.cos
    exact ((hasDerivAt_lin b c x).fun_mul hc).congr_deriv (by ring)
  df2 := Eventually.of_forall fun x => by
    have hlin := hasDerivAt_quad θ b c x
    have hs := hlin.sin
    have hc := hlin.cos
    have hsq : HasDerivAt (fun y : ℝ => (b + 2 * c * y) ^ 2)
        (2 * (b + 2 * c * x) * (2 * c)) x :=
      ((hasDerivAt_lin b c x).fun_pow 2).congr_deriv (by norm_num)
    exact ((hc.const_mul (2 * c)).fun_sub (hsq.fun_mul hs)).congr_deriv (by ring)
  df3 := by
    have hlin := hasDerivAt_quad θ b c 0
    have hs := hlin.sin
    have hc := hlin.cos
    have hlin' := hasDerivAt_lin b c 0
    have hprod1 : HasDerivAt
        (fun y : ℝ => -6 * c * (b + 2 * c * y) * Real.sin (θ + b * y + c * y ^ 2))
        ((-6 * c) * (2 * c) * Real.sin θ + (-6 * c * b) * (Real.cos θ * b)) 0 :=
      ((hlin'.const_mul (-6 * c)).fun_mul hs).congr_deriv (by ring)
    have hbase : HasDerivAt (fun y : ℝ => (b + 2 * c * y) ^ 3)
        (3 * b ^ 2 * (2 * c)) 0 :=
      (hlin'.fun_pow 3).congr_deriv (by norm_num)
    have hprod2 : HasDerivAt
        (fun y : ℝ => (b + 2 * c * y) ^ 3 * Real.cos (θ + b * y + c * y ^ 2))
        (3 * b ^ 2 * (2 * c) * Real.cos θ + b ^ 3 * (-Real.sin θ * b)) 0 :=
      (hbase.fun_mul hc).congr_deriv (by ring)
    exact (hprod1.fun_sub hprod2).congr_deriv (by ring)

end Jet4
end
open Sphere.Tasks

lemma codeQ_pos_C : 0 < codeQ := by unfold codeQ; positivity
lemma codeQ_lt_one_C : codeQ < 1 := by
  unfold codeQ
  have h1 : (1 : ℝ) < 1 + 2 * Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact (div_lt_one (by positivity)).mpr h1
lemma one_sub_codeQ_pos_C : 0 < 1 - codeQ := sub_pos.mpr codeQ_lt_one_C
end Sphere.Work.M546.Reused
