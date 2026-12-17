-- The local derivative-witness approach follows formal/SphereWork/M523/Jet3.lean
-- at 96426d09074aeee287a92adf01c8630cc73bc67a, qq290637843 (CC BY-NC 4.0).
-- Fourth-order witnesses and recurrence operations are specific to M540.
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace Sphere.Work.M540

open Filter Topology
noncomputable section

/-- A fourth-order derivative witness. The lower derivative identities hold
on an actual neighbourhood, so the result controls iterated derivatives. -/
structure Jet (f : ℝ → ℝ) where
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
  d0 : ∀ᶠ x in 𝓝 0, HasDerivAt f (f1 x) x
  d1 : ∀ᶠ x in 𝓝 0, HasDerivAt f1 (f2 x) x
  d2 : ∀ᶠ x in 𝓝 0, HasDerivAt f2 (f3 x) x
  d3 : HasDerivAt f3 c4 0

namespace Jet

lemma d1_eq {f : ℝ → ℝ} (J : Jet f) : deriv f =ᶠ[𝓝 0] J.f1 :=
  J.d0.mono fun _ hx => hx.deriv

lemma d2_eq {f : ℝ → ℝ} (J : Jet f) : iteratedDeriv 2 f =ᶠ[𝓝 0] J.f2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (deriv f) =ᶠ[𝓝 0] deriv J.f1 :=
    J.d1_eq.eventually_nhds.mono fun _ hx => Filter.EventuallyEq.deriv_eq hx
  have h2 : deriv J.f1 =ᶠ[𝓝 0] J.f2 := J.d1.mono fun _ hx => hx.deriv
  exact h1.trans h2

lemma d3_eq {f : ℝ → ℝ} (J : Jet f) : iteratedDeriv 3 f =ᶠ[𝓝 0] J.f3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have h1 : deriv (iteratedDeriv 2 f) =ᶠ[𝓝 0] deriv J.f2 :=
    J.d2_eq.eventually_nhds.mono fun _ hx => Filter.EventuallyEq.deriv_eq hx
  have h2 : deriv J.f2 =ᶠ[𝓝 0] J.f3 := J.d2.mono fun _ hx => hx.deriv
  exact h1.trans h2

lemma second {f : ℝ → ℝ} (J : Jet f) : iteratedDeriv 2 f 0 = J.c2 :=
  J.d2_eq.self_of_nhds.trans J.h2

lemma fourth {f : ℝ → ℝ} (J : Jet f) : iteratedDeriv 4 f 0 = J.c4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, J.d3_eq.deriv_eq]
  exact J.d3.deriv

def const (c : ℝ) : Jet (fun _ => c) where
  c0 := c; c1 := 0; c2 := 0; c3 := 0; c4 := 0
  f1 := fun _ => 0; f2 := fun _ => 0; f3 := fun _ => 0
  h0 := rfl; h1 := rfl; h2 := rfl; h3 := rfl
  d0 := Eventually.of_forall fun x => hasDerivAt_const x c
  d1 := Eventually.of_forall fun x => hasDerivAt_const x 0
  d2 := Eventually.of_forall fun x => hasDerivAt_const x 0
  d3 := hasDerivAt_const 0 0

def var : Jet (fun x : ℝ => x) where
  c0 := 0; c1 := 1; c2 := 0; c3 := 0; c4 := 0
  f1 := fun _ => 1; f2 := fun _ => 0; f3 := fun _ => 0
  h0 := rfl; h1 := rfl; h2 := rfl; h3 := rfl
  d0 := Eventually.of_forall fun x => hasDerivAt_id x
  d1 := Eventually.of_forall fun x => hasDerivAt_const x 1
  d2 := Eventually.of_forall fun x => hasDerivAt_const x 0
  d3 := hasDerivAt_const 0 0

def add {f g : ℝ → ℝ} (J : Jet f) (K : Jet g) : Jet (fun x => f x + g x) where
  c0 := J.c0 + K.c0; c1 := J.c1 + K.c1; c2 := J.c2 + K.c2
  c3 := J.c3 + K.c3; c4 := J.c4 + K.c4
  f1 := fun x => J.f1 x + K.f1 x
  f2 := fun x => J.f2 x + K.f2 x
  f3 := fun x => J.f3 x + K.f3 x
  h0 := by simp [J.h0, K.h0]
  h1 := by simp [J.h1, K.h1]
  h2 := by simp [J.h2, K.h2]
  h3 := by simp [J.h3, K.h3]
  d0 := (J.d0.and K.d0).mono fun _ h => h.1.add h.2
  d1 := (J.d1.and K.d1).mono fun _ h => h.1.add h.2
  d2 := (J.d2.and K.d2).mono fun _ h => h.1.add h.2
  d3 := J.d3.add K.d3

def neg {f : ℝ → ℝ} (J : Jet f) : Jet (fun x => -f x) where
  c0 := -J.c0; c1 := -J.c1; c2 := -J.c2; c3 := -J.c3; c4 := -J.c4
  f1 := fun x => -J.f1 x; f2 := fun x => -J.f2 x; f3 := fun x => -J.f3 x
  h0 := by simp [J.h0]
  h1 := by simp [J.h1]
  h2 := by simp [J.h2]
  h3 := by simp [J.h3]
  d0 := J.d0.mono fun _ h => h.neg
  d1 := J.d1.mono fun _ h => h.neg
  d2 := J.d2.mono fun _ h => h.neg
  d3 := J.d3.neg

/-- Transfer to a function with the same values throughout a neighbourhood. -/
def congr {f g : ℝ → ℝ} (h : g =ᶠ[𝓝 0] f) (J : Jet f) : Jet g where
  c0 := J.c0; c1 := J.c1; c2 := J.c2; c3 := J.c3; c4 := J.c4
  f1 := J.f1; f2 := J.f2; f3 := J.f3
  h0 := h.self_of_nhds.trans J.h0; h1 := J.h1; h2 := J.h2; h3 := J.h3
  d0 := (J.d0.and h.eventually_nhds).mono fun _ hx => hx.1.congr_of_eventuallyEq hx.2
  d1 := J.d1; d2 := J.d2; d3 := J.d3

def sub {f g : ℝ → ℝ} (J : Jet f) (K : Jet g) : Jet (fun x => f x - g x) :=
  (J.add K.neg).congr (Eventually.of_forall fun _ => sub_eq_add_neg _ _)

def scale (k : ℝ) {f : ℝ → ℝ} (J : Jet f) : Jet (fun x => k*f x) where
  c0 := k*J.c0; c1 := k*J.c1; c2 := k*J.c2; c3 := k*J.c3; c4 := k*J.c4
  f1 := fun x => k*J.f1 x; f2 := fun x => k*J.f2 x; f3 := fun x => k*J.f3 x
  h0 := by simp [J.h0]
  h1 := by simp [J.h1]
  h2 := by simp [J.h2]
  h3 := by simp [J.h3]
  d0 := J.d0.mono fun _ hx => hx.const_mul k
  d1 := J.d1.mono fun _ hx => hx.const_mul k
  d2 := J.d2.mono fun _ hx => hx.const_mul k
  d3 := J.d3.const_mul k

def mul {f g : ℝ → ℝ} (J : Jet f) (K : Jet g) : Jet (fun x => f x * g x) where
  c0 := J.c0*K.c0
  c1 := J.c1*K.c0+J.c0*K.c1
  c2 := J.c2*K.c0+2*(J.c1*K.c1)+J.c0*K.c2
  c3 := J.c3*K.c0+3*(J.c2*K.c1)+3*(J.c1*K.c2)+J.c0*K.c3
  c4 := J.c4*K.c0+4*(J.c3*K.c1)+6*(J.c2*K.c2)+4*(J.c1*K.c3)+J.c0*K.c4
  f1 := fun x => J.f1 x*g x+f x*K.f1 x
  f2 := fun x => J.f2 x*g x+2*(J.f1 x*K.f1 x)+f x*K.f2 x
  f3 := fun x => J.f3 x*g x+3*(J.f2 x*K.f1 x)+3*(J.f1 x*K.f2 x)+f x*K.f3 x
  h0 := by simp [J.h0, K.h0]
  h1 := by simp [J.h0, K.h0, J.h1, K.h1]
  h2 := by simp [J.h0, K.h0, J.h1, K.h1, J.h2, K.h2]
  h3 := by simp [J.h0, K.h0, J.h1, K.h1, J.h2, K.h2, J.h3, K.h3]
  d0 := (J.d0.and K.d0).mono fun _ h => h.1.mul h.2
  d1 := by
    filter_upwards [J.d0,K.d0,J.d1,K.d1] with x hf hg hf1 hg1
    exact ((hf1.fun_mul hg).fun_add (hf.fun_mul hg1)).congr_deriv (by ring)
  d2 := by
    filter_upwards [J.d0,K.d0,J.d1,K.d1,J.d2,K.d2] with x hf hg hf1 hg1 hf2 hg2
    exact (((hf2.fun_mul hg).fun_add ((hf1.fun_mul hg1).const_mul 2)).fun_add
      (hf.fun_mul hg2)).congr_deriv (by ring)
  d3 := by
    have hf := J.d0.self_of_nhds
    have hg := K.d0.self_of_nhds
    have hf1 := J.d1.self_of_nhds
    have hg1 := K.d1.self_of_nhds
    have hf2 := J.d2.self_of_nhds
    have hg2 := K.d2.self_of_nhds
    exact ((((J.d3.fun_mul hg).fun_add ((hf2.fun_mul hg1).const_mul 3)).fun_add
      ((hf1.fun_mul hg2).const_mul 3)).fun_add (hf.fun_mul K.d3)).congr_deriv (by
        rw [J.h0,K.h0,J.h1,K.h1,J.h2,K.h2,J.h3,K.h3]
        ring)

private lemma quot {f g : ℝ → ℝ} {a b x : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (hn : g x ≠ 0) :
    HasDerivAt (fun y => f y/g y) ((a-b*(f x/g x))/g x) x :=
  (hf.fun_div hg hn).congr_deriv (by field_simp [hn] <;> ring)

/-- Derivative recurrences for the reciprocal, in unnormalised derivative coordinates. -/
def i0 (a : ℝ) : ℝ := a⁻¹
def i1 (a b : ℝ) : ℝ := -b*i0 a/a
def i2 (a b c : ℝ) : ℝ := -(2*b*i1 a b+c*i0 a)/a
def i3 (a b c d : ℝ) : ℝ := -(3*b*i2 a b c+3*c*i1 a b+d*i0 a)/a
def i4 (a b c d e : ℝ) : ℝ := -(4*b*i3 a b c d+6*c*i2 a b c+4*d*i1 a b+e*i0 a)/a

private lemma invD0 {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f a x) (hn : f x ≠ 0) :
    HasDerivAt (fun y => i0 (f y)) (i1 (f x) a) x :=
  (h.inv hn).congr_deriv (by unfold i1 i0; field_simp [hn] <;> ring)

private lemma invD1 {f g : ℝ → ℝ} {x c : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g c x) (hn : f x ≠ 0) :
    HasDerivAt (fun y => i1 (f y) (g y)) (i2 (f x) (g x) c) x := by
  unfold i1
  exact (quot (h1.fun_neg.fun_mul (invD0 h0 hn)) h0 hn).congr_deriv (by unfold i2 i1; ring)

private lemma invD2 {f g h : ℝ → ℝ} {x d : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g (h x) x) (h2 : HasDerivAt h d x)
    (hn : f x ≠ 0) :
    HasDerivAt (fun y => i2 (f y) (g y) (h y)) (i3 (f x) (g x) (h x) d) x := by
  unfold i2
  have hd0 := invD0 h0 hn
  have hd1 := invD1 h0 h1 hn
  have ht := (((h1.const_mul 2).fun_mul hd1).fun_add (h2.fun_mul hd0)).fun_neg
  refine (quot ht h0 hn).congr_deriv ?_
  change _ = i3 (f x) (g x) (h x) d
  simp only [i3, i2]
  ring

private lemma invD3 {f g h k : ℝ → ℝ} {x e : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g (h x) x)
    (h2 : HasDerivAt h (k x) x) (h3 : HasDerivAt k e x) (hn : f x ≠ 0) :
    HasDerivAt (fun y => i3 (f y) (g y) (h y) (k y))
      (i4 (f x) (g x) (h x) (k x) e) x := by
  unfold i3
  have hd0 := invD0 h0 hn
  have hd1 := invD1 h0 h1 hn
  have hd2 := invD2 h0 h1 h2 hn
  have ht := ((((h1.const_mul 3).fun_mul hd2).fun_add
    ((h2.const_mul 3).fun_mul hd1)).fun_add (h3.fun_mul hd0)).fun_neg
  refine (quot ht h0 hn).congr_deriv ?_
  change _ = i4 (f x) (g x) (h x) (k x) e
  simp only [i4, i3]
  ring

def inv {f : ℝ → ℝ} (J : Jet f) (hn : J.c0 ≠ 0) : Jet (fun x => (f x)⁻¹) where
  c0 := i0 J.c0; c1 := i1 J.c0 J.c1; c2 := i2 J.c0 J.c1 J.c2
  c3 := i3 J.c0 J.c1 J.c2 J.c3; c4 := i4 J.c0 J.c1 J.c2 J.c3 J.c4
  f1 := fun x => i1 (f x) (J.f1 x)
  f2 := fun x => i2 (f x) (J.f1 x) (J.f2 x)
  f3 := fun x => i3 (f x) (J.f1 x) (J.f2 x) (J.f3 x)
  h0 := by simp [i0, J.h0]
  h1 := by simp [J.h0, J.h1]
  h2 := by simp [J.h0, J.h1, J.h2]
  h3 := by simp [J.h0, J.h1, J.h2, J.h3]
  d0 := by
    have h := J.d0.self_of_nhds.continuousAt.eventually_ne (J.h0 ▸ hn)
    filter_upwards [J.d0,h] with x h0 hn
    exact invD0 h0 hn
  d1 := by
    have h := J.d0.self_of_nhds.continuousAt.eventually_ne (J.h0 ▸ hn)
    filter_upwards [J.d0,J.d1,h] with x h0 h1 hn
    exact invD1 h0 h1 hn
  d2 := by
    have h := J.d0.self_of_nhds.continuousAt.eventually_ne (J.h0 ▸ hn)
    filter_upwards [J.d0,J.d1,J.d2,h] with x h0 h1 h2 hn
    exact invD2 h0 h1 h2 hn
  d3 := by
    simpa only [J.h0,J.h1,J.h2,J.h3] using
      invD3 J.d0.self_of_nhds J.d1.self_of_nhds J.d2.self_of_nhds J.d3 (J.h0 ▸ hn)

/-- Square-root recurrence obtained by taking derivatives of the square. -/
def r0 (a : ℝ) : ℝ := Real.sqrt a
def r1 (a b : ℝ) : ℝ := b/(2*r0 a)
def r2 (a b c : ℝ) : ℝ := (c-2*(r1 a b)^2)/(2*r0 a)
def r3 (a b c d : ℝ) : ℝ := (d-6*r1 a b*r2 a b c)/(2*r0 a)
def r4 (a b c d e : ℝ) : ℝ := (e-8*r1 a b*r3 a b c d-6*(r2 a b c)^2)/(2*r0 a)

private lemma rootD0 {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f a x) (hp : 0 < f x) :
    HasDerivAt (fun y => r0 (f y)) (r1 (f x) a) x := h.sqrt hp.ne'

private lemma rootD1 {f g : ℝ → ℝ} {x c : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g c x) (hp : 0 < f x) :
    HasDerivAt (fun y => r1 (f y) (g y)) (r2 (f x) (g x) c) x := by
  unfold r1
  have hr : 0 < r0 (f x) := Real.sqrt_pos.2 hp
  exact (quot h1 ((rootD0 h0 hp).const_mul 2) (by positivity)).congr_deriv
    (by unfold r2 r1; ring)

private lemma rootD2 {f g h : ℝ → ℝ} {x d : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g (h x) x) (h2 : HasDerivAt h d x)
    (hp : 0 < f x) :
    HasDerivAt (fun y => r2 (f y) (g y) (h y)) (r3 (f x) (g x) (h x) d) x := by
  unfold r2
  have hr : 0 < r0 (f x) := Real.sqrt_pos.2 hp
  have ht := h2.fun_sub (((rootD1 h0 h1 hp).fun_pow 2).const_mul 2)
  exact (quot ht ((rootD0 h0 hp).const_mul 2) (by positivity)).congr_deriv
    (by unfold r3 r2; ring)

private lemma rootD3 {f g h k : ℝ → ℝ} {x e : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g (h x) x)
    (h2 : HasDerivAt h (k x) x) (h3 : HasDerivAt k e x) (hp : 0 < f x) :
    HasDerivAt (fun y => r3 (f y) (g y) (h y) (k y))
      (r4 (f x) (g x) (h x) (k x) e) x := by
  unfold r3
  have hr : 0 < r0 (f x) := Real.sqrt_pos.2 hp
  have ht := h3.fun_sub (((rootD1 h0 h1 hp).const_mul 6).fun_mul (rootD2 h0 h1 h2 hp))
  exact (quot ht ((rootD0 h0 hp).const_mul 2) (by positivity)).congr_deriv
    (by unfold r4 r3; ring)

def root {f : ℝ → ℝ} (J : Jet f) (hp : 0 < J.c0) : Jet (fun x => Real.sqrt (f x)) where
  c0 := r0 J.c0; c1 := r1 J.c0 J.c1; c2 := r2 J.c0 J.c1 J.c2
  c3 := r3 J.c0 J.c1 J.c2 J.c3; c4 := r4 J.c0 J.c1 J.c2 J.c3 J.c4
  f1 := fun x => r1 (f x) (J.f1 x)
  f2 := fun x => r2 (f x) (J.f1 x) (J.f2 x)
  f3 := fun x => r3 (f x) (J.f1 x) (J.f2 x) (J.f3 x)
  h0 := by simp [r0, J.h0]
  h1 := by simp [J.h0,J.h1]
  h2 := by simp [J.h0,J.h1,J.h2]
  h3 := by simp [J.h0,J.h1,J.h2,J.h3]
  d0 := by
    have h := J.d0.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (show f 0 ∈ Set.Ioi (0:ℝ) from J.h0 ▸ hp))
    filter_upwards [J.d0,h] with x h0 hp
    exact rootD0 h0 hp
  d1 := by
    have h := J.d0.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (show f 0 ∈ Set.Ioi (0:ℝ) from J.h0 ▸ hp))
    filter_upwards [J.d0,J.d1,h] with x h0 h1 hp
    exact rootD1 h0 h1 hp
  d2 := by
    have h := J.d0.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (show f 0 ∈ Set.Ioi (0:ℝ) from J.h0 ▸ hp))
    filter_upwards [J.d0,J.d1,J.d2,h] with x h0 h1 h2 hp
    exact rootD2 h0 h1 h2 hp
  d3 := by
    simpa only [J.h0,J.h1,J.h2,J.h3] using
      rootD3 J.d0.self_of_nhds J.d1.self_of_nhds J.d2.self_of_nhds J.d3 (J.h0 ▸ hp)

/-- Exponential recurrence from the first derivative identity. -/
def e0 (a : ℝ) : ℝ := Real.exp a
def e1 (a b : ℝ) : ℝ := b*e0 a
def e2 (a b c : ℝ) : ℝ := c*e0 a+b*e1 a b
def e3 (a b c d : ℝ) : ℝ := d*e0 a+2*c*e1 a b+b*e2 a b c
def e4 (a b c d e : ℝ) : ℝ := e*e0 a+3*d*e1 a b+3*c*e2 a b c+b*e3 a b c d

private lemma expD0 {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f a x) :
    HasDerivAt (fun y => e0 (f y)) (e1 (f x) a) x :=
  h.exp.congr_deriv (by unfold e1 e0; ring)

private lemma expD1 {f g : ℝ → ℝ} {x c : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g c x) :
    HasDerivAt (fun y => e1 (f y) (g y)) (e2 (f x) (g x) c) x :=
  h1.fun_mul (expD0 h0)

private lemma expD2 {f g h : ℝ → ℝ} {x d : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g (h x) x) (h2 : HasDerivAt h d x) :
    HasDerivAt (fun y => e2 (f y) (g y) (h y)) (e3 (f x) (g x) (h x) d) x :=
  ((h2.fun_mul (expD0 h0)).fun_add (h1.fun_mul (expD1 h0 h1))).congr_deriv
    (by unfold e3; ring)

private lemma expD3 {f g h k : ℝ → ℝ} {x e : ℝ}
    (h0 : HasDerivAt f (g x) x) (h1 : HasDerivAt g (h x) x)
    (h2 : HasDerivAt h (k x) x) (h3 : HasDerivAt k e x) :
    HasDerivAt (fun y => e3 (f y) (g y) (h y) (k y))
      (e4 (f x) (g x) (h x) (k x) e) x :=
  (((h3.fun_mul (expD0 h0)).fun_add ((h2.const_mul 2).fun_mul (expD1 h0 h1))).fun_add
    (h1.fun_mul (expD2 h0 h1 h2))).congr_deriv (by unfold e4; ring)

def exp {f : ℝ → ℝ} (J : Jet f) : Jet (fun x => Real.exp (f x)) where
  c0 := e0 J.c0; c1 := e1 J.c0 J.c1; c2 := e2 J.c0 J.c1 J.c2
  c3 := e3 J.c0 J.c1 J.c2 J.c3; c4 := e4 J.c0 J.c1 J.c2 J.c3 J.c4
  f1 := fun x => e1 (f x) (J.f1 x)
  f2 := fun x => e2 (f x) (J.f1 x) (J.f2 x)
  f3 := fun x => e3 (f x) (J.f1 x) (J.f2 x) (J.f3 x)
  h0 := by simp [e0,J.h0]
  h1 := by simp [J.h0,J.h1]
  h2 := by simp [J.h0,J.h1,J.h2]
  h3 := by simp [J.h0,J.h1,J.h2,J.h3]
  d0 := J.d0.mono fun _ h => expD0 h
  d1 := (J.d0.and J.d1).mono fun _ h => expD1 h.1 h.2
  d2 := by
    filter_upwards [J.d0,J.d1,J.d2] with _ h0 h1 h2
    exact expD2 h0 h1 h2
  d3 := by
    simpa only [J.h0,J.h1,J.h2,J.h3] using
      expD3 J.d0.self_of_nhds J.d1.self_of_nhds J.d2.self_of_nhds J.d3


end Jet

end
end Sphere.Work.M540
