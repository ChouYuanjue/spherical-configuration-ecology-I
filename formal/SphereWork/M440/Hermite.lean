import SphereTasks.Part4
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section

namespace Sphere.Proofs.M440Work
open Sphere.Tasks

private lemma rolle_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ z, HasDerivAt f (f' z) z) (ha : f a = 0) (hb : f b = 0) :
    ∃ z, a < z ∧ z < b ∧ f' z = 0 := by
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_zero hab
    (show Continuous f from continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    (ha.trans hb.symm) (fun x _ => hf x)
  exact ⟨z,hz.1,hz.2,hd⟩

private lemma four_zeros_of_hermite
    {g g' : ℝ → ℝ} {a b t : ℝ} (hab : a < b) (hta : t ≠ a) (htb : t ≠ b)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (ha : g a = 0) (hb : g b = 0) (ht : g t = 0)
    (hda : g' a = 0) (hdb : g' b = 0) :
    ∃ x₀ x₁ x₂ x₃, min a t ≤ x₀ ∧ x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      g' x₀ = 0 ∧ g' x₁ = 0 ∧ g' x₂ = 0 ∧ g' x₃ = 0 := by
  rcases lt_or_gt_of_ne hta with hta | hat
  · obtain ⟨p,hp,hpa,hzp⟩ := rolle_zero hta hg ht ha
    obtain ⟨q,haq,hqb,hzq⟩ := rolle_zero hab hg ha hb
    exact ⟨p,a,q,b,(min_le_right _ _).trans hp.le,hpa,haq,hqb,hzp,hda,hzq,hdb⟩
  · rcases lt_or_gt_of_ne htb with htb | hbt
    · obtain ⟨p,hap,hpt,hzp⟩ := rolle_zero hat hg ha ht
      obtain ⟨q,htq,hqb,hzq⟩ := rolle_zero htb hg ht hb
      exact ⟨a,p,q,b,min_le_left _ _,hap,hpt.trans htq,hqb,hda,hzp,hzq,hdb⟩
    · obtain ⟨p,hap,hpb,hzp⟩ := rolle_zero hab hg ha hb
      obtain ⟨q,hbq,hqt,hzq⟩ := rolle_zero hbt hg hb ht
      exact ⟨a,p,b,q,min_le_left _ _,hap,hpb,hbq,hda,hzp,hdb,hzq⟩

private lemma pos_interval_fourth
    {g0 g1 g2 g3 g4 : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (hta : t ≠ a) (htb : t ≠ b)
    (h01 : ∀ x, HasDerivAt g0 (g1 x) x) (h12 : ∀ x, HasDerivAt g1 (g2 x) x)
    (h23 : ∀ x, HasDerivAt g2 (g3 x) x) (h34 : ∀ x, HasDerivAt g3 (g4 x) x)
    (ha : g0 a = 0) (hb : g0 b = 0) (ht : g0 t = 0)
    (hda : g1 a = 0) (hdb : g1 b = 0) :
    ∃ z, min a t ≤ z ∧ g4 z = 0 := by
  obtain ⟨a0,a1,a2,a3,ha0,h01',h12',h23',hz0,hz1,hz2,hz3⟩ :=
    four_zeros_of_hermite hab hta htb h01 ha hb ht hda hdb
  obtain ⟨b0,hb0,hb01,hzb0⟩ := rolle_zero h01' h12 hz0 hz1
  obtain ⟨b1,hb1,hb12,hzb1⟩ := rolle_zero h12' h12 hz1 hz2
  obtain ⟨b2,hb2,hb23,hzb2⟩ := rolle_zero h23' h12 hz2 hz3
  obtain ⟨c0,hc0,hc01,hzc0⟩ := rolle_zero (hb01.trans hb1) h23 hzb0 hzb1
  obtain ⟨c1,hc1,hc12,hzc1⟩ := rolle_zero (hb12.trans hb2) h23 hzb1 hzb2
  obtain ⟨z,hz,hzc,hzg⟩ := rolle_zero (hc01.trans hc1) h34 hzc0 hzc1
  exact ⟨z, ha0.trans (hb0.trans (hc0.trans hz)).le, hzg⟩

private lemma hermite_nonneg {f0 f1 f2 f3 f4 : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (ha : -1 ≤ a) (ht : -1 ≤ t)
    (h01 : ∀ x, HasDerivAt f0 (f1 x) x) (h12 : ∀ x, HasDerivAt f1 (f2 x) x)
    (h23 : ∀ x, HasDerivAt f2 (f3 x) x) (h34 : ∀ x, HasDerivAt f3 (f4 x) x)
    (h4 : ∀ x, -1 ≤ x → 0 ≤ f4 x) : 0 ≤ f0 t - cubicAt f0 a b t := by
  let d := b - a
  let c := (f0 b - f0 a - d * f1 a) / d^2
  let e := (f1 b - f1 a - 2*d*c) / d^2
  let C0 (x : ℝ) := f0 a+(x-a)*f1 a+(x-a)^2*(c+e*(x-b))
  let C1 (x : ℝ) := f1 a + 2*(x-a)*(c+e*(x-b)) + (x-a)^2*e
  let C2 (x : ℝ) := 2*(c+e*(x-b)) + 4*(x-a)*e
  let C3 (_x : ℝ) := 6*e
  have hcubic (x : ℝ) : cubicAt f0 a b x = C0 x := by
    simp only [cubicAt, C0, c, e, d, (h01 a).deriv, (h01 b).deriv]
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hc : c*d^2 = f0 b - f0 a - d*f1 a := by
    exact div_mul_cancel₀ _ (pow_ne_zero _ hd)
  have he : e*d^2 = f1 b - f1 a - 2*d*c := by
    exact div_mul_cancel₀ _ (pow_ne_zero _ hd)
  have hCa : C0 a = f0 a := by simp [C0]
  have hC'a : C1 a = f1 a := by simp [C1]
  have hCb : C0 b = f0 b := by
    simp only [C0, sub_self, mul_zero, add_zero]
    change f0 a+d*f1 a+d^2*c = f0 b
    linarith only [hc, mul_comm (d^2) c]
  have hC'b : C1 b = f1 b := by
    simp only [C1, sub_self, mul_zero, add_zero]
    change f1 a+2*d*c+d^2*e = f1 b
    linarith only [he, mul_comm (d^2) e]
  rw [hcubic]
  by_cases hta : t = a
  · rw [hta, hCa, sub_self]
  by_cases htb : t = b
  · rw [htb, hCb, sub_self]
  let Q0 (x : ℝ) := (x-a)^2*(x-b)^2
  let Q1 (x : ℝ) := 2*(x-a)*(x-b)^2 + 2*(x-a)^2*(x-b)
  let Q2 (x : ℝ) := 2*(x-b)^2 + 8*(x-a)*(x-b) + 2*(x-a)^2
  let Q3 (x : ℝ) := 12*(x-b)+12*(x-a)
  have hqt : 0 < Q0 t := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hta))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr htb))
  let M := (f0 t - C0 t) / Q0 t
  have hM : M * Q0 t = f0 t - C0 t :=
    div_mul_cancel₀ _ hqt.ne'
  have lin (x p : ℝ) : HasDerivAt (fun y : ℝ => y-p) 1 x :=
    (hasDerivAt_id' x).sub_const p
  have poly (x p : ℝ) : HasDerivAt (fun y : ℝ => (y-p)^2) (2*(x-p)) x := by
    convert HasDerivAt.pow (lin x p) 2 using 1
    ring
  have hc01 (x : ℝ) : HasDerivAt C0 (C1 x) x := by
    convert ((hasDerivAt_const x (f0 a)).add ((lin x a).mul_const (f1 a))).add
      ((poly x a).mul (((lin x b).const_mul e).const_add c)) using 1
    ring
  have hc12 (x : ℝ) : HasDerivAt C1 (C2 x) x := by
    convert (((((lin x a).const_mul 2).mul (((lin x b).const_mul e).const_add c)).const_add
      (f1 a)).add ((poly x a).mul_const e)) using 1
    ring
  have hc23 (x : ℝ) : HasDerivAt C2 (C3 x) x := by
    convert ((((lin x b).const_mul e).const_add c).const_mul 2).add
      (((lin x a).const_mul 4).mul_const e) using 1
    ring
  have hq01 (x : ℝ) : HasDerivAt Q0 (Q1 x) x := by
    convert (poly x a).mul (poly x b) using 1
    ring
  have hq12 (x : ℝ) : HasDerivAt Q1 (Q2 x) x := by
    convert (((lin x a).const_mul 2).mul (poly x b)).add
      (((poly x a).const_mul 2).mul (lin x b)) using 1
    ring
  have hq23 (x : ℝ) : HasDerivAt Q2 (Q3 x) x := by
    convert (((poly x b).const_mul 2).add (((lin x a).const_mul 8).mul (lin x b))).add
      ((poly x a).const_mul 2) using 1
    ring
  have hq34 (x : ℝ) : HasDerivAt Q3 24 x := by
    convert ((lin x b).const_mul 12).add ((lin x a).const_mul 12) using 1
    ring
  let g0 (x : ℝ) := f0 x - C0 x - M * Q0 x
  let g1 (x : ℝ) := f1 x - C1 x - M * Q1 x
  let g2 (x : ℝ) := f2 x - C2 x - M * Q2 x
  let g3 (x : ℝ) := f3 x - C3 x - M * Q3 x
  let g4 (x : ℝ) := f4 x - M * 24
  have hg01 (x : ℝ) : HasDerivAt g0 (g1 x) x := ((h01 x).sub (hc01 x)).sub ((hq01 x).const_mul M)
  have hg12 (x : ℝ) : HasDerivAt g1 (g2 x) x := ((h12 x).sub (hc12 x)).sub ((hq12 x).const_mul M)
  have hg23 (x : ℝ) : HasDerivAt g2 (g3 x) x := ((h23 x).sub (hc23 x)).sub ((hq23 x).const_mul M)
  have hg34 (x : ℝ) : HasDerivAt g3 (g4 x) x := by
    convert ((h34 x).sub (hasDerivAt_const x (6*e))).sub ((hq34 x).const_mul M) using 1
    simp [g4]
  obtain ⟨z,hz,hzero⟩ := pos_interval_fourth hab hta htb hg01 hg12 hg23 hg34
    (by simp [g0,hCa,Q0]) (by simp [g0,hCb,Q0]) (by simp [g0,hM])
    (by simp [g1,hC'a,Q1]) (by simp [g1,hC'b,Q1])
  have hpos := h4 z ((le_min ha ht).trans hz)
  dsimp [g4] at hzero
  have hMp : 0 ≤ M := by linarith
  rw [← hM]
  exact mul_nonneg hMp hqt.le

lemma rem_nonneg (n : ℕ) (s a b t : ℝ) (hn : 4 ≤ n) (hs : 0 ≤ s)
    (ha : -1 ≤ a) (hab : a < b) (ht : -1 ≤ t) : 0 ≤ remPower n s a b t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let p (x : ℝ) := s*(1+x)
  have dp (x : ℝ) : HasDerivAt p s x := by
    simpa [p] using ((hasDerivAt_id' x).const_add 1).const_mul s
  have dPow (j : ℕ) (x : ℝ) : HasDerivAt (fun y => (p y)^(j+1))
      (((j+1 : ℕ) : ℝ) * (p x)^j * s) x := by
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using HasDerivAt.fun_pow (dp x) (j+1)
  have hm : 4+m = m+4 := by omega
  rw [hm]
  unfold remPower
  apply hermite_nonneg (f1 := fun x => ((m+4 : ℕ) : ℝ)*s*(p x)^(m+3))
    (f2 := fun x => ((m+4 : ℕ) : ℝ)*s*((m+3 : ℕ) : ℝ)*s*(p x)^(m+2))
    (f3 := fun x => ((m+4 : ℕ) : ℝ)*s*((m+3 : ℕ) : ℝ)*s*((m+2 : ℕ) : ℝ)*s*(p x)^(m+1))
    (f4 := fun x => ((m+4 : ℕ) : ℝ)*s*((m+3 : ℕ) : ℝ)*s*((m+2 : ℕ) : ℝ)*s*((m+1 : ℕ) : ℝ)*s*(p x)^m)
    hab ha ht
  · intro x
    convert dPow (m+3) x using 1
    ring
  · intro x
    convert (dPow (m+2) x).const_mul (((m+4 : ℕ) : ℝ)*s) using 1
    ring
  · intro x
    convert (dPow (m+1) x).const_mul (((m+4 : ℕ) : ℝ)*s*((m+3 : ℕ) : ℝ)*s) using 1
    ring
  · intro x
    convert (dPow m x).const_mul
      (((m+4 : ℕ) : ℝ)*s*((m+3 : ℕ) : ℝ)*s*((m+2 : ℕ) : ℝ)*s) using 1
    ring
  · intro x hx
    have hp : 0 ≤ p x := mul_nonneg hs (by linarith)
    positivity

end Sphere.Proofs.M440Work
