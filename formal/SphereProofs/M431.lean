import SphereTasks.Part4
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology

noncomputable section

private def finiteNorm {ι : Type} [Fintype ι] (a : ℕ) (f : ι → ℝ) : ℝ :=
  (∑ i, (f i)^a)^((1:ℝ)/a)

private theorem finiteNorm_nonneg {ι : Type} [Fintype ι] (a : ℕ) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ finiteNorm a f := by
  apply Real.rpow_nonneg
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hf i) _

private theorem finiteNorm_mono {ι : Type} [Fintype ι] (a : ℕ) (ha : 0 < a) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : finiteNorm a f ≤ finiteNorm a g := by
  unfold finiteNorm
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hf i) _)
  · exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (hfg i) a
  · positivity

private theorem finiteNorm_triangle {ι : Type} [Fintype ι] (a : ℕ) (ha : 1 ≤ a) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    finiteNorm a (fun i => f i + g i) ≤ finiteNorm a f + finiteNorm a g := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := f) (g := g) ha'
    (fun i _ => hf i) (fun i _ => hg i)
  simpa [finiteNorm, Real.rpow_natCast] using h

private theorem finiteNorm_scale {ι : Type} [Fintype ι] (a : ℕ) (ha : 0 < a) (c : ℝ) (hc : 0 ≤ c) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : finiteNorm a (fun i => c*f i) = c*finiteNorm a f := by
  have has : (a:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  unfold finiteNorm
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.mul_rpow (pow_nonneg hc _) (Finset.sum_nonneg fun i _ => pow_nonneg (hf i) _)]
  rw [← Real.rpow_natCast c a, ← Real.rpow_mul hc]
  have h : (a:ℝ) * (1/(a:ℝ)) = 1 := by field_simp
  rw [h, Real.rpow_one]

private theorem finiteNorm_convex {ι : Type} [Fintype ι] (a : ℕ) (ha : 1 ≤ a)
    (D : Set ℝ) (hD : Convex ℝ D) (f : ι → ℝ → ℝ)
    (hn : ∀ i x, x ∈ D → 0 ≤ f i x) (hf : ∀ i, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x => finiteNorm a (fun i => f i x)) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy u v hu hv huv
  have hux (i : ι) : 0 ≤ u*f i x := mul_nonneg hu (hn i x hx)
  have hvy (i : ι) : 0 ≤ v*f i y := mul_nonneg hv (hn i y hy)
  have hxy : u • x + v • y ∈ D := hD hx hy hu hv huv
  have hi (i : ι) : f i (u*x+v*y) ≤ u*f i x + v*f i y := by
    simpa only [smul_eq_mul] using (hf i).2 hx hy hu hv huv
  calc
    finiteNorm a (fun i => f i (u • x + v • y)) ≤ finiteNorm a (fun i => u*f i x + v*f i y) :=
      finiteNorm_mono a (by omega) _ _ (fun i => hn i _ hxy) hi
    _ ≤ finiteNorm a (fun i => u*f i x) + finiteNorm a (fun i => v*f i y) :=
      finiteNorm_triangle a ha _ _ hux hvy
    _ = u • finiteNorm a (fun i => f i x) + v • finiteNorm a (fun i => f i y) := by
      rw [finiteNorm_scale a (by omega) u hu _ (fun i => hn i x hx),
        finiteNorm_scale a (by omega) v hv _ (fun i => hn i y hy)]
      simp only [smul_eq_mul]

private theorem power_perspective (p tx ty zx zy u v : ℝ) (hp : 1 ≤ p)
    (htx : 0 < tx) (hty : 0 < ty) (hzx : 0 ≤ zx) (hzy : 0 ≤ zy)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    (u*tx+v*ty)*((u*zx+v*zy)/(u*tx+v*ty))^p ≤
      u*(tx*(zx/tx)^p)+v*(ty*(zy/ty)^p) := by
  let T := u*tx+v*ty
  have ht : 0 < T := by
    dsimp [T]
    by_cases hu' : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' htx) (mul_nonneg hv hty.le)
    · have hv' : 0 < v := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu htx.le) (mul_pos hv' hty)
  let U := u*tx/T
  let V := v*ty/T
  have hU : 0 ≤ U := div_nonneg (mul_nonneg hu htx.le) ht.le
  have hV : 0 ≤ V := div_nonneg (mul_nonneg hv hty.le) ht.le
  have huv' : U+V=1 := by
    dsimp [U,V]
    rw [← add_div]
    change T/T = 1
    exact div_self (ne_of_gt ht)
  have hzx' : 0 ≤ zx/tx := div_nonneg hzx htx.le
  have hzy' : 0 ≤ zy/ty := div_nonneg hzy hty.le
  have hcv := (convexOn_rpow hp).2 (show zx/tx ∈ Set.Ici 0 from hzx')
      (show zy/ty ∈ Set.Ici 0 from hzy') hU hV huv'
  simp only [smul_eq_mul] at hcv
  have harg : U*(zx/tx)+V*(zy/ty) = (u*zx+v*zy)/T := by dsimp [U,V]; field_simp [ne_of_gt ht, ne_of_gt htx, ne_of_gt hty]
  rw [harg] at hcv
  have hmul := mul_le_mul_of_nonneg_left hcv ht.le
  have heq : T*(U*(zx/tx)^p+V*(zy/ty)^p) = u*(tx*(zx/tx)^p)+v*(ty*(zy/ty)^p) := by
    dsimp [U,V]
    field_simp [ne_of_gt ht]
  rw [heq] at hmul
  exact hmul

private theorem exp_perspective (z x y u v : ℝ) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    (u*x+v*y)*z^(1/(u*x+v*y)) ≤ u*(x*z^(1/x))+v*(y*z^(1/y)) := by
  let T := u*x+v*y
  have ht : 0 < T := by
    dsimp [T]
    by_cases hu' : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)
    · have hv' : 0 < v := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos hv' hy)
  let U := u*x/T
  let V := v*y/T
  have hU : 0 ≤ U := div_nonneg (mul_nonneg hu hx.le) ht.le
  have hV : 0 ≤ V := div_nonneg (mul_nonneg hv hy.le) ht.le
  have huv' : U+V=1 := by
    dsimp [U,V]
    rw [← add_div]
    change T/T=1
    exact div_self (ne_of_gt ht)
  have he := convexOn_exp.2 (Set.mem_univ (Real.log z / x)) (Set.mem_univ (Real.log z / y)) hU hV huv'
  simp only [smul_eq_mul] at he
  have harg : U*(Real.log z/x)+V*(Real.log z/y) = Real.log z/T := by
    dsimp [U,V]
    field_simp [ne_of_gt ht, ne_of_gt hx, ne_of_gt hy]
    rw [huv]
    ring
  rw [harg] at he
  have hmul := mul_le_mul_of_nonneg_left he ht.le
  have hres : T*(U*Real.exp (Real.log z/x)+V*Real.exp (Real.log z/y)) =
      u*(x*Real.exp (Real.log z/x))+v*(y*Real.exp (Real.log z/y)) := by
    dsimp [U,V]
    field_simp [ne_of_gt ht]
  rw [hres] at hmul
  simpa [T, Real.rpow_def_of_pos hz, div_eq_mul_inv] using hmul

private def expPersp (z r : ℝ) : ℝ := if r=0 then 0 else r*z^(1/r)

private theorem expPersp_zero_edge (z y v : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hv1 : v ≤ 1) : expPersp z (v*y) ≤ v*expPersp z y := by
  by_cases hv0 : v = 0
  · simp [hv0, expPersp]
  by_cases hy0 : y = 0
  · simp [hy0, expPersp]
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hprod : 0 < v*y := mul_pos hvp hyp
  have hle : v*y ≤ y := by nlinarith
  have hexp : 1/y ≤ 1/(v*y) := one_div_le_one_div_of_le hprod hle
  have hpow := Real.rpow_le_rpow_of_exponent_ge hz hz1 hexp
  simp only [expPersp, if_neg (ne_of_gt hprod), if_neg hy0]
  nlinarith [mul_le_mul_of_nonneg_left hpow hprod.le]

private theorem expPersp_convex (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (expPersp z) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hu1 : u ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  by_cases hx0 : x = 0
  · subst x
    simpa [expPersp, smul_eq_mul] using expPersp_zero_edge z y v hz hz1 hy.1 hv hv1
  by_cases hy0 : y = 0
  · subst y
    simpa [expPersp, smul_eq_mul] using expPersp_zero_edge z x u hz hz1 hx.1 hu hu1
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hyp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have ht : 0 < u*x+v*y := by
    by_cases hu' : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hxp) (mul_nonneg hv hyp.le)
    · have hv' : 0 < v := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu hxp.le) (mul_pos hv' hyp)
  simpa [expPersp, smul_eq_mul, hx0, hy0, ne_of_gt ht] using exp_perspective z x y u v hz hxp hyp hu hv huv

private abbrev EdgeTypes := Fin 8 ⊕ (Fin 4 ⊕ (Fin 8 ⊕ Fin 8))

private def base (i : EdgeTypes) (x : ℝ) : ℝ :=
  match i with
  | .inl _ => 1+x
  | .inr (.inl _) => 2*x
  | .inr (.inr (.inl _)) => (1-x)*(1+1/Real.sqrt 2)
  | .inr (.inr (.inr _)) => (1-x)*(1-1/Real.sqrt 2)

private theorem base_affine (i : EdgeTypes) (x y u v : ℝ) (h : u+v=1) :
    base i (u*x+v*y) = u*base i x + v*base i y := by
  have hv : v = 1-u := by linarith
  subst v
  rcases i with i | (i | (i | i)) <;> simp only [base] <;> ring

private theorem base_bounds (i : EdgeTypes) (x : ℝ) (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) :
    0 < base i x ∧ base i x ≤ 1+x := by
  obtain ⟨hx0,hx1⟩ := hx
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (7:ℝ)/5 < Real.sqrt 2 := by nlinarith
  have hi : 0 < 1/Real.sqrt 2 := by positivity
  have hi1 : 1/Real.sqrt 2 < 1 := (div_lt_one hp).2 (by linarith)
  have hi2 : 1/Real.sqrt 2 ≤ (5:ℝ)/7 := by rw [div_le_iff₀ hp]; nlinarith
  rcases i with i | (i | (i | i)) <;> simp only [base]
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor
    · exact mul_pos (by linarith) (by linarith)
    · have hh := mul_nonneg (by linarith : 1-x ≥ 0) (by linarith : (5:ℝ)/7 - 1/Real.sqrt 2 ≥ 0)
      nlinarith
  · constructor
    · exact mul_pos (by linarith) (by linarith)
    · have hh := mul_nonneg (by linarith : 1-x ≥ 0) hi.le
      nlinarith

private theorem base_sum (x p : ℝ) :
    (∑ i : EdgeTypes, (base i x / (1+x))^p) = squareEnergy (fun t => ((1+t)/(1+x))^p) x := by
  simp only [Fintype.sum_sum_type, base, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  unfold squareEnergy
  have h1 : 1+(2*x-1) = 2*x := by ring
  have h2 : 1+(-x+(1-x)/Real.sqrt 2) = (1-x)*(1+1/Real.sqrt 2) := by ring
  have h3 : 1+(-x-(1-x)/Real.sqrt 2) = (1-x)*(1-1/Real.sqrt 2) := by ring
  dsimp only
  rw [h1,h2,h3]
  ring

private theorem norm_power (a : ℕ) (x r : ℝ) (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) :
    finiteNorm a (fun i : EdgeTypes => (base i x / (1+x))^(1/r)) =
      (squareEnergy (fun t => ((1+t)/(1+x))^((a:ℝ)/r)) x)^((1:ℝ)/a) := by
  have hxp : 0 < 1+x := by linarith [hx.1]
  have hs : (∑ i : EdgeTypes, ((base i x / (1+x))^(1/r))^a) =
      ∑ i : EdgeTypes, (base i x / (1+x))^((a:ℝ)/r) := by
    apply Finset.sum_congr rfl
    intro i _
    have hz : 0 ≤ base i x / (1+x) := div_nonneg (base_bounds i x hx).1.le hxp.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    congr 1
    ring
  unfold finiteNorm
  rw [hs, base_sum]

private def componentV (r : ℝ) (i : EdgeTypes) (x : ℝ) : ℝ :=
  r*((1+x)*(base i x/(1+x))^(1/r))

private theorem componentV_nonneg (r : ℝ) (hr : 0 ≤ r) (i : EdgeTypes) (x : ℝ)
    (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) : 0 ≤ componentV r i x := by
  unfold componentV
  have hxp : 0 ≤ 1+x := by linarith [hx.1]
  exact mul_nonneg hr (mul_nonneg hxp (Real.rpow_nonneg (div_nonneg (base_bounds i x hx).1.le hxp) _))

private theorem componentV_convex (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (i : EdgeTypes) :
    ConvexOn ℝ (Set.Icc (0.265:ℝ) (1/3)) (componentV r i) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have htx : 0 < 1+x := by linarith [hx.1]
  have hty : 0 < 1+y := by linarith [hy.1]
  have hp : 1 ≤ 1/r := (one_le_div₀ hr).2 hr1
  have hh := power_perspective (1/r) (1+x) (1+y) (base i x) (base i y) u v hp htx hty
    (base_bounds i x hx).1.le (base_bounds i y hy).1.le hu hv huv
  have hlin : 1+(u*x+v*y) = u*(1+x)+v*(1+y) := by nlinarith
  have hb := base_affine i x y u v huv
  have hmul := mul_le_mul_of_nonneg_left hh hr.le
  simp only [smul_eq_mul, componentV, hlin, hb]
  nlinarith

private theorem support_as_norm (a : ℕ) (ha : 0 < a) (S β x r : ℝ)
    (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) (hr : 0 < r) :
    supportPower a S β x r = S*(x-r*(1+x)) + β*finiteNorm a (fun i => componentV r i x) := by
  have hxp : 0 ≤ 1+x := by linarith [hx.1]
  have hrat (i : EdgeTypes) : 0 ≤ (base i x / (1+x))^(1/r) :=
    Real.rpow_nonneg (div_nonneg (base_bounds i x hx).1.le hxp) _
  have hn := finiteNorm_scale a ha (r*(1+x)) (mul_nonneg hr.le hxp)
    (fun i : EdgeTypes => (base i x/(1+x))^(1/r)) hrat
  rw [norm_power a x r hx] at hn
  unfold supportPower
  rw [if_neg (ne_of_gt hr)]
  dsimp only
  change S*(x-r*(1+x))+β*r*(1+x)*_ = _
  have hfun : (fun i : EdgeTypes => componentV r i x) =
      (fun i : EdgeTypes => (r*(1+x))*((base i x/(1+x))^(1/r))) := by
    funext i; unfold componentV; ring
  rw [hfun, hn]
  ring

private theorem supportV_convex (a : ℕ) (ha : 1 < a) (S β r : ℝ) (hβ : 0 ≤ β)
    (hr : r ∈ Set.Icc (0:ℝ) 1) : ConvexOn ℝ (Set.Icc (0.265:ℝ) (1/3)) (fun x => supportPower a S β x r) := by
  by_cases hr0 : r = 0
  · subst r
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    simp only [supportPower, if_true, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hn := finiteNorm_convex a (by omega) (Set.Icc (0.265:ℝ) (1/3)) (convex_Icc _ _)
    (fun i x => componentV r i x)
    (fun i x hx => componentV_nonneg r hrp.le i x hx)
    (fun i => componentV_convex r hrp hr.2 i)
  have haff : ConvexOn ℝ (Set.Icc (0.265:ℝ) (1/3)) (fun x => S*(x-r*(1+x))) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    have hv' : v = 1-u := by linarith
    rw [hv']
    ring_nf
    exact le_rfl
  have htotal := haff.add (hn.smul hβ)
  refine ⟨htotal.1, ?_⟩
  intro x hx y hy u v hu hv huv
  have hc := htotal.2 hx hy hu hv huv
  have hxy : u*x+v*y ∈ Set.Icc (0.265:ℝ) (1/3) := (convex_Icc _ _) hx hy hu hv huv
  simpa only [Pi.add_apply, smul_eq_mul, ← support_as_norm a (by omega) S β _ r hxy hrp,
    ← support_as_norm a (by omega) S β x r hx hrp,
    ← support_as_norm a (by omega) S β y r hy hrp] using hc

private def componentR (x : ℝ) (i : EdgeTypes) (r : ℝ) : ℝ :=
  (1+x)*expPersp (base i x/(1+x)) r

private theorem componentR_convex (x : ℝ) (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) (i : EdgeTypes) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (componentR x i) := by
  have hxp : 0 < 1+x := by linarith [hx.1]
  have hz : 0 < base i x/(1+x) := div_pos (base_bounds i x hx).1 hxp
  have hz1 : base i x/(1+x) ≤ 1 := (div_le_one hxp).2 (base_bounds i x hx).2
  have h := (expPersp_convex (base i x/(1+x)) hz hz1).smul hxp.le
  refine ⟨h.1, ?_⟩
  intro r hr s hs u v hu hv huv
  simpa only [componentR, smul_eq_mul] using h.2 hr hs hu hv huv

private theorem componentR_nonneg (x : ℝ) (hx : x ∈ Set.Icc (0.265:ℝ) (1/3))
    (i : EdgeTypes) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 ≤ componentR x i r := by
  have hxp : 0 ≤ 1+x := by linarith [hx.1]
  have hz : 0 ≤ base i x/(1+x) := div_nonneg (base_bounds i x hx).1.le hxp
  unfold componentR expPersp
  split_ifs
  · simp
  · exact mul_nonneg hxp (mul_nonneg hr.1 (Real.rpow_nonneg hz _))

private theorem supportR_as_norm (a : ℕ) (ha : 0 < a) (S β x r : ℝ)
    (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    supportPower a S β x r = S*(x-r*(1+x)) + β*finiteNorm a (fun i => componentR x i r) := by
  by_cases hr0 : r=0
  · subst r
    have hn : finiteNorm a (fun i : EdgeTypes => componentR x i 0) = 0 := by
      have ha0 : (1:ℝ)/(a:ℝ) ≠ 0 := by positivity
      simp [finiteNorm, componentR, expPersp, Nat.ne_of_gt ha, Real.zero_rpow ha0]
    simp [supportPower, hn]
  · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rw [support_as_norm a ha S β x r hx hrp]
    congr 2
    apply congrArg (finiteNorm a)
    funext i
    simp only [componentR, componentV, expPersp, if_neg hr0]
    ring

private theorem supportR_convex (a : ℕ) (ha : 1 < a) (S β x : ℝ) (hβ : 0 ≤ β)
    (hx : x ∈ Set.Icc (0.265:ℝ) (1/3)) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (supportPower a S β x) := by
  have hn := finiteNorm_convex a (by omega) (Set.Icc (0:ℝ) 1) (convex_Icc _ _)
    (fun i r => componentR x i r)
    (fun i r hr => componentR_nonneg x hx i r hr)
    (fun i => componentR_convex x hx i)
  have haff : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun r => S*(x-r*(1+x))) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro r hr s hs u v hu hv huv
    simp only [smul_eq_mul]
    have hv' : v = 1-u := by linarith
    rw [hv']
    ring_nf
    exact le_rfl
  have htotal := haff.add (hn.smul hβ)
  refine ⟨htotal.1, ?_⟩
  intro r hr s hs u v hu hv huv
  have hc := htotal.2 hr hs hu hv huv
  have hrs : u*r+v*s ∈ Set.Icc (0:ℝ) 1 := (convex_Icc _ _) hr hs hu hv huv
  simpa only [Pi.add_apply, smul_eq_mul, ← supportR_as_norm a (by omega) S β x _ hx hrs,
    ← supportR_as_norm a (by omega) S β x r hx hr,
    ← supportR_as_norm a (by omega) S β x s hx hs] using hc

theorem verifiedM431 (hM405 : M405) : M431 := by
  intro a S β ha hβ
  exact ⟨fun r hr => supportV_convex a ha S β r hβ hr,
    fun v hv => supportR_convex a ha S β v hβ hv⟩
end
end Sphere.Proofs
