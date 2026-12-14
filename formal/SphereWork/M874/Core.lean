import SphereTasks.Part8C
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Sphere.Work.M874

open scoped Matrix
open Sphere.Tasks

/-! ## 1. Exact Q(sqrt 1729) arithmetic and dual numbers -/

abbrev KVal := ℚ × ℚ

noncomputable def KVal.eval (x : KVal) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * √1729

def KVal.ofRat (r : ℚ) : KVal := (r, 0)
def KVal.neg (x : KVal) : KVal := (-x.1, -x.2)
def KVal.add (x y : KVal) : KVal := (x.1 + y.1, x.2 + y.2)
def KVal.sub (x y : KVal) : KVal := (x.1 - y.1, x.2 - y.2)
def KVal.mul (x y : KVal) : KVal := (x.1 * y.1 + 1729 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def KVal.smulQ (r : ℚ) (x : KVal) : KVal := (r * x.1, r * x.2)
def KVal.pow : KVal → ℕ → KVal
  | _, 0 => KVal.ofRat 1
  | x, n + 1 => KVal.mul (KVal.pow x n) x

def KVal.isNonneg (x : KVal) : Bool :=
  (decide (0 ≤ x.2) && decide (0 ≤ x.1 + 41 * x.2)) ||
  (decide (x.2 < 0) && decide (0 ≤ x.1 + 42 * x.2))

def KVal.isPos (x : KVal) : Bool :=
  (decide (0 ≤ x.2) && decide (0 < x.1 + 41 * x.2)) ||
  (decide (x.2 < 0) && decide (0 < x.1 + 42 * x.2))

lemma h1729_sq : √(1729 : ℝ) ^ 2 = 1729 := Real.sq_sqrt (by norm_num)
lemma h1729_gt41 : (41 : ℝ) < √1729 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma h1729_lt42 : √1729 < (42 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

@[simp] lemma KVal.eval_zero : KVal.eval (0, 0) = 0 := by simp [KVal.eval]
@[simp] lemma KVal.eval_ofRat (r : ℚ) : (KVal.ofRat r).eval = (r : ℝ) := by simp [KVal.eval, KVal.ofRat]
@[simp] lemma KVal.eval_neg (x : KVal) : x.neg.eval = -x.eval := by simp [KVal.eval, KVal.neg]; ring
@[simp] lemma KVal.eval_add (x y : KVal) : (x.add y).eval = x.eval + y.eval := by simp [KVal.eval, KVal.add]; ring
@[simp] lemma KVal.eval_sub (x y : KVal) : (x.sub y).eval = x.eval - y.eval := by simp [KVal.eval, KVal.sub]; ring
@[simp] lemma KVal.eval_smulQ (r : ℚ) (x : KVal) : (x.smulQ r).eval = (r : ℝ) * x.eval := by
  simp [KVal.eval, KVal.smulQ]; ring
@[simp] lemma KVal.eval_mul (x y : KVal) : (x.mul y).eval = x.eval * y.eval := by
  simp only [KVal.eval, KVal.mul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  calc ((x.1 : ℝ) * y.1 + 1729 * x.2 * y.2) + (x.1 * y.2 + x.2 * y.1) * √1729
      = ((x.1 : ℝ) * y.1 + x.2 * y.2 * √1729 ^ 2) + (x.1 * y.2 + x.2 * y.1) * √1729 := by rw [h1729_sq]; ring
    _ = ((x.1 : ℝ) + x.2 * √1729) * (y.1 + y.2 * √1729) := by ring
@[simp] lemma KVal.eval_pow (x : KVal) (n : ℕ) : (x.pow n).eval = x.eval ^ n := by
  induction n with
  | zero => simp [KVal.pow]
  | succ n ih => simp [KVal.pow, pow_succ, ih]

lemma KVal.eval_nonneg_of_isNonneg {x : KVal} (h : x.isNonneg = true) : 0 ≤ x.eval := by
  unfold KVal.isNonneg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h2, h1⟩ | ⟨h2, h1⟩
  · have h2R : (0 : ℝ) ≤ x.2 := by exact_mod_cast h2
    have h1R : (0 : ℝ) ≤ x.1 + 41 * x.2 := by exact_mod_cast h1
    unfold KVal.eval; nlinarith [h1729_gt41]
  · have h2R : (x.2 : ℝ) < 0 := by exact_mod_cast h2
    have h1R : (0 : ℝ) ≤ x.1 + 42 * x.2 := by exact_mod_cast h1
    unfold KVal.eval; nlinarith [h1729_lt42]

lemma KVal.eval_pos_of_isPos {x : KVal} (h : x.isPos = true) : 0 < x.eval := by
  unfold KVal.isPos at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h2, h1⟩ | ⟨h2, h1⟩
  · have h2R : (0 : ℝ) ≤ x.2 := by exact_mod_cast h2
    have h1R : (0 : ℝ) < x.1 + 41 * x.2 := by exact_mod_cast h1
    unfold KVal.eval; nlinarith [h1729_gt41]
  · have h2R : (x.2 : ℝ) < 0 := by exact_mod_cast h2
    have h1R : (0 : ℝ) < x.1 + 42 * x.2 := by exact_mod_cast h1
    unfold KVal.eval; nlinarith [h1729_lt42]

abbrev DK := KVal × KVal

def DK.ofK (x : KVal) : DK := (x, (0, 0))
def DK.ofRat (r : ℚ) : DK := DK.ofK (KVal.ofRat r)
def DK.add (x y : DK) : DK := (x.1.add y.1, x.2.add y.2)
def DK.sub (x y : DK) : DK := (x.1.sub y.1, x.2.sub y.2)
def DK.smulQ (r : ℚ) (x : DK) : DK := (x.1.smulQ r, x.2.smulQ r)
def DK.mul (x y : DK) : DK := (x.1.mul y.1, (x.1.mul y.2).add (x.2.mul y.1))
def DK.pow : DK → ℕ → DK
  | _, 0 => DK.ofRat 1
  | x, n + 1 => DK.mul (DK.pow x n) x

/-! ## 2. Dual-number jets over R -/

structure HasJet (s0 : ℝ) (f : ℝ → ℝ) (k : DK) : Prop where
  hv : f s0 = k.1.eval
  hd : HasDerivAt f k.2.eval s0

lemma hasJet_ofK (s0 : ℝ) (k : KVal) : HasJet s0 (fun _ => k.eval) (DK.ofK k) :=
  ⟨rfl, by simpa [DK.ofK] using hasDerivAt_const s0 k.eval⟩

lemma hasJet_ofRat (s0 : ℝ) (r : ℚ) : HasJet s0 (fun _ => (r : ℝ)) (DK.ofRat r) :=
  ⟨by simp [DK.ofRat, DK.ofK], by simpa [DK.ofRat, DK.ofK] using hasDerivAt_const s0 (r : ℝ)⟩

lemma hasJet_add {s0 : ℝ} {f g : ℝ → ℝ} {kf kg : DK}
    (hf : HasJet s0 f kf) (hg : HasJet s0 g kg) :
    HasJet s0 (fun s => f s + g s) (kf.add kg) :=
  ⟨by simp [DK.add, hf.hv, hg.hv], by convert hf.hd.add hg.hd; simp [DK.add]⟩

lemma hasJet_sub {s0 : ℝ} {f g : ℝ → ℝ} {kf kg : DK}
    (hf : HasJet s0 f kf) (hg : HasJet s0 g kg) :
    HasJet s0 (fun s => f s - g s) (kf.sub kg) :=
  ⟨by simp [DK.sub, hf.hv, hg.hv], by convert hf.hd.sub hg.hd; simp [DK.sub]⟩

lemma hasJet_smulQ {s0 : ℝ} (r : ℚ) {f : ℝ → ℝ} {k : DK} (h : HasJet s0 f k) :
    HasJet s0 (fun s => (r : ℝ) * f s) (k.smulQ r) :=
  ⟨by simp [DK.smulQ, h.hv], by convert h.hd.const_mul (r : ℝ); simp [DK.smulQ]⟩

lemma hasJet_mul {s0 : ℝ} {f g : ℝ → ℝ} {kf kg : DK}
    (hf : HasJet s0 f kf) (hg : HasJet s0 g kg) :
    HasJet s0 (fun s => f s * g s) (kf.mul kg) :=
  ⟨by simp [DK.mul, hf.hv, hg.hv], by
    have hmul := hf.hd.mul hg.hd
    rw [hf.hv, hg.hv] at hmul
    refine hmul.congr_deriv ?_
    simp [DK.mul]; ring⟩

lemma hasJet_pow {s0 : ℝ} {f : ℝ → ℝ} {k : DK} (h : HasJet s0 f k) (n : ℕ) :
    HasJet s0 (fun s => f s ^ n) (k.pow n) := by
  induction n with
  | zero => simpa only [pow_zero, DK.pow, Rat.cast_one] using hasJet_ofRat s0 1
  | succ n ih =>
    simpa only [pow_succ, DK.pow] using hasJet_mul ih h

/-! ## 3. Polynomial kernel, local weight, centered identities as dual-number rows -/

def projPairK (a b c : DK) : ℕ → DK × DK
  | 0 => (c.sub (a.mul b), DK.ofRat 1)
  | k + 1 =>
    let p := projPairK a b c k
    let u2 := (DK.ofRat 1).sub (a.pow 2)
    let v2 := (DK.ofRat 1).sub (b.pow 2)
    let nxt := (((c.sub (a.mul b)).smulQ 2).mul p.1).sub ((u2.mul v2).mul p.2)
    (nxt, p.1)

def projK (a b c : DK) (k : ℕ) : DK := (projPairK a b c k).2

private lemma projectedPower_zero (u v t : ℝ) : projectedPower u v t 0 = 1 := rfl
private lemma projectedPower_one (u v t : ℝ) : projectedPower u v t 1 = t - u * v := rfl
private lemma projectedPower_add_two (u v t : ℝ) (k : ℕ) :
    projectedPower u v t (k + 2) =
      2 * (t - u * v) * projectedPower u v t (k + 1) - (1 - u ^ 2) * (1 - v ^ 2) * projectedPower u v t k := rfl

lemma projectedPower_comm (u v t : ℝ) (k : ℕ) :
    projectedPower v u t k = projectedPower u v t k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rfl
    · simp [projectedPower_one, mul_comm]
    · simp only [projectedPower_add_two, ih (k + 1) (by omega), ih k (by omega)]
      ring

lemma projPairK_hasJet {s0 : ℝ} {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) (k : ℕ) :
    HasJet s0 (fun s => projectedPower (fa s) (fb s) (fc s) (k + 1)) (projPairK ka kb kc k).1 ∧
    HasJet s0 (fun s => projectedPower (fa s) (fb s) (fc s) k) (projPairK ka kb kc k).2 := by
  induction k with
  | zero =>
    constructor
    · change HasJet s0 (fun s => fc s - fa s * fb s) (kc.sub (ka.mul kb))
      exact hasJet_sub hc (hasJet_mul ha hb)
    · simpa only [projPairK, projectedPower_zero, Rat.cast_one] using hasJet_ofRat s0 1
  | succ k ih =>
    rcases ih with ⟨ih1, ih0⟩
    refine ⟨?_, ih1⟩
    simp only [projPairK, projectedPower_add_two]
    have hdiff := hasJet_sub hc (hasJet_mul ha hb)
    have h1 := hasJet_mul (hasJet_smulQ 2 hdiff) ih1
    have hu2 := hasJet_sub (hasJet_ofRat s0 1) (hasJet_pow ha 2)
    have hv2 := hasJet_sub (hasJet_ofRat s0 1) (hasJet_pow hb 2)
    have h2 := hasJet_mul (hasJet_mul hu2 hv2) ih0
    simpa only [Rat.cast_one, Rat.cast_ofNat] using hasJet_sub h1 h2

lemma projK_hasJet {s0 : ℝ} {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) (k : ℕ) :
    HasJet s0 (fun s => projectedPower (fa s) (fb s) (fc s) k) (projK ka kb kc k) :=
  (projPairK_hasJet ha hb hc k).2

def kerJetK (k i j : ℕ) (a b c : DK) : DK :=
  let tA := (((DK.ofRat 1).sub (a.pow 2)).pow k).mul ((a.pow i).mul (a.pow j))
  let tB := (((DK.ofRat 1).sub (b.pow 2)).pow k).mul ((b.pow i).mul (b.pow j))
  let tC := (((DK.ofRat 1).sub (c.pow 2)).pow k).mul ((c.pow i).mul (c.pow j))
  let diag := ((tA.add tB).add tC).smulQ (1 / 6)
  let cAB := ((((a.pow i).mul (b.pow j)).add ((b.pow i).mul (a.pow j))).mul (projK a b c k)).smulQ (1 / 2)
  let cAC := ((((a.pow i).mul (c.pow j)).add ((c.pow i).mul (a.pow j))).mul (projK a c b k)).smulQ (1 / 2)
  let cBC := ((((b.pow i).mul (c.pow j)).add ((c.pow i).mul (b.pow j))).mul (projK b c a k)).smulQ (1 / 2)
  ((diag.add cAB).add cAC).add cBC

noncomputable def kerReal (k i j : ℕ) (a b c : ℝ) : ℝ :=
  ((1 / 6 : ℚ) : ℝ) * ((1 - a ^ 2) ^ k * (a ^ i * a ^ j) + (1 - b ^ 2) ^ k * (b ^ i * b ^ j) +
    (1 - c ^ 2) ^ k * (c ^ i * c ^ j)) +
  ((1 / 2 : ℚ) : ℝ) * ((a ^ i * b ^ j + b ^ i * a ^ j) * projectedPower a b c k) +
  ((1 / 2 : ℚ) : ℝ) * ((a ^ i * c ^ j + c ^ i * a ^ j) * projectedPower a c b k) +
  ((1 / 2 : ℚ) : ℝ) * ((b ^ i * c ^ j + c ^ i * b ^ j) * projectedPower b c a k)

lemma cKernelPair_eq_kerReal (k i j : ℕ) (a b c : ℝ) :
    cKernelPair k i j a b c = kerReal k i j a b c := by
  simp only [cKernelPair, triKernel, kerReal]
  push_cast
  ring

lemma kerReal_symm_ij (k i j : ℕ) (a b c : ℝ) : kerReal k j i a b c = kerReal k i j a b c := by
  unfold kerReal; ring

lemma kerReal_swap_ab (k i j : ℕ) (a b c : ℝ) : kerReal k i j b a c = kerReal k i j a b c := by
  unfold kerReal; rw [projectedPower_comm b a c k]; ring

lemma kerReal_swap_bc (k i j : ℕ) (a b c : ℝ) : kerReal k i j a c b = kerReal k i j a b c := by
  unfold kerReal; rw [projectedPower_comm c b a k]; ring

lemma kerJetK_hasJet {s0 : ℝ} (k i j : ℕ) {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) :
    HasJet s0 (fun s => kerReal k i j (fa s) (fb s) (fc s)) (kerJetK k i j ka kb kc) := by
  unfold kerReal kerJetK
  have htA := hasJet_mul (hasJet_pow (hasJet_sub (hasJet_ofRat s0 1) (hasJet_pow ha 2)) k)
    (hasJet_mul (hasJet_pow ha i) (hasJet_pow ha j))
  have htB := hasJet_mul (hasJet_pow (hasJet_sub (hasJet_ofRat s0 1) (hasJet_pow hb 2)) k)
    (hasJet_mul (hasJet_pow hb i) (hasJet_pow hb j))
  have htC := hasJet_mul (hasJet_pow (hasJet_sub (hasJet_ofRat s0 1) (hasJet_pow hc 2)) k)
    (hasJet_mul (hasJet_pow hc i) (hasJet_pow hc j))
  have hdiag := hasJet_smulQ (1 / 6) (hasJet_add (hasJet_add htA htB) htC)
  have hcAB := hasJet_smulQ (1 / 2) (hasJet_mul (hasJet_add (hasJet_mul (hasJet_pow ha i) (hasJet_pow hb j))
    (hasJet_mul (hasJet_pow hb i) (hasJet_pow ha j))) (projK_hasJet ha hb hc k))
  have hcAC := hasJet_smulQ (1 / 2) (hasJet_mul (hasJet_add (hasJet_mul (hasJet_pow ha i) (hasJet_pow hc j))
    (hasJet_mul (hasJet_pow hc i) (hasJet_pow ha j))) (projK_hasJet ha hc hb k))
  have hcBC := hasJet_smulQ (1 / 2) (hasJet_mul (hasJet_add (hasJet_mul (hasJet_pow hb i) (hasJet_pow hc j))
    (hasJet_mul (hasJet_pow hc i) (hasJet_pow hb j))) (projK_hasJet hb hc ha k))
  exact hasJet_add (hasJet_add (hasJet_add hdiag hcAB) hcAC) hcBC

def specTermJet (isH : Bool) (i j : ℕ) (t u v : DK) : DK :=
  let base1 := ((DK.ofRat (3 / 10)).sub t).mul ((t.add (DK.ofRat (9 / 10))).pow 2)
  let base2 := (((t.pow 2).add (t.smulQ (73 / 100))).add (DK.ofRat (9 / 100))).pow 2
  let extra := if isH then (DK.ofRat (3 / 10)).sub t else (DK.ofRat 1).add t
  let q1 := ((((DK.ofRat 1).add t).mul (((DK.ofRat (73 / 25)).sub (DK.ofRat 1)).sub t)).smulQ (1 / 3)).sub ((u.add v).pow 2)
  (((base1.mul base2).mul extra).mul ((t.pow i).mul (t.pow j))).mul q1

def specJetK (isH : Bool) (i j : ℕ) (a b c : DK) : DK :=
  ((specTermJet isH i j a b c).add (specTermJet isH i j b a c)).add (specTermJet isH i j c a b)

noncomputable def specTermReal (isH : Bool) (i j : ℕ) (t u v : ℝ) : ℝ :=
  ((((0.3 - t) * (t + 0.9) ^ 2 * (t ^ 2 + 0.73 * t + 9e-2) ^ 2) *
    (if isH then (0.3 - t) else (1 + t))) * (t ^ i * t ^ j)) *
    ((1 + t) * (73 / 25 - 1 - t) / 3 - (u + v) ^ 2)

noncomputable def specReal (isH : Bool) (i j : ℕ) (a b c : ℝ) : ℝ :=
  specTermReal isH i j a b c + specTermReal isH i j b a c + specTermReal isH i j c a b

lemma specReal_symm_ij (isH : Bool) (i j : ℕ) (a b c : ℝ) : specReal isH j i a b c = specReal isH i j a b c := by
  unfold specReal specTermReal; ring

lemma specReal_swap_ab (isH : Bool) (i j : ℕ) (a b c : ℝ) : specReal isH i j b a c = specReal isH i j a b c := by
  unfold specReal specTermReal; ring

lemma specReal_swap_bc (isH : Bool) (i j : ℕ) (a b c : ℝ) : specReal isH i j a c b = specReal isH i j a b c := by
  unfold specReal specTermReal; ring

lemma specTermJet_hasJet {s0 : ℝ} (isH : Bool) (i j : ℕ) {ft fu fv : ℝ → ℝ} {kt ku kv : DK}
    (ht : HasJet s0 ft kt) (hu : HasJet s0 fu ku) (hv : HasJet s0 fv kv) :
    HasJet s0 (fun s => specTermReal isH i j (ft s) (fu s) (fv s)) (specTermJet isH i j kt ku kv) := by
  have heq : (fun s => specTermReal isH i j (ft s) (fu s) (fv s)) = fun s =>
      (((((3 / 10 : ℚ) : ℝ) - ft s) * (ft s + ((9 / 10 : ℚ) : ℝ)) ^ 2 *
        (ft s ^ 2 + ((73 / 100 : ℚ) : ℝ) * ft s + ((9 / 100 : ℚ) : ℝ)) ^ 2) *
        (if isH then (((3 / 10 : ℚ) : ℝ) - ft s) else (((1 : ℚ) : ℝ) + ft s)) *
        (ft s ^ i * ft s ^ j)) *
        (((1 / 3 : ℚ) : ℝ) * ((((1 : ℚ) : ℝ) + ft s) * ((((73 / 25 : ℚ) : ℝ) - ((1 : ℚ) : ℝ)) - ft s)) - (fu s + fv s) ^ 2) := by
    ext s; unfold specTermReal; push_cast; ring
  rw [heq]
  unfold specTermJet
  have hb1 := hasJet_mul (hasJet_sub (hasJet_ofRat s0 (3 / 10)) ht) (hasJet_pow (hasJet_add ht (hasJet_ofRat s0 (9 / 10))) 2)
  have hb2 := hasJet_pow (hasJet_add (hasJet_add (hasJet_pow ht 2) (hasJet_smulQ (73 / 100) ht)) (hasJet_ofRat s0 (9 / 100))) 2
  have hex : HasJet s0 (fun s => if isH then ((3 / 10 : ℚ) : ℝ) - ft s else ((1 : ℚ) : ℝ) + ft s)
      (if isH then (DK.ofRat (3 / 10)).sub kt else (DK.ofRat 1).add kt) := by
    cases isH <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hasJet_add (hasJet_ofRat s0 1) ht
    · exact hasJet_sub (hasJet_ofRat s0 (3 / 10)) ht
  have hq1 := hasJet_sub (hasJet_smulQ (1 / 3) (hasJet_mul (hasJet_add (hasJet_ofRat s0 1) ht)
    (hasJet_sub (hasJet_sub (hasJet_ofRat s0 (73 / 25)) (hasJet_ofRat s0 1)) ht))) (hasJet_pow (hasJet_add hu hv) 2)
  exact hasJet_mul (hasJet_mul (hasJet_mul (hasJet_mul hb1 hb2) hex) (hasJet_mul (hasJet_pow ht i) (hasJet_pow ht j))) hq1

lemma specJetK_hasJet {s0 : ℝ} (isH : Bool) (i j : ℕ) {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) :
    HasJet s0 (fun s => specReal isH i j (fa s) (fb s) (fc s)) (specJetK isH i j ka kb kc) :=
  hasJet_add (hasJet_add (specTermJet_hasJet isH i j ha hb hc) (specTermJet_hasJet isH i j hb ha hc))
    (specTermJet_hasJet isH i j hc ha hb)

def linIdJetK (j : ℕ) (a b c : DK) : DK :=
  let s1 := (((a.pow j).mul (b.add c)).add ((b.pow j).mul (a.add c))).add ((c.pow j).mul (a.add b))
  let s2 := ((((DK.ofRat 1).add a).mul (a.pow j)).add (((DK.ofRat 1).add b).mul (b.pow j))).add (((DK.ofRat 1).add c).mul (c.pow j))
  s1.add (s2.smulQ (1 / 3))

lemma linIdJetK_hasJet {s0 : ℝ} (j : ℕ) {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) :
    HasJet s0 (fun s => cCentered j (fa s) (fb s) (fc s)) (linIdJetK j ka kb kc) := by
  have heq : (fun s => cCentered j (fa s) (fb s) (fc s)) = fun s =>
      (fa s ^ j * (fb s + fc s) + fb s ^ j * (fa s + fc s) + fc s ^ j * (fa s + fb s)) +
        ((1 / 3 : ℚ) : ℝ) * ((((1 : ℚ) : ℝ) + fa s) * fa s ^ j + (((1 : ℚ) : ℝ) + fb s) * fb s ^ j + (((1 : ℚ) : ℝ) + fc s) * fc s ^ j) := by
    ext s; simp only [cCentered]; push_cast; ring
  rw [heq]
  unfold linIdJetK
  have hs1 := hasJet_add (hasJet_add (hasJet_mul (hasJet_pow ha j) (hasJet_add hb hc))
    (hasJet_mul (hasJet_pow hb j) (hasJet_add ha hc))) (hasJet_mul (hasJet_pow hc j) (hasJet_add ha hb))
  have hs2 := hasJet_add (hasJet_add (hasJet_mul (hasJet_add (hasJet_ofRat s0 1) ha) (hasJet_pow ha j))
    (hasJet_mul (hasJet_add (hasJet_ofRat s0 1) hb) (hasJet_pow hb j)))
    (hasJet_mul (hasJet_add (hasJet_ofRat s0 1) hc) (hasJet_pow hc j))
  exact hasJet_add hs1 (hasJet_smulQ (1 / 3) hs2)

def constJetK (a b c : DK) : DK :=
  ((((a.pow 2).add (b.pow 2)).add (c.pow 2)).smulQ (1 / 6)).sub (DK.ofRat (16787 / 140000))

lemma constJetK_hasJet {s0 : ℝ} {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) :
    HasJet s0 (fun s => (fa s ^ 2 + fb s ^ 2 + fc s ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) (constJetK ka kb kc) := by
  have heq : (fun s => (fa s ^ 2 + fb s ^ 2 + fc s ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) = fun s =>
      ((1 / 6 : ℚ) : ℝ) * (fa s ^ 2 + fb s ^ 2 + fc s ^ 2) - ((16787 / 140000 : ℚ) : ℝ) := by
    ext s; push_cast; ring
  rw [heq]
  unfold constJetK
  exact hasJet_sub (hasJet_smulQ (1 / 6) (hasJet_add (hasJet_add (hasJet_pow ha 2) (hasJet_pow hb 2)) (hasJet_pow hc 2)))
    (hasJet_ofRat s0 (16787 / 140000))

/-! ## 4. Flat linear functional representation & slack identity -/

def evalRowK (d : ℕ) (ja jb jc : DK) : List DK :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
        (kerJetK k.1 i.1 j.1 ja jb jc).smulQ (if i = j then 1 else 2)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      (specJetK false i.1 j.1 ja jb jc).smulQ (if i = j then 1 else 2)
  let hPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      (specJetK true i.1 j.1 ja jb jc).smulQ (if i = j then 1 else 2)
  let bPart := (List.finRange (2 * d + 1)).map fun j => linIdJetK j.1 ja jb jc
  cPart ++ gPart ++ hPart ++ bPart ++ [constJetK ja jb jc]

def evalRowVal (d : ℕ) (a b c : KVal) : List KVal :=
  (evalRowK d (DK.ofK a) (DK.ofK b) (DK.ofK c)).map Prod.fst

def evalRowDer (d : ℕ) (ja jb jc : DK) : List KVal :=
  (evalRowK d ja jb jc).map Prod.snd

noncomputable def varsC (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) : List ℝ :=
  (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j)

noncomputable def varsMat (m : ℕ) (M : Fin m → Fin m → ℝ) : List ℝ :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter fun j => i.1 ≤ j.1).map fun j => -(M i j)

noncomputable def varsB (d : ℕ) (β : Fin (2 * d + 1) → ℝ) : List ℝ :=
  (List.finRange (2 * d + 1)).map fun j => -(β j)

noncomputable def varsList (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (β : Fin (2 * d + 1) → ℝ) : List ℝ :=
  varsC d C ++ varsMat (d - 4) G ++ varsMat (d - 4) H ++ varsB d β ++ [1]

noncomputable def basisFuncs (d : ℕ) (fa fb fc : ℝ → ℝ) : List (ℝ → ℝ) :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => fun s =>
        ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * kerReal k.1 i.1 j.1 (fa s) (fb s) (fc s)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j => fun s =>
      ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * specReal false i.1 j.1 (fa s) (fb s) (fc s)
  let hPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j => fun s =>
      ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * specReal true i.1 j.1 (fa s) (fb s) (fc s)
  let bPart := (List.finRange (2 * d + 1)).map fun j => fun s => cCentered j.1 (fa s) (fb s) (fc s)
  cPart ++ gPart ++ hPart ++ bPart ++ [fun s => (fa s ^ 2 + fb s ^ 2 + fc s ^ 2) / 6 - (16787 / 2500 : ℝ) / 56]

noncomputable def dotK (ks : List KVal) (rs : List ℝ) : ℝ :=
  (List.zipWith (fun k r => k.eval * r) ks rs).sum

noncomputable def slackGH (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (β : Fin (2 * d + 1) → ℝ) (a b c : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 + c ^ 2) / 6 - (16787 / 2500 : ℝ) / 56 -
    ∑ k : Fin (d + 1), ∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1),
      C k i j * cKernelPair k.1 i.1 j.1 a b c -
    ∑ j : Fin (2 * d + 1), β j * cCentered j.1 a b c -
    ∑ i : Fin (d - 4), ∑ j : Fin (d - 4), G i j * specReal false i.1 j.1 a b c -
    ∑ i : Fin (d - 4), ∑ j : Fin (d - 4), H i j * specReal true i.1 j.1 a b c

lemma slackGH_swap_ab (d : ℕ) C G H β (a b c : ℝ) :
    slackGH d C G H β b a c = slackGH d C G H β a b c := by
  unfold slackGH
  have hk : ∀ k : Fin (d + 1), ∀ i j : Fin (d - k.1 + 1), cKernelPair k.1 i.1 j.1 b a c = cKernelPair k.1 i.1 j.1 a b c := by
    intro k i j; rw [cKernelPair_eq_kerReal, cKernelPair_eq_kerReal, kerReal_swap_ab]
  have hc : ∀ j : Fin (2 * d + 1), cCentered j.1 b a c = cCentered j.1 a b c := by
    intro j; simp only [cCentered]; ring
  have hg : ∀ i j : Fin (d - 4), specReal false i.1 j.1 b a c = specReal false i.1 j.1 a b c := by
    intro i j; exact specReal_swap_ab false i.1 j.1 a b c
  have hh : ∀ i j : Fin (d - 4), specReal true i.1 j.1 b a c = specReal true i.1 j.1 a b c := by
    intro i j; exact specReal_swap_ab true i.1 j.1 a b c
  simp_rw [hk, hc, hg, hh]; ring

lemma slackGH_swap_bc (d : ℕ) C G H β (a b c : ℝ) :
    slackGH d C G H β a c b = slackGH d C G H β a b c := by
  unfold slackGH
  have hk : ∀ k : Fin (d + 1), ∀ i j : Fin (d - k.1 + 1), cKernelPair k.1 i.1 j.1 a c b = cKernelPair k.1 i.1 j.1 a b c := by
    intro k i j; rw [cKernelPair_eq_kerReal, cKernelPair_eq_kerReal, kerReal_swap_bc]
  have hc : ∀ j : Fin (2 * d + 1), cCentered j.1 a c b = cCentered j.1 a b c := by
    intro j; simp only [cCentered]; ring
  have hg : ∀ i j : Fin (d - 4), specReal false i.1 j.1 a c b = specReal false i.1 j.1 a b c := by
    intro i j; exact specReal_swap_bc false i.1 j.1 a b c
  have hh : ∀ i j : Fin (d - 4), specReal true i.1 j.1 a c b = specReal true i.1 j.1 a b c := by
    intro i j; exact specReal_swap_bc true i.1 j.1 a b c
  simp_rw [hk, hc, hg, hh]; ring

private lemma zipWith_append_eq {α β γ : Type*} (op : α → β → γ)
    {a1 a2 : List α} {b1 b2 : List β} (hl : a1.length = b1.length) :
    List.zipWith op (a1 ++ a2) (b1 ++ b2) = List.zipWith op a1 b1 ++ List.zipWith op a2 b2 := by
  induction a1 generalizing b1 with
  | nil => cases b1 with | nil => simp | cons _ _ => simp at hl
  | cons a as ih =>
    cases b1 with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.cons_append, List.zipWith_cons_cons, ih hl]

private lemma zipWith_flatMap_eq {α β γ δ : Type*} (op : β → γ → δ) (l : List α)
    (f : α → List β) (g : α → List γ) (hl : ∀ x ∈ l, (f x).length = (g x).length) :
    List.zipWith op (l.flatMap f) (l.flatMap g) = l.flatMap fun x => List.zipWith op (f x) (g x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [zipWith_append_eq op (hl x (by simp)), ih fun y hy => hl y (by simp [hy])]

private lemma zipWith_map_eq {α β γ δ : Type*} (op : β → γ → δ) (l : List α)
    (f : α → β) (g : α → γ) :
    List.zipWith op (l.map f) (l.map g) = l.map fun x => op (f x) (g x) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma length_flatMap_eq {α β γ : Type*} (l : List α) (f : α → List β) (g : α → List γ)
    (hl : ∀ x ∈ l, (f x).length = (g x).length) :
    (l.flatMap f).length = (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [hl x (by simp), ih fun y hy => hl y (by simp [hy])]

private lemma length_triMat {α β : Type*} (n : ℕ) (f : Fin n → Fin n → α) (g : Fin n → Fin n → β) :
    ((List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j => f i j).length =
    ((List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j => g i j).length :=
  length_flatMap_eq _ _ _ fun i _ => by simp

private lemma length_cBlock {α β : Type*} (d : ℕ)
    (f : ∀ k : Fin (d + 1), Fin (d - k.1 + 1) → Fin (d - k.1 + 1) → α)
    (g : ∀ k : Fin (d + 1), Fin (d - k.1 + 1) → Fin (d - k.1 + 1) → β) :
    ((List.finRange (d + 1)).flatMap fun k =>
      (List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => f k i j).length =
    ((List.finRange (d + 1)).flatMap fun k =>
      (List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => g k i j).length :=
  length_flatMap_eq _ _ _ fun k _ => length_triMat (d - k.1 + 1) (f k) (g k)

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma forall₂_flatMap {α β γ : Type*} (R : β → γ → Prop) (l : List α)
    (f : α → List β) (g : α → List γ) (h : ∀ x ∈ l, List.Forall₂ R (f x) (g x)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact forall₂_append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private lemma forall₂_map {α β γ : Type*} (R : β → γ → Prop) (l : List α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ l, R (f x) (g x)) :
    List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih => exact List.Forall₂.cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private lemma sum_flatMap_real {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_map_filter_real {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih]

private lemma sum_finRange_real (n : ℕ) (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i :=
  (Fin.sum_univ_def f).symm

private lemma sum_neg_map_real {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

lemma sum_symm_upper {n : ℕ} (M K : Fin n → Fin n → ℝ)
    (hM : ∀ i j, M j i = M i j) (hK : ∀ i j, K j i = K i j) :
    (∑ i : Fin n, ∑ j : Fin n, M i j * K i j) =
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j =>
          ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * K i j * M i j).sum := by
  rw [sum_flatMap_real]
  have hr : ((List.finRange n).map fun i =>
      (((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j =>
        ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * K i j * M i j).sum).sum =
      ∑ i : Fin n, ∑ j : Fin n, if i.1 ≤ j.1 then
        ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * K i j * M i j else 0 := by
    rw [← sum_finRange_real]
    congr 1; apply List.map_congr_left; intro i _
    rw [sum_map_filter_real, sum_finRange_real]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.1 ≤ j.1 <;> simp [h]
  rw [hr]
  have hflip : (∑ i : Fin n, ∑ j : Fin n, if j.1 < i.1 then M i j * K i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then M i j * K i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.1 < j.1 <;> simp [h, hM j i, hK j i]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, M i j * K i j) =
      (∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then M i j * K i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i = j then M i j * K i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j.1 < i.1 then M i j * K i j else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      simp [hlt, hne, Nat.not_lt_of_gt hlt]
    · have hij : i = j := Fin.ext heq
      simp [hij]
    · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hgt
      simp [hgt, hne, Nat.not_lt_of_gt hgt]
  rw [hsplit, hflip]
  rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hle : i.1 ≤ j.1 := hlt.le
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    simp [hlt, hle, hne]; ring
  · have hij : i = j := Fin.ext heq
    simp [hij]; ring
  · have hle : ¬ (i.1 ≤ j.1) := Nat.not_le_of_gt hgt
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hgt
    simp [hle, hne, Nat.not_lt_of_gt hgt]

lemma dot_upper_symm {n : ℕ} (M K : Fin n → Fin n → ℝ)
    (hM : ∀ i j, M j i = M i j) (hK : ∀ i j, K j i = K i j) :
    (List.zipWith (fun fn r => fn * r)
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j =>
          ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * K i j)
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j => -(M i j))).sum =
      -(∑ i : Fin n, ∑ j : Fin n, M i j * K i j) := by
  rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp), sum_flatMap_real]
  rw [sum_symm_upper M K hM hK, sum_flatMap_real, ← sum_neg_map_real]
  congr 1; apply List.map_congr_left; intro i _
  rw [zipWith_map_eq, ← sum_neg_map_real]
  congr 1; apply List.map_congr_left; intro j _
  ring

private lemma dot_fn_upper_symm {n : ℕ} (M : Fin n → Fin n → ℝ) (K : Fin n → Fin n → ℝ → ℝ)
    (hM : ∀ i j, M j i = M i j) (hK : ∀ s i j, K j i s = K i j s) (s : ℝ) :
    (List.zipWith (fun (fn : ℝ → ℝ) r => fn s * r)
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j => fun t =>
          ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * K i j t)
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j => -(M i j))).sum =
      -(∑ i : Fin n, ∑ j : Fin n, M i j * K i j s) := by
  rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp)]
  have hinner : (List.zipWith (fun (fn : ℝ) r => fn * r)
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j =>
          ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * K i j s)
      ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j => -(M i j))).sum =
      -(∑ i : Fin n, ∑ j : Fin n, M i j * K i j s) :=
    dot_upper_symm M (fun i j => K i j s) hM (hK s)
  rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp)] at hinner
  simpa only [sum_flatMap_real, zipWith_map_eq] using hinner

lemma basisFuncs_sum_eq_slackGH (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ) (fa fb fc : ℝ → ℝ) (s : ℝ) :
    (List.zipWith (fun fn r => fn s * r) (basisFuncs d fa fb fc) (varsList d C G H β)).sum =
      slackGH d C G H β (fa s) (fb s) (fc s) := by
  unfold basisFuncs varsList varsC varsMat varsB
  have hlc := length_cBlock d
    (fun k i j s => ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * kerReal k.1 i.1 j.1 (fa s) (fb s) (fc s))
    (fun k i j => -(C k i j))
  have hlg := length_triMat (d - 4)
    (fun i j s => ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * specReal false i.1 j.1 (fa s) (fb s) (fc s))
    (fun i j => -(G i j))
  have hlh := length_triMat (d - 4)
    (fun i j s => ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * specReal true i.1 j.1 (fa s) (fb s) (fc s))
    (fun i j => -(H i j))
  have hlb : ((List.finRange (2 * d + 1)).map fun j => fun s => cCentered j.1 (fa s) (fb s) (fc s)).length =
      ((List.finRange (2 * d + 1)).map fun j => -(β j)).length := by simp
  rw [zipWith_append_eq _ (by rw [List.length_append, List.length_append, List.length_append, hlc, hlg, hlh, hlb, List.length_append, List.length_append, List.length_append])]
  rw [zipWith_append_eq _ (by rw [List.length_append, List.length_append, hlc, hlg, hlh, List.length_append, List.length_append])]
  rw [zipWith_append_eq _ (by rw [List.length_append, hlc, hlg, List.length_append])]
  rw [zipWith_append_eq _ hlc]
  simp only [List.sum_append]
  have sc : (List.zipWith (fun fn r => fn s * r)
      ((List.finRange (d + 1)).flatMap fun k =>
        (List.finRange (d - k.1 + 1)).flatMap fun i =>
          ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => fun s =>
            ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * kerReal k.1 i.1 j.1 (fa s) (fb s) (fc s))
      ((List.finRange (d + 1)).flatMap fun k =>
        (List.finRange (d - k.1 + 1)).flatMap fun i =>
          ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum =
      -(∑ k : Fin (d + 1), ∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1),
        C k i j * cKernelPair k.1 i.1 j.1 (fa s) (fb s) (fc s)) := by
    rw [zipWith_flatMap_eq _ _ _ _ (fun k _ => length_triMat _ _ _), sum_flatMap_real]
    have hmap : ∀ k : Fin (d + 1),
        (List.zipWith (fun fn r => fn s * r)
          ((List.finRange (d - k.1 + 1)).flatMap fun i =>
            ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => fun s =>
              ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * kerReal k.1 i.1 j.1 (fa s) (fb s) (fc s))
          ((List.finRange (d - k.1 + 1)).flatMap fun i =>
            ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum =
        -(∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1),
            C k i j * cKernelPair k.1 i.1 j.1 (fa s) (fb s) (fc s)) := by
      intro k
      have hds := dot_fn_upper_symm (fun i j => C k i j)
        (fun i j t => kerReal k.1 i.1 j.1 (fa t) (fb t) (fc t))
        (fun i j => by simpa using (hC k).apply i j)
        (fun t i j => kerReal_symm_ij k.1 i.1 j.1 _ _ _) s
      have heqKer : (∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1), C k i j * cKernelPair k.1 i.1 j.1 (fa s) (fb s) (fc s)) =
          ∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1), C k i j * kerReal k.1 i.1 j.1 (fa s) (fb s) (fc s) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [cKernelPair_eq_kerReal]
      rw [heqKer]; exact hds
    have heqList : ((List.finRange (d + 1)).map fun k => (List.zipWith (fun fn r => fn s * r)
          ((List.finRange (d - k.1 + 1)).flatMap fun i =>
            ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => fun s =>
              ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * kerReal k.1 i.1 j.1 (fa s) (fb s) (fc s))
          ((List.finRange (d - k.1 + 1)).flatMap fun i =>
            ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum).sum =
        ((List.finRange (d + 1)).map fun k => -(∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1),
            C k i j * cKernelPair k.1 i.1 j.1 (fa s) (fb s) (fc s))).sum := by
      congr 1; exact List.map_congr_left fun k _ => hmap k
    rw [heqList, sum_neg_map_real, sum_finRange_real]
  have sg' := dot_fn_upper_symm G (fun i j t => specReal false i.1 j.1 (fa t) (fb t) (fc t))
    hG (fun t i j => specReal_symm_ij false i.1 j.1 _ _ _) s
  have sh' := dot_fn_upper_symm H (fun i j t => specReal true i.1 j.1 (fa t) (fb t) (fc t))
    hH (fun t i j => specReal_symm_ij true i.1 j.1 _ _ _) s
  have sb : (List.zipWith (fun fn r => fn s * r)
      ((List.finRange (2 * d + 1)).map fun j => fun s => cCentered j.1 (fa s) (fb s) (fc s))
      ((List.finRange (2 * d + 1)).map fun j => -(β j))).sum =
      -(∑ j : Fin (2 * d + 1), β j * cCentered j.1 (fa s) (fb s) (fc s)) := by
    rw [zipWith_map_eq, ← sum_finRange_real, ← sum_neg_map_real]
    congr 1; apply List.map_congr_left; intro j _; ring
  rw [sc, sg', sh', sb]
  simp [slackGH]; ring

lemma basisFuncs_hasJet {s0 : ℝ} (d : ℕ) {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) :
    List.Forall₂ (fun fn dk => HasJet s0 fn dk) (basisFuncs d fa fb fc) (evalRowK d ka kb kc) := by
  unfold basisFuncs evalRowK
  refine forall₂_append (forall₂_append (forall₂_append (forall₂_append ?_ ?_) ?_) ?_) ?_
  · refine forall₂_flatMap _ _ _ _ fun k _ => forall₂_flatMap _ _ _ _ fun i _ => forall₂_map _ _ _ _ fun j _ => ?_
    exact hasJet_smulQ (if i = j then 1 else 2) (kerJetK_hasJet k.1 i.1 j.1 ha hb hc)
  · refine forall₂_flatMap _ _ _ _ fun i _ => forall₂_map _ _ _ _ fun j _ => ?_
    exact hasJet_smulQ (if i = j then 1 else 2) (specJetK_hasJet false i.1 j.1 ha hb hc)
  · refine forall₂_flatMap _ _ _ _ fun i _ => forall₂_map _ _ _ _ fun j _ => ?_
    exact hasJet_smulQ (if i = j then 1 else 2) (specJetK_hasJet true i.1 j.1 ha hb hc)
  · exact forall₂_map _ _ _ _ fun j _ => linIdJetK_hasJet j.1 ha hb hc
  · exact List.Forall₂.cons (constJetK_hasJet ha hb hc) List.Forall₂.nil

lemma list_zipWith_hasJet {s0 : ℝ} {fns : List (ℝ → ℝ)} {dks : List DK} (vars : List ℝ)
    (hf : List.Forall₂ (fun fn dk => HasJet s0 fn dk) fns dks) :
    (List.zipWith (fun fn r => fn s0 * r) fns vars).sum = dotK (dks.map Prod.fst) vars ∧
    HasDerivAt (fun s => (List.zipWith (fun fn r => fn s * r) fns vars).sum) (dotK (dks.map Prod.snd) vars) s0 := by
  induction hf generalizing vars with
  | nil => cases vars <;> simp [dotK, hasDerivAt_const]
  | @cons fn dk fns' dks' hfn _ ih =>
    cases vars with
    | nil => simp [dotK, hasDerivAt_const]
    | cons v vs =>
      rcases ih vs with ⟨ihv, ihd⟩
      have hd := (hfn.hd.mul_const v).add ihd
      change HasDerivAt (fun s => fn s * v + (List.zipWith (fun fn r => fn s * r) fns' vs).sum) _ s0 at hd
      refine ⟨by simp [dotK, hfn.hv, ihv], hd.congr_deriv ?_⟩
      simp only [List.map_cons, dotK, List.zipWith_cons_cons, List.sum_cons]

lemma slackGH_hasJet {s0 : ℝ} (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ)
    {fa fb fc : ℝ → ℝ} {ka kb kc : DK}
    (ha : HasJet s0 fa ka) (hb : HasJet s0 fb kb) (hc : HasJet s0 fc kc) :
    slackGH d C G H β (fa s0) (fb s0) (fc s0) =
      dotK ((evalRowK d ka kb kc).map Prod.fst) (varsList d C G H β) ∧
    HasDerivAt (fun s => slackGH d C G H β (fa s) (fb s) (fc s))
      (dotK (evalRowDer d ka kb kc) (varsList d C G H β)) s0 := by
  have heq : (fun s => slackGH d C G H β (fa s) (fb s) (fc s)) =
      fun s => (List.zipWith (fun fn r => fn s * r) (basisFuncs d fa fb fc) (varsList d C G H β)).sum := by
    ext s; exact (basisFuncs_sum_eq_slackGH d C hC G H hG hH β fa fb fc s).symm
  rw [← basisFuncs_sum_eq_slackGH d C hC G H hG hH β fa fb fc s0, heq]
  exact list_zipWith_hasJet (varsList d C G H β) (basisFuncs_hasJet d ha hb hc)

lemma slackGH_eq_dot_evalRowVal (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ) (ka kb kc : KVal) :
    slackGH d C G H β ka.eval kb.eval kc.eval = dotK (evalRowVal d ka kb kc) (varsList d C G H β) :=
  (slackGH_hasJet d C hC G H hG hH β (hasJet_ofK 0 ka) (hasJet_ofK 0 kb) (hasJet_ofK 0 kc)).1

/-! ## 5. Linear algebra on dotK and certificate row builders -/

def evalRowZero (d : ℕ) : List KVal :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => ((0, 0) : KVal)
  cPart ++ gPart ++ hPart ++ bPart ++ [(0, 0)]

def vecAddK (a b : List KVal) : List KVal := List.zipWith KVal.add a b

def psdRowK (d kTarget : ℕ) (u : List KVal) : List KVal :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
        if k.1 = kTarget then
          ((u.getD i.1 (0, 0)).mul (u.getD j.1 (0, 0))).neg.smulQ (if i = j then 1 else 2)
        else (0, 0)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => ((0, 0) : KVal)
  cPart ++ gPart ++ hPart ++ bPart ++ [(0, 0)]

def ghRowK (d : ℕ) (isH : Bool) (v : List ℚ) : List KVal :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      if !isH then KVal.ofRat (-(v.getD i.1 0 * v.getD j.1 0) * (if i = j then 1 else 2))
      else (0, 0)
  let hPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      if isH then KVal.ofRat (-(v.getD i.1 0 * v.getD j.1 0) * (if i = j then 1 else 2))
      else (0, 0)
  let bPart := (List.finRange (2 * d + 1)).map fun _ => ((0, 0) : KVal)
  cPart ++ gPart ++ hPart ++ bPart ++ [(0, 0)]

def muRowK (d kTarget aTarget : ℕ) (w : List ℚ) : List KVal :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
        if k.1 = kTarget then
          let cval : ℚ :=
            if i = j then (if i.1 = aTarget then w.getD i.1 0 else 0)
            else if i.1 = aTarget then w.getD j.1 0
            else if j.1 = aTarget then w.getD i.1 0
            else 0
          KVal.ofRat (-cval)
        else (0, 0)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => ((0, 0) : KVal)
  cPart ++ gPart ++ hPart ++ bPart ++ [(0, 0)]

def constRowK (d : ℕ) (x : KVal) : List KVal :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => ((0, 0) : KVal)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => ((0, 0) : KVal)
  cPart ++ gPart ++ hPart ++ bPart ++ [x]

private lemma dotK_eq_zero_of_all (ks : List KVal) (rs : List ℝ)
    (h : ∀ x ∈ ks, x = (0, 0)) : dotK ks rs = 0 := by
  induction ks generalizing rs with
  | nil => simp [dotK]
  | cons x xs ih =>
    cases rs with
    | nil => simp [dotK]
    | cons r rs =>
      have hx : x = (0, 0) := h x (by simp)
      have hih := ih rs (fun y hy => h y (by simp [hy]))
      simp only [dotK] at hih ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons, hx, KVal.eval_zero, zero_mul, zero_add, hih]

lemma dotK_vecAddK (a b : List KVal) (vars : List ℝ) (hl : a.length = b.length) :
    dotK (vecAddK a b) vars = dotK a vars + dotK b vars := by
  induction a generalizing b vars with
  | nil => cases b with | nil => cases vars <;> simp [dotK, vecAddK] | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases vars with
      | nil => simp [dotK, vecAddK]
      | cons v vs =>
        simp only [vecAddK, List.zipWith_cons_cons, dotK, List.sum_cons, KVal.eval_add]
        have hih := ih ys vs hl
        simp only [dotK, vecAddK] at hih
        linarith

lemma dotK_smul (c : KVal) (a : List KVal) (vars : List ℝ) :
    dotK (a.map (KVal.mul c)) vars = c.eval * dotK a vars := by
  induction a generalizing vars with
  | nil => cases vars <;> simp [dotK]
  | cons x xs ih =>
    cases vars with
    | nil => simp [dotK]
    | cons v vs =>
      have hih := ih vs
      simp only [dotK] at hih ⊢
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, KVal.eval_mul, hih]
      ring

lemma dotK_5blocks (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (β : Fin (2 * d + 1) → ℝ)
    (cL gL hL bL eL : List KVal)
    (hc : cL.length = (varsC d C).length)
    (hg : gL.length = (varsMat (d - 4) G).length)
    (hh : hL.length = (varsMat (d - 4) H).length)
    (hb : bL.length = (varsB d β).length) :
    dotK (cL ++ gL ++ hL ++ bL ++ eL) (varsList d C G H β) =
      dotK cL (varsC d C) + dotK gL (varsMat (d - 4) G) +
      dotK hL (varsMat (d - 4) H) + dotK bL (varsB d β) + dotK eL [1] := by
  unfold varsList dotK
  rw [zipWith_append_eq _ (by simp [hc, hg, hh, hb])]
  rw [zipWith_append_eq _ (by simp [hc, hg, hh])]
  rw [zipWith_append_eq _ (by simp [hc, hg])]
  rw [zipWith_append_eq _ hc]
  simp only [List.sum_append]

lemma evalRowK_len (d : ℕ) (ja jb jc : DK) :
    (evalRowK d ja jb jc).length = (evalRowZero d).length := by
  unfold evalRowK evalRowZero; simp

lemma evalRowVal_len (d : ℕ) (a b c : KVal) : (evalRowVal d a b c).length = (evalRowZero d).length := by
  simp [evalRowVal, evalRowK_len]

lemma evalRowDer_len (d : ℕ) (ja jb jc : DK) : (evalRowDer d ja jb jc).length = (evalRowZero d).length := by
  simp [evalRowDer, evalRowK_len]

lemma psdRowK_len (d k : ℕ) (u : List KVal) : (psdRowK d k u).length = (evalRowZero d).length := by
  unfold psdRowK evalRowZero; simp

lemma ghRowK_len (d : ℕ) (isH : Bool) (v : List ℚ) : (ghRowK d isH v).length = (evalRowZero d).length := by
  unfold ghRowK evalRowZero; simp

lemma muRowK_len (d k a : ℕ) (w : List ℚ) : (muRowK d k a w).length = (evalRowZero d).length := by
  unfold muRowK evalRowZero; simp

lemma constRowK_len (d : ℕ) (x : KVal) : (constRowK d x).length = (evalRowZero d).length := by
  unfold constRowK evalRowZero
  simp

private lemma dotK_singleton (x : KVal) : dotK [x] [1] = x.eval := by
  unfold dotK
  rw [List.zipWith_cons_cons, List.zipWith_nil_left]
  simp

lemma dotK_constRowK (d : ℕ) (x : KVal) C G H β :
    dotK (constRowK d x) (varsList d C G H β) = x.eval := by
  unfold constRowK; dsimp only
  rw [dotK_5blocks d C G H β _ _ _ _ _
    (by unfold varsC; exact length_cBlock d _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by simp [varsB])]
  rw [dotK_eq_zero_of_all _ (varsC d C) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsMat (d - 4) G) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsMat (d - 4) H) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsB d β) (fun y hy => by
    simp only [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩; rfl)]
  rw [dotK_singleton]
  ring

lemma dotK_psdRowK (d kTarget : ℕ) (hk : kTarget < d + 1) (u : List KVal)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).PosSemidef) (G H β) :
    0 ≤ dotK (psdRowK d kTarget u) (varsList d C G H β) := by
  unfold psdRowK; dsimp only
  rw [dotK_5blocks d C G H β _ _ _ _ _
    (by unfold varsC; exact length_cBlock d _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by simp [varsB])]
  rw [dotK_eq_zero_of_all _ (varsMat (d - 4) G) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsMat (d - 4) H) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsB d β) (fun y hy => by
    simp only [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩; rfl)]
  rw [dotK_singleton, KVal.eval_zero]; simp only [add_zero]
  unfold dotK varsC
  rw [zipWith_flatMap_eq _ _ _ _ (fun k _ => length_flatMap_eq _ _ _ fun i _ => by simp), sum_flatMap_real]
  set kt : Fin (d + 1) := ⟨kTarget, hk⟩
  have hsingle : ∀ k : Fin (d + 1),
      (List.zipWith (fun (x : KVal) (r : ℝ) => x.eval * r)
        ((List.finRange (d - k.1 + 1)).flatMap fun i =>
          ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
            if k.1 = kTarget then ((u.getD i.1 (0, 0)).mul (u.getD j.1 (0, 0))).neg.smulQ (if i = j then 1 else 2)
            else (0, 0))
        ((List.finRange (d - k.1 + 1)).flatMap fun i =>
          ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum =
      if k = kt then
        (∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1),
          (u.getD i.1 (0, 0)).eval * (u.getD j.1 (0, 0)).eval * C k i j) else 0 := by
    intro k
    by_cases hkk : k = kt
    · subst hkk; simp only [show kt.1 = kTarget from rfl, ↓reduceIte]
      have hds := dot_upper_symm (fun i j => C kt i j)
        (fun i j => (u.getD i.1 (0, 0)).eval * (u.getD j.1 (0, 0)).eval)
        (fun i j => by simpa using (hC kt).1.apply i j) (fun i j => by ring)
      have hrew : (List.zipWith (fun (x : KVal) (r : ℝ) => x.eval * r)
          ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
            ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
              ((u.getD i.1 (0, 0)).mul (u.getD j.1 (0, 0))).neg.smulQ (if i = j then 1 else 2))
          ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
            ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C kt i j))).sum =
          -(List.zipWith (fun fn r => fn * r)
            ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
              ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
                ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * ((u.getD i.1 (0, 0)).eval * (u.getD j.1 (0, 0)).eval))
            ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
              ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C kt i j))).sum := by
        rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp), zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp)]
        rw [sum_flatMap_real, sum_flatMap_real, ← sum_neg_map_real]
        congr 1; apply List.map_congr_left; intro i _
        rw [zipWith_map_eq, zipWith_map_eq, ← sum_neg_map_real]
        congr 1; apply List.map_congr_left; intro j _
        by_cases hij : i = j <;> simp [hij]
      rw [hrew, hds]
      have hmul : (∑ i, ∑ j, C kt i j * ((u.getD i.1 (0, 0)).eval * (u.getD j.1 (0, 0)).eval)) =
          ∑ i, ∑ j, (u.getD i.1 (0, 0)).eval * (u.getD j.1 (0, 0)).eval * C kt i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    · have hk1 : k.1 ≠ kTarget := fun h => hkk (Fin.ext h)
      simp only [hkk, ↓reduceIte]
      exact dotK_eq_zero_of_all _ _ fun y hy => by
        simp only [List.mem_flatMap, List.mem_map] at hy
        rcases hy with ⟨i, _, j, _, rfl⟩; simp [hk1]
  have hmap : ((List.finRange (d + 1)).map fun k => (List.zipWith (fun (x : KVal) (r : ℝ) => x.eval * r)
      ((List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
          if k.1 = kTarget then ((u.getD i.1 (0, 0)).mul (u.getD j.1 (0, 0))).neg.smulQ (if i = j then 1 else 2)
          else (0, 0))
      ((List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum).sum =
      ∑ k : Fin (d + 1), if k = kt then
        (∑ i : Fin (d - kt.1 + 1), ∑ j : Fin (d - kt.1 + 1),
          (u.getD i.1 (0, 0)).eval * (u.getD j.1 (0, 0)).eval * C kt i j) else 0 := by
    rw [← sum_finRange_real]; congr 1; exact List.map_congr_left fun k _ => by
      by_cases hkk : k = kt
      · subst hkk; exact hsingle kt
      · have h0 := hsingle k; simpa only [hkk, ↓reduceIte] using h0
  rw [hmap, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  let uVec : Fin (d - kt.1 + 1) → ℝ := fun i => (u.getD i.1 (0, 0)).eval
  have hpsd := (hC kt).dotProduct_mulVec_nonneg uVec
  have hquad : star uVec ⬝ᵥ (C kt *ᵥ uVec) =
      ∑ i : Fin (d - kt.1 + 1), ∑ j : Fin (d - kt.1 + 1), uVec i * uVec j * C kt i j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma dotK_ghRowK (d : ℕ) (isH : Bool) (v : List ℚ)
    C (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hGsym : ∀ i j, G j i = G i j) (hHsym : ∀ i j, H j i = H i j)
    (hGpsd : ∀ u : Fin (d - 4) → ℝ, 0 ≤ ∑ i, ∑ j, u i * u j * G i j)
    (hHpsd : ∀ u : Fin (d - 4) → ℝ, 0 ≤ ∑ i, ∑ j, u i * u j * H i j)
    (β : Fin (2 * d + 1) → ℝ) :
    0 ≤ dotK (ghRowK d isH v) (varsList d C G H β) := by
  unfold ghRowK; dsimp only
  rw [dotK_5blocks d C G H β _ _ _ _ _
    (by unfold varsC; exact length_cBlock d _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by simp [varsB])]
  rw [dotK_eq_zero_of_all _ (varsC d C) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsB d β) (fun y hy => by
    simp only [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩; rfl)]
  rw [dotK_singleton, KVal.eval_zero]
  let vVec : Fin (d - 4) → ℝ := fun i => (v.getD i.1 0 : ℝ)
  cases isH
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [dotK_eq_zero_of_all _ (varsMat (d - 4) H) (fun y hy => by
      simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
    rw [zero_add, add_zero, add_zero]
    have hds := dot_upper_symm G (fun i j => vVec i * vVec j) hGsym (fun i j => by ring)
    have hrew : dotK ((List.finRange (d - 4)).flatMap fun i =>
        ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
          KVal.ofRat (-(v.getD i.1 0 * v.getD j.1 0) * (if i = j then 1 else 2))) (varsMat (d - 4) G) =
        -(List.zipWith (fun fn r => fn * r)
          ((List.finRange (d - 4)).flatMap fun i =>
            ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
              ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * (vVec i * vVec j))
          ((List.finRange (d - 4)).flatMap fun i =>
            ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j => -(G i j))).sum := by
      unfold dotK varsMat
      rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp), zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp)]
      rw [sum_flatMap_real, sum_flatMap_real, ← sum_neg_map_real]
      congr 1; apply List.map_congr_left; intro i _
      rw [zipWith_map_eq, zipWith_map_eq, ← sum_neg_map_real]
      congr 1; apply List.map_congr_left; intro j _
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, vVec, KVal.eval_ofRat, Rat.cast_neg, Rat.cast_mul, Rat.cast_one]; ring
      · simp only [hij, ↓reduceIte, vVec, KVal.eval_ofRat, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]; ring
    unfold varsMat at *; rw [hrew, hds]
    have hmul : (∑ i, ∑ j, G i j * (vVec i * vVec j)) = ∑ i, ∑ j, vVec i * vVec j * G i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith [hGpsd vVec]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dotK_eq_zero_of_all _ (varsMat (d - 4) G) (fun y hy => by
      simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
    rw [zero_add, zero_add, add_zero]
    have hds := dot_upper_symm H (fun i j => vVec i * vVec j) hHsym (fun i j => by ring)
    have hrew : dotK ((List.finRange (d - 4)).flatMap fun i =>
        ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
          KVal.ofRat (-(v.getD i.1 0 * v.getD j.1 0) * (if i = j then 1 else 2))) (varsMat (d - 4) H) =
        -(List.zipWith (fun fn r => fn * r)
          ((List.finRange (d - 4)).flatMap fun i =>
            ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
              ((if i = j then (1 : ℚ) else 2 : ℚ) : ℝ) * (vVec i * vVec j))
          ((List.finRange (d - 4)).flatMap fun i =>
            ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j => -(H i j))).sum := by
      unfold dotK varsMat
      rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp), zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp)]
      rw [sum_flatMap_real, sum_flatMap_real, ← sum_neg_map_real]
      congr 1; apply List.map_congr_left; intro i _
      rw [zipWith_map_eq, zipWith_map_eq, ← sum_neg_map_real]
      congr 1; apply List.map_congr_left; intro j _
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, vVec, KVal.eval_ofRat, Rat.cast_neg, Rat.cast_mul, Rat.cast_one]; ring
      · simp only [hij, ↓reduceIte, vVec, KVal.eval_ofRat, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]; ring
    unfold varsMat at *; rw [hrew, hds]
    have hmul : (∑ i, ∑ j, H i j * (vVec i * vVec j)) = ∑ i, ∑ j, vVec i * vVec j * H i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith [hHpsd vVec]

lemma sum_upper_mulVec_single {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : ∀ i j, M j i = M i j)
    (w : Fin n → ℝ) (a : Fin n) :
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j =>
        (if i = j then (if i = a then w i else 0)
         else if i = a then w j else if j = a then w i else 0) * M i j).sum =
      (M *ᵥ w) a := by
  rw [sum_flatMap_real]
  have hl : ((List.finRange n).map fun i =>
      (((List.finRange n).filter fun j => i.1 ≤ j.1).map fun j =>
        (if i = j then (if i = a then w i else 0)
         else if i = a then w j else if j = a then w i else 0) * M i j).sum).sum =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.1 ≤ j.1 then
          (if i = j then (if i = a then w i else 0)
           else if i = a then w j else if j = a then w i else 0) * M i j
        else 0 := by
    rw [← sum_finRange_real]; congr 1; apply List.map_congr_left; intro i _
    rw [sum_map_filter_real, sum_finRange_real]
    refine Finset.sum_congr rfl fun j _ => by by_cases h : i.1 ≤ j.1 <;> simp [h]
  rw [hl]
  have hsplit_i : ∀ i : Fin n,
      (∑ j : Fin n, if i.1 ≤ j.1 then
        (if i = j then (if i = a then w i else 0)
         else if i = a then w j else if j = a then w i else 0) * M i j else 0) =
      if i = a then (∑ j : Fin n, if a.1 ≤ j.1 then M a j * w j else 0)
      else if i.1 < a.1 then M a i * w i else 0 := by
    intro i
    by_cases hia : i = a
    · rw [hia]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hle : a.1 ≤ j.1
      · by_cases hij : a = j <;> simp [hle, hij, mul_comm]
      · simp [hle]
    · simp only [hia, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · by_cases hlt : i.1 < a.1
        · have hle : i.1 ≤ a.1 := hlt.le
          simp [hle, hlt, hia, hM a i, mul_comm]
        · have hle : ¬ (i.1 ≤ a.1) := fun h => hlt (lt_of_le_of_ne h (fun he => hia (Fin.ext he)))
          simp [hle, hlt]
      · intro j _ hja
        by_cases hle : i.1 ≤ j.1
        · by_cases hij : i = j
          · simp only [eq_true hle, eq_true hij, ↓reduceIte, zero_mul]
          · simp only [eq_true hle, eq_false hij, eq_false hja, ↓reduceIte, zero_mul]
        · simp [hle]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hsplit_i]
  have hsplit_sum : (∑ i : Fin n,
      if i = a then (∑ j : Fin n, if a.1 ≤ j.1 then M a j * w j else 0)
      else if i.1 < a.1 then M a i * w i else 0) =
      (∑ j : Fin n, if a.1 ≤ j.1 then M a j * w j else 0) +
      (∑ i : Fin n, if i.1 < a.1 then M a i * w i else 0) := by
    have heq : (fun i : Fin n => if i = a then (∑ j : Fin n, if a.1 ≤ j.1 then M a j * w j else 0)
        else if i.1 < a.1 then M a i * w i else 0) = fun i =>
        (if i = a then (∑ j : Fin n, if a.1 ≤ j.1 then M a j * w j else 0) else 0) +
        (if i.1 < a.1 then M a i * w i else 0) := by
      ext i; by_cases h : i = a <;> simp [h]
    rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hsplit_sum]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a.1 ≤ b.1
  · have hn : ¬ (b.1 < a.1) := by omega
    simp [h, hn]
  · have hlt : b.1 < a.1 := by omega
    simp [h, hlt]

lemma dotK_muRowK (d kTarget aTarget : ℕ) (hk : kTarget < d + 1)
    (ha : aTarget < d - kTarget + 1) (w : List ℚ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian) (G H β)
    (hzero : (C ⟨kTarget, hk⟩ *ᵥ (fun i : Fin (d - kTarget + 1) => (w.getD i.1 0 : ℝ))) ⟨aTarget, ha⟩ = 0) :
    dotK (muRowK d kTarget aTarget w) (varsList d C G H β) = 0 := by
  unfold muRowK; dsimp only
  rw [dotK_5blocks d C G H β _ _ _ _ _
    (by unfold varsC; exact length_cBlock d _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by unfold varsMat; exact length_triMat (d - 4) _ _)
    (by simp [varsB])]
  rw [dotK_eq_zero_of_all _ (varsMat (d - 4) G) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsMat (d - 4) H) (fun y hy => by
    simp only [List.mem_flatMap, List.mem_map] at hy; rcases hy with ⟨_, _, _, _, rfl⟩; rfl)]
  rw [dotK_eq_zero_of_all _ (varsB d β) (fun y hy => by
    simp only [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩; rfl)]
  rw [dotK_singleton, KVal.eval_zero]; simp only [add_zero]
  unfold dotK varsC
  rw [zipWith_flatMap_eq _ _ _ _ (fun k _ => length_flatMap_eq _ _ _ fun i _ => by simp), sum_flatMap_real]
  set kt : Fin (d + 1) := ⟨kTarget, hk⟩
  have hsingle : ∀ k : Fin (d + 1),
      (List.zipWith (fun (x : KVal) (r : ℝ) => x.eval * r)
        ((List.finRange (d - k.1 + 1)).flatMap fun i =>
          ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
            if k.1 = kTarget then
              KVal.ofRat (-(if i = j then (if i.1 = aTarget then w.getD i.1 0 else 0)
                            else if i.1 = aTarget then w.getD j.1 0
                            else if j.1 = aTarget then w.getD i.1 0
                            else 0))
            else (0, 0))
        ((List.finRange (d - k.1 + 1)).flatMap fun i =>
          ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum =
      if k = kt then (C kt *ᵥ fun i => (w.getD i.1 0 : ℝ)) ⟨aTarget, ha⟩ else 0 := by
    intro k
    by_cases hkk : k = kt
    · subst hkk
      have hk1 : kt.1 = kTarget := rfl
      simp only [hk1, ↓reduceIte]
      have hrew : (List.zipWith (fun (x : KVal) (r : ℝ) => x.eval * r)
          ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
            ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
              KVal.ofRat (-(if i = j then (if i.1 = aTarget then w.getD i.1 0 else 0)
                            else if i.1 = aTarget then w.getD j.1 0
                            else if j.1 = aTarget then w.getD i.1 0
                            else 0)))
          ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
            ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C kt i j))).sum =
          ((List.finRange (d - kt.1 + 1)).flatMap fun i =>
            ((List.finRange (d - kt.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
              (if i = j then (if i = ⟨aTarget, ha⟩ then (w.getD i.1 0 : ℝ) else 0)
               else if i = ⟨aTarget, ha⟩ then (w.getD j.1 0 : ℝ)
               else if j = ⟨aTarget, ha⟩ then (w.getD i.1 0 : ℝ)
               else 0) * C kt i j).sum := by
        rw [zipWith_flatMap_eq _ _ _ _ (fun i _ => by simp), sum_flatMap_real, sum_flatMap_real]
        congr 1; apply List.map_congr_left; intro i _
        rw [zipWith_map_eq]
        congr 1; apply List.map_congr_left; intro j _
        have hi : (i.1 = aTarget) = (i = ⟨aTarget, ha⟩) := propext ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
        have hj : (j.1 = aTarget) = (j = ⟨aTarget, ha⟩) := propext ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
        simp only [hi, hj, KVal.eval_ofRat, Rat.cast_neg, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero]
        ring
      rw [hrew, sum_upper_mulVec_single (C kt) (fun i j => by simpa using (hC kt).apply i j)
        (fun i => (w.getD i.1 0 : ℝ)) ⟨aTarget, ha⟩]
    · have hk1 : k.1 ≠ kTarget := fun h => hkk (Fin.ext h)
      simp only [hkk, ↓reduceIte]
      exact dotK_eq_zero_of_all _ _ fun y hy => by
        simp only [List.mem_flatMap, List.mem_map] at hy
        rcases hy with ⟨i, _, j, _, rfl⟩; simp [hk1]
  have hmap : ((List.finRange (d + 1)).map fun k => (List.zipWith (fun (x : KVal) (r : ℝ) => x.eval * r)
      ((List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
          if k.1 = kTarget then
            KVal.ofRat (-(if i = j then (if i.1 = aTarget then w.getD i.1 0 else 0)
                          else if i.1 = aTarget then w.getD j.1 0
                          else if j.1 = aTarget then w.getD i.1 0
                          else 0))
          else (0, 0))
      ((List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j => -(C k i j))).sum).sum =
      ∑ k : Fin (d + 1), if k = kt then (C kt *ᵥ fun i => (w.getD i.1 0 : ℝ)) ⟨aTarget, ha⟩ else 0 := by
    rw [← sum_finRange_real]; congr 1; exact List.map_congr_left fun k _ => hsingle k
  rw [hmap, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  exact hzero

lemma posSemidef_mulVec_eq_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosSemidef) (w : Fin n → ℝ) (hw : w ⬝ᵥ (C *ᵥ w) = 0) (a : Fin n) :
    (C *ᵥ w) a = 0 := by
  let e : Fin n → ℝ := fun i => if i = a then 1 else 0
  have hcol : C *ᵥ e = fun i => C i a := by
    ext i; simp only [Matrix.mulVec, dotProduct, e]
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (fun ha => absurd (Finset.mem_univ a) ha)]
    simp
  have hee : e ⬝ᵥ (C *ᵥ e) = C a a := by
    rw [hcol]; simp only [dotProduct, e]
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (fun ha => absurd (Finset.mem_univ a) ha)]
    simp
  have hdiag : 0 ≤ C a a := by
    have he := hC.dotProduct_mulVec_nonneg e
    rw [star_trivial, hee] at he
    exact he
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (C *ᵥ w) a + t ^ 2 * C a a := by
    intro t
    have hx := hC.dotProduct_mulVec_nonneg (w + t • e)
    have hexp : star (w + t • e) ⬝ᵥ (C *ᵥ (w + t • e)) =
        w ⬝ᵥ (C *ᵥ w) + 2 * t * (C *ᵥ w) a + t ^ 2 * C a a := by
      have hsym : e ⬝ᵥ (C *ᵥ w) = (C *ᵥ w) a := by
        simp only [dotProduct, e]
        rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (fun ha => absurd (Finset.mem_univ a) ha)]
        simp
      have hsym2 : w ⬝ᵥ (C *ᵥ e) = (C *ᵥ w) a := by
        rw [hcol]
        calc ∑ i : Fin n, w i * C i a
            = ∑ i : Fin n, C a i * w i := Finset.sum_congr rfl fun i _ => by rw [show C i a = C a i by simpa using hC.1.apply a i]; ring
          _ = (C *ᵥ w) a := by simp [Matrix.mulVec, dotProduct]
      calc star (w + t • e) ⬝ᵥ (C *ᵥ (w + t • e))
          = (w + t • e) ⬝ᵥ (C *ᵥ w + t • (C *ᵥ e)) := by simp [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = w ⬝ᵥ (C *ᵥ w) + t * (w ⬝ᵥ (C *ᵥ e)) + t * (e ⬝ᵥ (C *ᵥ w)) + t ^ 2 * (e ⬝ᵥ (C *ᵥ e)) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        _ = w ⬝ᵥ (C *ᵥ w) + 2 * t * (C *ᵥ w) a + t ^ 2 * C a a := by rw [hsym, hsym2, hee]; ring
    linarith
  have h0 := hquad (-((C *ᵥ w) a) / (C a a + 1))
  have hpos : (0 : ℝ) < C a a + 1 := by linarith
  have hmul := mul_nonneg h0 (pow_nonneg hpos.le 2)
  have hsim : (2 * (-((C *ᵥ w) a) / (C a a + 1)) * (C *ᵥ w) a +
      (-((C *ᵥ w) a) / (C a a + 1)) ^ 2 * C a a) * (C a a + 1) ^ 2 =
      -((C *ᵥ w) a) ^ 2 * (C a a + 2) := by
    field_simp [hpos.ne']; ring
  rw [hsim] at hmul
  nlinarith [sq_nonneg ((C *ᵥ w) a)]

/-! ## 6. Reference configuration, triangles, and derivative/tangent zeros -/

def refDotK (i j : Fin 8) : KVal :=
  match i.1, j.1 with
  | 0, 0 => ((1 : ℚ), (0 : ℚ))
  | 0, 1 => ((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ))
  | 0, 2 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 0, 3 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 0, 4 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 0, 5 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 0, 6 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 0, 7 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 1, 0 => ((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ))
  | 1, 1 => ((1 : ℚ), (0 : ℚ))
  | 1, 2 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 1, 3 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 1, 4 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 1, 5 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 1, 6 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 1, 7 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 2, 0 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 2, 1 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 2, 2 => ((1 : ℚ), (0 : ℚ))
  | 2, 3 => ((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ))
  | 2, 4 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 2, 5 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 2, 6 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 2, 7 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 3, 0 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 3, 1 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 3, 2 => ((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ))
  | 3, 3 => ((1 : ℚ), (0 : ℚ))
  | 3, 4 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 3, 5 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 3, 6 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 3, 7 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 4, 0 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 4, 1 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 4, 2 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 4, 3 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 4, 4 => ((1 : ℚ), (0 : ℚ))
  | 4, 5 => ((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ))
  | 4, 6 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 4, 7 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 5, 0 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 5, 1 => ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ))
  | 5, 2 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 5, 3 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 5, 4 => ((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ))
  | 5, 5 => ((1 : ℚ), (0 : ℚ))
  | 5, 6 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 5, 7 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 6, 0 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 6, 1 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 6, 2 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 6, 3 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 6, 4 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 6, 5 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 6, 6 => ((1 : ℚ), (0 : ℚ))
  | 6, 7 => ((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ))
  | 7, 0 => ((-9 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 7, 1 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 7, 2 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 7, 3 => ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ))
  | 7, 4 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 7, 5 => ((3 : ℚ) / (10 : ℚ), (0 : ℚ))
  | 7, 6 => ((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ))
  | 7, 7 => ((1 : ℚ), (0 : ℚ))
  | _, _ => (0, 0)

private lemma inner_xyz (x1 y1 z1 x2 y2 z2 : ℝ) :
    inner ℝ (xyz x1 y1 z1) (xyz x2 y2 z2) = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp [xyz, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private noncomputable def refS : ℝ := √((73 + √1729) / 200)
private noncomputable def refT : ℝ := √((73 - √1729) / 200)
private noncomputable def refU : ℝ := √(1 - (73 + √1729) / 200)
private noncomputable def refV : ℝ := √(1 - (73 - √1729) / 200)

private noncomputable def refVecXYZ (i : Fin 8) : ℝ × ℝ × ℝ :=
  match i.1 with
  | 0 => (refU, 0, refS)
  | 1 => (-refU, 0, refS)
  | 2 => (0, refV, refT)
  | 3 => (0, -refV, refT)
  | 4 => (0, refU, -refS)
  | 5 => (0, -refU, -refS)
  | 6 => (refV, 0, -refT)
  | 7 => (-refV, 0, -refT)
  | _ => (0, 0, 0)

private lemma cReference_eq_xyz (i : Fin 8) :
    cReference i = xyz (refVecXYZ i).1 (refVecXYZ i).2.1 (refVecXYZ i).2.2 := by
  fin_cases i <;> rfl

private lemma refSqrtFacts :
    refS ^ 2 = (73 + √1729) / 200 ∧
    refT ^ 2 = (73 - √1729) / 200 ∧
    refU ^ 2 = 1 - (73 + √1729) / 200 ∧
    refV ^ 2 = 1 - (73 - √1729) / 200 ∧
    refS * refS = (73 + √1729) / 200 ∧
    refT * refT = (73 - √1729) / 200 ∧
    refU * refU = 1 - (73 + √1729) / 200 ∧
    refV * refV = 1 - (73 - √1729) / 200 ∧
    refS * refT = 3 / 10 ∧
    refT * refS = 3 / 10 ∧
    refU * refV = 3 / 5 ∧
    refV * refU = 3 / 5 := by
  unfold refS refT refU refV
  have hA0 : (0 : ℝ) ≤ (73 + √1729) / 200 := by linarith [h1729_gt41]
  have h1A0 : (0 : ℝ) ≤ 1 - (73 + √1729) / 200 := by linarith [h1729_lt42]
  have hB0 : (0 : ℝ) ≤ (73 - √1729) / 200 := by linarith [h1729_lt42]
  have h1B0 : (0 : ℝ) ≤ 1 - (73 - √1729) / 200 := by linarith [h1729_gt41]
  have hAB : √((73 + √1729) / 200) * √((73 - √1729) / 200) = 3 / 10 := by
    rw [← Real.sqrt_mul hA0,
      show ((73 + √1729) / 200) * ((73 - √1729) / 200) = (3 / 10 : ℝ) ^ 2 by ring_nf; rw [h1729_sq]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have huv : √(1 - (73 + √1729) / 200) * √(1 - (73 - √1729) / 200) = 3 / 5 := by
    rw [← Real.sqrt_mul h1A0,
      show (1 - (73 + √1729) / 200) * (1 - (73 - √1729) / 200) = (3 / 5 : ℝ) ^ 2 by ring_nf; rw [h1729_sq]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2m : √((73 + √1729) / 200) * √((73 + √1729) / 200) = (73 + √1729) / 200 := Real.mul_self_sqrt hA0
  have ht2m : √((73 - √1729) / 200) * √((73 - √1729) / 200) = (73 - √1729) / 200 := Real.mul_self_sqrt hB0
  have hu2m : √(1 - (73 + √1729) / 200) * √(1 - (73 + √1729) / 200) = 1 - (73 + √1729) / 200 := Real.mul_self_sqrt h1A0
  have hv2m : √(1 - (73 - √1729) / 200) * √(1 - (73 - √1729) / 200) = 1 - (73 - √1729) / 200 := Real.mul_self_sqrt h1B0
  have hTS : √((73 - √1729) / 200) * √((73 + √1729) / 200) = 3 / 10 := (mul_comm _ _).trans hAB
  have hVU : √(1 - (73 - √1729) / 200) * √(1 - (73 + √1729) / 200) = 3 / 5 := (mul_comm _ _).trans huv
  refine ⟨Real.sq_sqrt hA0, Real.sq_sqrt hB0, Real.sq_sqrt h1A0, Real.sq_sqrt h1B0,
    hs2m, ht2m, hu2m, hv2m, hAB, hTS, huv, hVU⟩

private lemma refDot_0 (j : Fin 8) : inner ℝ (cReference 0) (cReference j) = (refDotK 0 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 0, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_1 (j : Fin 8) : inner ℝ (cReference 1) (cReference j) = (refDotK 1 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 1, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_2 (j : Fin 8) : inner ℝ (cReference 2) (cReference j) = (refDotK 2 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 2, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_3 (j : Fin 8) : inner ℝ (cReference 3) (cReference j) = (refDotK 3 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 3, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_4 (j : Fin 8) : inner ℝ (cReference 4) (cReference j) = (refDotK 4 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 4, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_5 (j : Fin 8) : inner ℝ (cReference 5) (cReference j) = (refDotK 5 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 5, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_6 (j : Fin 8) : inner ℝ (cReference 6) (cReference j) = (refDotK 6 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 6, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

private lemma refDot_7 (j : Fin 8) : inner ℝ (cReference 7) (cReference j) = (refDotK 7 j).eval := by
  rcases refSqrtFacts with ⟨hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU⟩
  rw [cReference_eq_xyz 7, cReference_eq_xyz j, inner_xyz]
  fin_cases j <;> (dsimp [refVecXYZ, refDotK, KVal.eval]; ring_nf; norm_num; linarith [hs2, ht2, hu2, hv2, hs2m, ht2m, hu2m, hv2m, hST, hTS, hUV, hVU])

lemma refDot_eq (i j : Fin 8) : inner ℝ (cReference i) (cReference j) = (refDotK i j).eval := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩
  · exact refDot_0 j
  · exact refDot_1 j
  · exact refDot_2 j
  · exact refDot_3 j
  · exact refDot_4 j
  · exact refDot_5 j
  · exact refDot_6 j
  · exact refDot_7 j
  · omega

def triK (t : Fin 10) : KVal × KVal × KVal :=
  match t with
  | ⟨0, _⟩ => (((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨1, _⟩ => (((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ)), ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ)), ((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ)))
  | ⟨2, _⟩ => (((-9 : ℚ) / (10 : ℚ), (0 : ℚ)), ((-27 : ℚ) / (100 : ℚ), (1 : ℚ) / (100 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨3, _⟩ => (((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨4, _⟩ => (((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨5, _⟩ => (((-9 : ℚ) / (10 : ℚ), (0 : ℚ)), ((-73 : ℚ) / (200 : ℚ), (-1 : ℚ) / (200 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨6, _⟩ => (((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨7, _⟩ => (((-9 : ℚ) / (10 : ℚ), (0 : ℚ)), ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨8, _⟩ => (((-9 : ℚ) / (10 : ℚ), (0 : ℚ)), ((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ)), ((3 : ℚ) / (10 : ℚ), (0 : ℚ)))
  | ⟨9, _⟩ => (((-27 : ℚ) / (100 : ℚ), (-1 : ℚ) / (100 : ℚ)), ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ)), ((-73 : ℚ) / (200 : ℚ), (1 : ℚ) / (200 : ℚ)))

def triCount (t : Fin 10) : ℕ :=
  match t with
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 8
  | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 4

def permTri {α : Type*} (p : Fin 6) (t : α × α × α) : α × α × α :=
  match p with
  | ⟨0, _⟩ => (t.1, t.2.1, t.2.2)
  | ⟨1, _⟩ => (t.2.1, t.1, t.2.2)
  | ⟨2, _⟩ => (t.1, t.2.2, t.2.1)
  | ⟨3, _⟩ => (t.2.2, t.1, t.2.1)
  | ⟨4, _⟩ => (t.2.1, t.2.2, t.1)
  | ⟨5, _⟩ => (t.2.2, t.2.1, t.1)

def refBucket (u v l : Fin 8) : Fin 10 × Fin 6 :=
  match u, v, l with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨4, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨5, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨6, _⟩ => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨7, _⟩ => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | ⟨0, _⟩, ⟨2, _⟩, ⟨4, _⟩ => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | ⟨0, _⟩, ⟨2, _⟩, ⟨5, _⟩ => (⟨5, by decide⟩, ⟨5, by decide⟩)
  | ⟨0, _⟩, ⟨2, _⟩, ⟨6, _⟩ => (⟨6, by decide⟩, ⟨4, by decide⟩)
  | ⟨0, _⟩, ⟨2, _⟩, ⟨7, _⟩ => (⟨7, by decide⟩, ⟨3, by decide⟩)
  | ⟨0, _⟩, ⟨3, _⟩, ⟨4, _⟩ => (⟨5, by decide⟩, ⟨5, by decide⟩)
  | ⟨0, _⟩, ⟨3, _⟩, ⟨5, _⟩ => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | ⟨0, _⟩, ⟨3, _⟩, ⟨6, _⟩ => (⟨6, by decide⟩, ⟨4, by decide⟩)
  | ⟨0, _⟩, ⟨3, _⟩, ⟨7, _⟩ => (⟨7, by decide⟩, ⟨3, by decide⟩)
  | ⟨0, _⟩, ⟨4, _⟩, ⟨5, _⟩ => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | ⟨0, _⟩, ⟨4, _⟩, ⟨6, _⟩ => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | ⟨0, _⟩, ⟨4, _⟩, ⟨7, _⟩ => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | ⟨0, _⟩, ⟨5, _⟩, ⟨6, _⟩ => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | ⟨0, _⟩, ⟨5, _⟩, ⟨7, _⟩ => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | ⟨0, _⟩, ⟨6, _⟩, ⟨7, _⟩ => (⟨8, by decide⟩, ⟨3, by decide⟩)
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | ⟨1, _⟩, ⟨2, _⟩, ⟨4, _⟩ => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩, ⟨2, _⟩, ⟨5, _⟩ => (⟨5, by decide⟩, ⟨5, by decide⟩)
  | ⟨1, _⟩, ⟨2, _⟩, ⟨6, _⟩ => (⟨7, by decide⟩, ⟨3, by decide⟩)
  | ⟨1, _⟩, ⟨2, _⟩, ⟨7, _⟩ => (⟨6, by decide⟩, ⟨4, by decide⟩)
  | ⟨1, _⟩, ⟨3, _⟩, ⟨4, _⟩ => (⟨5, by decide⟩, ⟨5, by decide⟩)
  | ⟨1, _⟩, ⟨3, _⟩, ⟨5, _⟩ => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩, ⟨3, _⟩, ⟨6, _⟩ => (⟨7, by decide⟩, ⟨3, by decide⟩)
  | ⟨1, _⟩, ⟨3, _⟩, ⟨7, _⟩ => (⟨6, by decide⟩, ⟨4, by decide⟩)
  | ⟨1, _⟩, ⟨4, _⟩, ⟨5, _⟩ => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩, ⟨4, _⟩, ⟨6, _⟩ => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩, ⟨4, _⟩, ⟨7, _⟩ => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩, ⟨5, _⟩, ⟨6, _⟩ => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩, ⟨5, _⟩, ⟨7, _⟩ => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩, ⟨6, _⟩, ⟨7, _⟩ => (⟨8, by decide⟩, ⟨2, by decide⟩)
  | ⟨2, _⟩, ⟨3, _⟩, ⟨4, _⟩ => (⟨8, by decide⟩, ⟨4, by decide⟩)
  | ⟨2, _⟩, ⟨3, _⟩, ⟨5, _⟩ => (⟨8, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩, ⟨3, _⟩, ⟨6, _⟩ => (⟨9, by decide⟩, ⟨0, by decide⟩)
  | ⟨2, _⟩, ⟨3, _⟩, ⟨7, _⟩ => (⟨9, by decide⟩, ⟨0, by decide⟩)
  | ⟨2, _⟩, ⟨4, _⟩, ⟨5, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | ⟨2, _⟩, ⟨4, _⟩, ⟨6, _⟩ => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩, ⟨4, _⟩, ⟨7, _⟩ => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩, ⟨5, _⟩, ⟨6, _⟩ => (⟨7, by decide⟩, ⟨0, by decide⟩)
  | ⟨2, _⟩, ⟨5, _⟩, ⟨7, _⟩ => (⟨7, by decide⟩, ⟨0, by decide⟩)
  | ⟨2, _⟩, ⟨6, _⟩, ⟨7, _⟩ => (⟨9, by decide⟩, ⟨4, by decide⟩)
  | ⟨3, _⟩, ⟨4, _⟩, ⟨5, _⟩ => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩, ⟨4, _⟩, ⟨6, _⟩ => (⟨7, by decide⟩, ⟨0, by decide⟩)
  | ⟨3, _⟩, ⟨4, _⟩, ⟨7, _⟩ => (⟨7, by decide⟩, ⟨0, by decide⟩)
  | ⟨3, _⟩, ⟨5, _⟩, ⟨6, _⟩ => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | ⟨3, _⟩, ⟨5, _⟩, ⟨7, _⟩ => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | ⟨3, _⟩, ⟨6, _⟩, ⟨7, _⟩ => (⟨9, by decide⟩, ⟨4, by decide⟩)
  | ⟨4, _⟩, ⟨5, _⟩, ⟨6, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨4, _⟩, ⟨5, _⟩, ⟨7, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨4, _⟩, ⟨6, _⟩, ⟨7, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | ⟨5, _⟩, ⟨6, _⟩, ⟨7, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | _, _, _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

def canonWitness (t : Fin 10) : Fin 8 × Fin 8 × Fin 8 × Fin 6 :=
  match t with
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨3, by decide⟩)
  | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩)
  | ⟨4, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | ⟨5, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩)
  | ⟨6, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨3, by decide⟩)
  | ⟨7, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩)
  | ⟨8, _⟩ => (⟨0, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩)
  | ⟨9, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩)

def allTriples8 : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun u =>
    ((List.finRange 8).filter fun v => u.1 < v.1).flatMap fun v =>
      ((List.finRange 8).filter fun l => v.1 < l.1).map fun l => (u, v, l)

def detK (a b c : KVal) : KVal :=
  ((((KVal.ofRat 1).add (KVal.smulQ 2 ((a.mul b).mul c))).sub (a.pow 2)).sub (b.pow 2)).sub (c.pow 2)

lemma detK_eval (a b c : KVal) :
    (detK a b c).eval = 1 + 2 * a.eval * b.eval * c.eval - a.eval ^ 2 - b.eval ^ 2 - c.eval ^ 2 := by
  simp [detK]; ring

def kInDom (a b c : KVal) : Bool :=
  (a.sub (KVal.ofRat (-1))).isNonneg && ((KVal.ofRat (3 / 10)).sub a).isNonneg &&
  (b.sub (KVal.ofRat (-1))).isNonneg && ((KVal.ofRat (3 / 10)).sub b).isNonneg &&
  (c.sub (KVal.ofRat (-1))).isNonneg && ((KVal.ofRat (3 / 10)).sub c).isNonneg &&
  (detK a b c).isNonneg

lemma triDom_of_kInDom {a b c : KVal} (h : kInDom a b c = true) :
    cTriangleDomain a.eval b.eval c.eval := by
  unfold kInDom at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hdet⟩
  have h1 := KVal.eval_nonneg_of_isNonneg ha1
  have h2 := KVal.eval_nonneg_of_isNonneg ha2
  have h3 := KVal.eval_nonneg_of_isNonneg hb1
  have h4 := KVal.eval_nonneg_of_isNonneg hb2
  have h5 := KVal.eval_nonneg_of_isNonneg hc1
  have h6 := KVal.eval_nonneg_of_isNonneg hc2
  have h7 := KVal.eval_nonneg_of_isNonneg hdet
  simp only [KVal.eval_sub, KVal.eval_ofRat] at h1 h2 h3 h4 h5 h6
  push_cast at h1 h3 h5
  rw [detK_eval] at h7
  unfold cTriangleDomain
  have h03 : (0.3 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  rw [h03]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith⟩

lemma triList_dom_ok :
    ((List.finRange 10).all fun t => kInDom (triK t).1 (triK t).2.1 (triK t).2.2) = true := by
  decide +kernel

lemma triK_domain (t : Fin 10) :
    cTriangleDomain (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval :=
  triDom_of_kInDom ((List.all_eq_true.mp triList_dom_ok) t (List.mem_finRange t))

lemma cTriangleDomain_perm (p : Fin 6) {a b c : ℝ} (h : cTriangleDomain a b c) :
    cTriangleDomain (permTri p (a, b, c)).1 (permTri p (a, b, c)).2.1 (permTri p (a, b, c)).2.2 := by
  rcases h with ⟨ha, hb, hc, hdet⟩
  fin_cases p <;> simp only [permTri] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> try assumption
  all_goals exact hdet.trans_eq (by ring)

lemma refBucket_ok :
    (allTriples8.all fun t =>
      let b := refBucket t.1 t.2.1 t.2.2
      permTri b.2 (triK b.1) == (refDotK t.1 t.2.1, refDotK t.1 t.2.2, refDotK t.2.1 t.2.2)) = true := by
  decide +kernel

lemma triCount_ok :
    ((List.finRange 10).all fun t =>
      (allTriples8.countP fun x => (refBucket x.1 x.2.1 x.2.2).1 == t) == triCount t) = true := by
  decide +kernel

lemma canonWitness_ok :
    ((List.finRange 10).all fun t =>
      let w := canonWitness t
      decide (w.1.1 < w.2.1.1) && decide (w.2.1.1 < w.2.2.1.1) &&
      (permTri w.2.2.2 (refDotK w.1 w.2.1, refDotK w.1 w.2.2.1, refDotK w.2.1 w.2.2.1) == triK t)) = true := by
  decide +kernel

lemma constTriSum_ok :
    (((List.finRange 10).map fun t =>
      let p := triK t
      ((((p.1.mul p.1).add (p.2.1.mul p.2.1)).add (p.2.2.mul p.2.2)).smulQ (1 / 6) |>.sub
        (KVal.ofRat (16787 / 140000))).smulQ (triCount t)).foldl KVal.add (0, 0) == (0, 0)) = true := by
  decide +kernel

private lemma foldl_KVal_add_eval (xs : List KVal) (init : KVal) :
    (xs.foldl KVal.add init).eval = init.eval + (xs.map KVal.eval).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, KVal.eval_add, List.map_cons, List.sum_cons]
    ring

private lemma sum_map_countP_10 {α : Type*} (l : List α) (f : α → Fin 10) (g : Fin 10 → ℝ) :
    (l.map fun x => g (f x)).sum = ∑ t : Fin 10, ((l.countP fun x => f x == t : ℕ) : ℝ) * g t := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    have hsplit : (∑ t : Fin 10,
        (((xs.countP fun y => f y == t) + (if (f x == t) = true then 1 else 0) : ℕ) : ℝ) * g t) =
        (∑ t : Fin 10, ((xs.countP fun y => f y == t : ℕ) : ℝ) * g t) +
        (∑ t : Fin 10, if f x = t then g t else 0) := by
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : f x = t <;> simp [h]
    rw [hsplit, Finset.sum_ite_eq]
    simp; ring

lemma cTriangles_eq_allTriples8 (F : ℝ → ℝ → ℝ → ℝ) (X : Points 8) :
    cTriangles F X = (allTriples8.map fun t =>
      F (inner ℝ (X t.1) (X t.2.1)) (inner ℝ (X t.1) (X t.2.2)) (inner ℝ (X t.2.1) (X t.2.2))).sum := by
  unfold cTriangles allTriples8
  rw [← sum_finRange_real, List.map_flatMap, sum_flatMap_real]
  congr 1; apply List.map_congr_left; intro u _
  rw [Finset.sum_filter, ← sum_finRange_real, List.map_flatMap, sum_flatMap_real, sum_map_filter_real]
  congr 1; apply List.map_congr_left; intro v _
  by_cases huv : u.1 < v.1
  · have huv' : u < v := huv
    simp only [huv', huv, decide_true, ↓reduceIte, List.map_map, Function.comp_def,
      Finset.sum_filter, sum_map_filter_real, ← sum_finRange_real]
    congr 1; apply List.map_congr_left; intro l _
    by_cases hvl : v.1 < l.1
    · have hvl' : v < l := hvl
      simp only [hvl', hvl, decide_true, ↓reduceIte]
    · have hvl' : ¬ v < l := hvl
      simp only [hvl', hvl, decide_false, ↓reduceIte, Bool.false_eq_true]
  · have huv' : ¬ u < v := huv
    simp only [huv', huv, decide_false, ↓reduceIte, Bool.false_eq_true]

lemma permTri_invar {F : ℝ → ℝ → ℝ → ℝ}
    (hab : ∀ a b c, F b a c = F a b c) (hbc : ∀ a b c, F a c b = F a b c)
    (p : Fin 6) (a b c : ℝ) :
    F (permTri p (a, b, c)).1 (permTri p (a, b, c)).2.1 (permTri p (a, b, c)).2.2 = F a b c := by
  rcases p with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · exact rfl
  · exact hab _ _ _
  · exact hbc _ _ _
  · exact (hab a c b).trans (hbc a b c)
  · exact (hbc b a c).trans (hab a b c)
  · exact (hab b c a).trans ((hbc b a c).trans (hab a b c))
  · omega

private lemma permTri_KVal_eval (p : Fin 6) (t : KVal × KVal × KVal) :
    (permTri p t).1.eval = (permTri p (t.1.eval, t.2.1.eval, t.2.2.eval)).1 ∧
    (permTri p t).2.1.eval = (permTri p (t.1.eval, t.2.1.eval, t.2.2.eval)).2.1 ∧
    (permTri p t).2.2.eval = (permTri p (t.1.eval, t.2.1.eval, t.2.2.eval)).2.2 := by
  rcases p with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · omega

lemma cTriangles_ref_eq_triSum {F : ℝ → ℝ → ℝ → ℝ}
    (hab : ∀ a b c, F b a c = F a b c) (hbc : ∀ a b c, F a c b = F a b c) :
    cTriangles F cReference = ∑ t : Fin 10, (triCount t : ℝ) * F (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval := by
  rw [cTriangles_eq_allTriples8]
  have hmap : (allTriples8.map fun x =>
      F (inner ℝ (cReference x.1) (cReference x.2.1)) (inner ℝ (cReference x.1) (cReference x.2.2))
        (inner ℝ (cReference x.2.1) (cReference x.2.2))) =
      allTriples8.map fun x =>
        F (triK (refBucket x.1 x.2.1 x.2.2).1).1.eval (triK (refBucket x.1 x.2.1 x.2.2).1).2.1.eval
          (triK (refBucket x.1 x.2.1 x.2.2).1).2.2.eval := by
    apply List.map_congr_left
    intro x hx
    rw [refDot_eq, refDot_eq, refDot_eq]
    have hok := (List.all_eq_true.mp refBucket_ok) x hx
    simp only [beq_iff_eq] at hok
    have hok1 : (permTri (refBucket x.1 x.2.1 x.2.2).2 (triK (refBucket x.1 x.2.1 x.2.2).1)).1 = refDotK x.1 x.2.1 := congrArg Prod.fst hok
    have hok2 : (permTri (refBucket x.1 x.2.1 x.2.2).2 (triK (refBucket x.1 x.2.1 x.2.2).1)).2.1 = refDotK x.1 x.2.2 := congrArg (fun p => p.2.1) hok
    have hok3 : (permTri (refBucket x.1 x.2.1 x.2.2).2 (triK (refBucket x.1 x.2.1 x.2.2).1)).2.2 = refDotK x.2.1 x.2.2 := congrArg (fun p => p.2.2) hok
    rw [← hok1, ← hok2, ← hok3, (permTri_KVal_eval _ _).1, (permTri_KVal_eval _ _).2.1, (permTri_KVal_eval _ _).2.2]
    exact permTri_invar hab hbc _ _ _ _
  rw [hmap, sum_map_countP_10 allTriples8 (fun x => (refBucket x.1 x.2.1 x.2.2).1)
    (fun t => F (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcnt := (List.all_eq_true.mp triCount_ok) t (List.mem_finRange t)
  simp only [beq_iff_eq] at hcnt
  rw [hcnt]

def mkEntry (k i j : ℕ) : KVal :=
  ((List.finRange 10).map fun t =>
    let p := triK t
    ((kerJetK k i j (DK.ofK p.1) (DK.ofK p.2.1) (DK.ofK p.2.2)).1.smulQ (triCount t))).foldl KVal.add (0, 0)

lemma mkEntry_eval (k i j : ℕ) :
    (mkEntry k i j).eval = cTriangles (cKernelPair k i j) cReference := by
  rw [cTriangles_ref_eq_triSum]
  · unfold mkEntry
    rw [foldl_KVal_add_eval, KVal.eval_zero, zero_add, List.map_map, Function.comp_def, ← sum_finRange_real]
    congr 1; apply List.map_congr_left; intro t _
    dsimp only
    have hjet := (kerJetK_hasJet k i j (hasJet_ofK 0 (triK t).1) (hasJet_ofK 0 (triK t).2.1) (hasJet_ofK 0 (triK t).2.2)).hv
    rw [cKernelPair_eq_kerReal, KVal.eval_smulQ, hjet]
    simp
  · intro a b c; rw [cKernelPair_eq_kerReal, cKernelPair_eq_kerReal, kerReal_swap_ab]
  · intro a b c; rw [cKernelPair_eq_kerReal, cKernelPair_eq_kerReal, kerReal_swap_bc]

def wDataCheck (d : ℕ) (wData : List (List (ℚ × List ℚ))) : Bool :=
  (wData.length == d + 1) &&
  (List.finRange (d + 1)).all fun k =>
    let blk := wData.getD k.1 []
    (blk.all fun pw => decide (0 < pw.1) && (pw.2.length == d - k.1 + 1)) &&
    (List.finRange (d - k.1 + 1)).all fun i =>
      (List.finRange (d - k.1 + 1)).all fun j =>
        mkEntry k.1 i.1 j.1 == KVal.ofRat (blk.foldl (fun s pw => s + pw.1 * pw.2.getD i.1 0 * pw.2.getD j.1 0) 0)

private lemma foldl_rat_sum {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    ((l.foldl (fun s x => s + f x) init : ℚ) : ℝ) = (init : ℝ) + (l.map fun x => (f x : ℝ)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, Rat.cast_add, List.map_cons, List.sum_cons]; ring

/-! ## 7. M871+M872+M873 consequences on cReference, derivatives, tangents -/

private lemma cTriDom_ev_0 {a0 b0 c0 : ℝ}
    (ha : a0 ∈ Set.Ioo (-1 : ℝ) 0.3) (hb : b0 ∈ Set.Icc (-1 : ℝ) 0.3) (hc : c0 ∈ Set.Icc (-1 : ℝ) 0.3)
    (hdet : 0 < 1 + 2 * a0 * b0 * c0 - a0 ^ 2 - b0 ^ 2 - c0 ^ 2) :
    ∀ᶠ t in nhds a0, cTriangleDomain t b0 c0 := by
  have hIoo : ∀ᶠ t in nhds a0, t ∈ Set.Ioo (-1 : ℝ) 0.3 := isOpen_Ioo.eventually_mem ha
  have hcont : ContinuousAt (fun t => 1 + 2 * t * b0 * c0 - t ^ 2 - b0 ^ 2 - c0 ^ 2) a0 := by fun_prop
  have hpos := hcont.eventually ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hdet)
  filter_upwards [hIoo, hpos] with t ht htd
  exact ⟨⟨ht.1.le, ht.2.le⟩, hb, hc, htd.le⟩

lemma interior_deriv_zero_0 (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ)
    (hdom : ∀ a b c : ℝ, cTriangleDomain a b c → 0 ≤ slackGH d C G H β a b c)
    (a0 b0 c0 : ℝ) (ha : a0 ∈ Set.Ioo (-1 : ℝ) 0.3)
    (hb : b0 ∈ Set.Icc (-1 : ℝ) 0.3) (hc : c0 ∈ Set.Icc (-1 : ℝ) 0.3)
    (hdet : 0 < 1 + 2 * a0 * b0 * c0 - a0 ^ 2 - b0 ^ 2 - c0 ^ 2)
    (hzero : slackGH d C G H β a0 b0 c0 = 0)
    (ka : KVal) (hka : ka.eval = a0) (kb : KVal) (hkb : kb.eval = b0) (kc : KVal) (hkc : kc.eval = c0) :
    dotK (evalRowDer d (ka, (1, 0)) (DK.ofK kb) (DK.ofK kc)) (varsList d C G H β) = 0 := by
  have hev_dom : ∀ᶠ t in nhds a0, cTriangleDomain t b0 c0 := cTriDom_ev_0 ha hb hc hdet
  have hmin : IsLocalMin (fun t => slackGH d C G H β t b0 c0) a0 := by
    filter_upwards [hev_dom] with t ht
    rw [hzero]
    exact hdom t b0 c0 ht
  have hja : HasJet a0 id (ka, (1, 0)) := ⟨hka.symm, by simpa [KVal.eval] using hasDerivAt_id a0⟩
  have hjb : HasJet a0 (fun _ => b0) (DK.ofK kb) := ⟨hkb.symm, by simpa [DK.ofK] using hasDerivAt_const a0 b0⟩
  have hjc : HasJet a0 (fun _ => c0) (DK.ofK kc) := ⟨hkc.symm, by simpa [DK.ofK] using hasDerivAt_const a0 c0⟩
  exact hmin.hasDerivAt_eq_zero (slackGH_hasJet d C hC G H hG hH β hja hjb hjc).2

lemma interior_deriv_zero_1 (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ)
    (hdom : ∀ a b c : ℝ, cTriangleDomain a b c → 0 ≤ slackGH d C G H β a b c)
    (a0 b0 c0 : ℝ) (ha : a0 ∈ Set.Icc (-1 : ℝ) 0.3)
    (hb : b0 ∈ Set.Ioo (-1 : ℝ) 0.3) (hc : c0 ∈ Set.Icc (-1 : ℝ) 0.3)
    (hdet : 0 < 1 + 2 * a0 * b0 * c0 - a0 ^ 2 - b0 ^ 2 - c0 ^ 2)
    (hzero : slackGH d C G H β a0 b0 c0 = 0)
    (ka : KVal) (hka : ka.eval = a0) (kb : KVal) (hkb : kb.eval = b0) (kc : KVal) (hkc : kc.eval = c0) :
    dotK (evalRowDer d (DK.ofK ka) (kb, (1, 0)) (DK.ofK kc)) (varsList d C G H β) = 0 := by
  have hev_dom : ∀ᶠ t in nhds b0, cTriangleDomain a0 t c0 :=
    (cTriDom_ev_0 hb ha hc (by linear_combination hdet)).mono fun t ht => ⟨ht.2.1, ht.1, ht.2.2.1, by linear_combination ht.2.2.2⟩
  have hmin : IsLocalMin (fun t => slackGH d C G H β a0 t c0) b0 := by
    filter_upwards [hev_dom] with t ht
    rw [hzero]
    exact hdom a0 t c0 ht
  have hja : HasJet b0 (fun _ => a0) (DK.ofK ka) := ⟨hka.symm, by simpa [DK.ofK] using hasDerivAt_const b0 a0⟩
  have hjb : HasJet b0 id (kb, (1, 0)) := ⟨hkb.symm, by simpa [KVal.eval] using hasDerivAt_id b0⟩
  have hjc : HasJet b0 (fun _ => c0) (DK.ofK kc) := ⟨hkc.symm, by simpa [DK.ofK] using hasDerivAt_const b0 c0⟩
  exact hmin.hasDerivAt_eq_zero (slackGH_hasJet d C hC G H hG hH β hja hjb hjc).2

lemma interior_deriv_zero_2 (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ)
    (hdom : ∀ a b c : ℝ, cTriangleDomain a b c → 0 ≤ slackGH d C G H β a b c)
    (a0 b0 c0 : ℝ) (ha : a0 ∈ Set.Icc (-1 : ℝ) 0.3)
    (hb : b0 ∈ Set.Icc (-1 : ℝ) 0.3) (hc : c0 ∈ Set.Ioo (-1 : ℝ) 0.3)
    (hdet : 0 < 1 + 2 * a0 * b0 * c0 - a0 ^ 2 - b0 ^ 2 - c0 ^ 2)
    (hzero : slackGH d C G H β a0 b0 c0 = 0)
    (ka : KVal) (hka : ka.eval = a0) (kb : KVal) (hkb : kb.eval = b0) (kc : KVal) (hkc : kc.eval = c0) :
    dotK (evalRowDer d (DK.ofK ka) (DK.ofK kb) (kc, (1, 0))) (varsList d C G H β) = 0 := by
  have hev_dom : ∀ᶠ t in nhds c0, cTriangleDomain a0 b0 t :=
    (cTriDom_ev_0 hc hb ha (by linear_combination hdet)).mono fun t ht => ⟨ht.2.2.1, ht.2.1, ht.1, by linear_combination ht.2.2.2⟩
  have hmin : IsLocalMin (fun t => slackGH d C G H β a0 b0 t) c0 := by
    filter_upwards [hev_dom] with t ht
    rw [hzero]
    exact hdom a0 b0 t ht
  have hja : HasJet c0 (fun _ => a0) (DK.ofK ka) := ⟨hka.symm, by simpa [DK.ofK] using hasDerivAt_const c0 a0⟩
  have hjb : HasJet c0 (fun _ => b0) (DK.ofK kb) := ⟨hkb.symm, by simpa [DK.ofK] using hasDerivAt_const c0 b0⟩
  have hjc : HasJet c0 id (kc, (1, 0)) := ⟨hkc.symm, by simpa [KVal.eval] using hasDerivAt_id c0⟩
  exact hmin.hasDerivAt_eq_zero (slackGH_hasJet d C hC G H hG hH β hja hjb hjc).2

lemma tan01_deriv_zero (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ)
    (hC : ∀ k, (C k).IsHermitian)
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hG : ∀ i j, G j i = G i j) (hH : ∀ i j, H j i = H i j)
    (β : Fin (2 * d + 1) → ℝ)
    (hdom : ∀ a b c : ℝ, cTriangleDomain a b c → 0 ≤ slackGH d C G H β a b c)
    (ka kb kc : KVal)
    (ha : ka.eval ∈ Set.Ioo (-1 : ℝ) 0.3) (hb : kb.eval ∈ Set.Ioo (-1 : ℝ) 0.3)
    (hc : kc.eval ∈ Set.Icc (-1 : ℝ) 0.3)
    (hdet0 : 1 + 2 * ka.eval * kb.eval * kc.eval - ka.eval ^ 2 - kb.eval ^ 2 - kc.eval ^ 2 = 0)
    (hlt : ka.eval < kb.eval * kc.eval)
    (hzero : slackGH d C G H β ka.eval kb.eval kc.eval = 0) :
    let detA := KVal.smulQ 2 ((kb.mul kc).sub ka)
    let negDetB := KVal.smulQ 2 (kb.sub (ka.mul kc))
    dotK (evalRowDer d (ka, negDetB) (kb, detA) (DK.ofK kc)) (varsList d C G H β) = 0 := by
  intro detA negDetB
  set a0 := ka.eval; set b0 := kb.eval; set c0 := kc.eval
  have h_bca_pos : 0 < b0 * c0 - a0 := sub_pos.mpr hlt
  have hg0 : (1 - b0 ^ 2) * (1 - c0 ^ 2) = (b0 * c0 - a0) ^ 2 := by linarith
  have hg0_pos : 0 < (1 - b0 ^ 2) * (1 - c0 ^ 2) := by rw [hg0]; positivity
  let βfn : ℝ → ℝ := fun s => b0 + detA.eval * s
  let gfn : ℝ → ℝ := fun s => (1 - βfn s ^ 2) * (1 - c0 ^ 2)
  let αfn : ℝ → ℝ := fun s => βfn s * c0 - √(gfn s)
  have hα0 : αfn 0 = a0 := by
    dsimp [αfn, gfn, βfn]
    simp only [mul_zero, add_zero]
    rw [hg0, Real.sqrt_sq h_bca_pos.le]
    ring
  have hβ0 : βfn 0 = b0 := by simp [βfn]
  have hcont_β : Continuous βfn := by fun_prop
  have hcont_α : Continuous αfn := by fun_prop
  have hev_dom : ∀ᶠ s in nhds (0 : ℝ), cTriangleDomain (αfn s) (βfn s) c0 := by
    have ha_ev : ∀ᶠ s in nhds (0 : ℝ), αfn s ∈ Set.Ioo (-1 : ℝ) 0.3 :=
      ((isOpen_Ioo : IsOpen (Set.Ioo (-1 : ℝ) 0.3)).preimage hcont_α).mem_nhds (by simp only [Set.mem_preimage, hα0]; exact ha)
    have hb_ev : ∀ᶠ s in nhds (0 : ℝ), βfn s ∈ Set.Ioo (-1 : ℝ) 0.3 :=
      ((isOpen_Ioo : IsOpen (Set.Ioo (-1 : ℝ) 0.3)).preimage hcont_β).mem_nhds (by simp only [Set.mem_preimage, hβ0]; exact hb)
    have hg_ev : ∀ᶠ s in nhds (0 : ℝ), 0 ≤ gfn s := by
      have hcont_g : Continuous gfn := by fun_prop
      have hg0R : (0 : ℝ) < gfn 0 := by dsimp only [gfn]; rw [hβ0]; exact hg0_pos
      have hpo : ∀ᶠ s in nhds (0 : ℝ), 0 < gfn s :=
        ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage hcont_g).mem_nhds hg0R
      exact hpo.mono fun s hs => hs.le
    filter_upwards [ha_ev, hb_ev, hg_ev] with s hsa hsb hsg
    refine ⟨⟨hsa.1.le, hsa.2.le⟩, ⟨hsb.1.le, hsb.2.le⟩, hc, ?_⟩
    have hdet_id : 1 + 2 * αfn s * βfn s * c0 - αfn s ^ 2 - βfn s ^ 2 - c0 ^ 2 =
        gfn s - (√(gfn s)) ^ 2 := by dsimp [αfn, gfn]; ring
    rw [hdet_id, Real.sq_sqrt hsg, sub_self]
  have hmin : IsLocalMin (fun s => slackGH d C G H β (αfn s) (βfn s) c0) 0 := by
    filter_upwards [hev_dom] with s hs
    have hz0 : slackGH d C G H β (αfn 0) (βfn 0) c0 = 0 := by rw [hα0, hβ0, hzero]
    rw [hz0]
    exact hdom (αfn s) (βfn s) c0 hs
  have hd_β : HasDerivAt βfn detA.eval 0 :=
    (((hasDerivAt_id 0).const_mul detA.eval).const_add b0).congr_deriv (by ring)
  have hd_g : HasDerivAt gfn (-2 * b0 * detA.eval * (1 - c0 ^ 2)) 0 := by
    have h1 := ((hasDerivAt_const 0 (1 : ℝ)).sub (hd_β.pow 2)).mul_const (1 - c0 ^ 2)
    refine h1.congr_deriv ?_
    simp [hβ0]
  have hd_sqrt : HasDerivAt (fun s => √(gfn s)) ((-2 * b0 * detA.eval * (1 - c0 ^ 2)) / (2 * (b0 * c0 - a0))) 0 := by
    have hg0_ne : gfn 0 ≠ 0 := by dsimp only [gfn]; rw [hβ0]; exact hg0_pos.ne'
    have hsqrt := hd_g.sqrt hg0_ne
    refine hsqrt.congr_deriv ?_
    simp only [gfn, hβ0, hg0, Real.sqrt_sq h_bca_pos.le]
  have hd_α : HasDerivAt αfn negDetB.eval 0 := by
    have hsub := (hd_β.mul_const c0).sub hd_sqrt
    refine hsub.congr_deriv ?_
    have hdetA_eq : detA.eval = 2 * (b0 * c0 - a0) := by simp [detA, a0, b0, c0]
    have hnegB_eq : negDetB.eval = 2 * (b0 - a0 * c0) := by simp [negDetB, a0, b0, c0]
    rw [hdetA_eq, hnegB_eq]
    field_simp [h_bca_pos.ne']
    ring
  have hja : HasJet 0 αfn (ka, negDetB) := ⟨hα0, hd_α⟩
  have hjb : HasJet 0 βfn (kb, detA) := ⟨hβ0, hd_β⟩
  have hjc : HasJet 0 (fun _ => c0) (DK.ofK kc) := ⟨rfl, by simpa [DK.ofK] using hasDerivAt_const 0 c0⟩
  exact hmin.hasDerivAt_eq_zero (slackGH_hasJet d C hC G H hG hH β hja hjb hjc).2

/-! ## 8. Certificate checker & contradiction theorem -/

structure TriTerm where
  a : ℚ
  b : ℚ
  c : ℚ
  w : ℚ
  deriving Repr

structure PsdTerm where
  k : ℕ
  w : ℚ
  u : List KVal
  deriving Repr

structure GhTerm where
  isH : Bool
  w : ℚ
  v : List ℚ
  deriving Repr

inductive EqKind where
  | val (tidx : ℕ)
  | deriv (tidx coord : ℕ)
  | tan01 (tidx : ℕ)
  deriving Repr

structure EqTerm where
  kind : EqKind
  lam : KVal
  deriving Repr

structure MuTerm where
  k : ℕ
  r : ℕ
  a : ℕ
  mu : KVal
  deriving Repr

structure CertData where
  d : ℕ
  wData : List (List (ℚ × List ℚ))
  tri : List TriTerm
  psd : List PsdTerm
  gh : List GhTerm
  eq : List EqTerm
  mu : List MuTerm
  diffRhs : ℚ
  deriving Repr

def eqRowK (d : ℕ) (k : EqKind) : List KVal :=
  match k with
  | .val tidx =>
    let p := triK ⟨tidx % 10, Nat.mod_lt _ (by decide)⟩
    evalRowVal d p.1 p.2.1 p.2.2
  | .deriv tidx coord =>
    let p := triK ⟨tidx % 10, Nat.mod_lt _ (by decide)⟩
    match coord with
    | 0 => evalRowDer d (p.1, (1, 0)) (DK.ofK p.2.1) (DK.ofK p.2.2)
    | 1 => evalRowDer d (DK.ofK p.1) (p.2.1, (1, 0)) (DK.ofK p.2.2)
    | _ => evalRowDer d (DK.ofK p.1) (DK.ofK p.2.1) (p.2.2, (1, 0))
  | .tan01 tidx =>
    let p := triK ⟨tidx % 10, Nat.mod_lt _ (by decide)⟩
    let detA := KVal.smulQ 2 ((p.2.1.mul p.2.2).sub p.1)
    let negDetB := KVal.smulQ 2 (p.2.1.sub (p.1.mul p.2.2))
    evalRowDer d (p.1, negDetB) (p.2.1, detA) (DK.ofK p.2.2)

lemma eqRowK_len (d : ℕ) (k : EqKind) : (eqRowK d k).length = (evalRowZero d).length := by
  cases k with
  | val t => simp [eqRowK, evalRowVal_len]
  | deriv t c =>
    cases c with
    | zero => simp [eqRowK, evalRowDer_len]
    | succ c' => cases c' <;> simp [eqRowK, evalRowDer_len]
  | tan01 t => simp [eqRowK, evalRowDer_len]

def eqKindOk (kind : EqKind) : Bool :=
  match kind with
  | .val t => decide (t < 10)
  | .deriv t c =>
    if h : t < 10 then
      let p := triK ⟨t, h⟩
      let (x0, x1, x2) := p
      let det := detK x0 x1 x2
      det.isPos &&
        match c with
        | 0 => (x0.sub (KVal.ofRat (-1))).isPos && ((KVal.ofRat (3 / 10)).sub x0).isPos
        | 1 => (x1.sub (KVal.ofRat (-1))).isPos && ((KVal.ofRat (3 / 10)).sub x1).isPos
        | 2 => (x2.sub (KVal.ofRat (-1))).isPos && ((KVal.ofRat (3 / 10)).sub x2).isPos
        | _ => false
    else false
  | .tan01 t =>
    if h : t < 10 then
      let p := triK ⟨t, h⟩
      (p.1.sub (KVal.ofRat (-1))).isPos && ((KVal.ofRat (3 / 10)).sub p.1).isPos &&
      (p.2.1.sub (KVal.ofRat (-1))).isPos && ((KVal.ofRat (3 / 10)).sub p.2.1).isPos &&
      (detK p.1 p.2.1 p.2.2 == (0, 0)) &&
      ((p.2.1.mul p.2.2).sub p.1).isPos
    else false

def certRows (cert : CertData) : List (List KVal) :=
  (cert.tri.map fun t => (evalRowVal cert.d (KVal.ofRat t.a) (KVal.ofRat t.b) (KVal.ofRat t.c)).map (KVal.mul (KVal.ofRat t.w))) ++
  (cert.psd.map fun p => (psdRowK cert.d p.k p.u).map (KVal.mul (KVal.ofRat p.w))) ++
  (cert.gh.map fun g => (ghRowK cert.d g.isH g.v).map (KVal.mul (KVal.ofRat g.w))) ++
  (cert.eq.map fun e => (eqRowK cert.d e.kind).map (KVal.mul e.lam.neg)) ++
  (cert.mu.map fun m =>
    let blk := cert.wData.getD m.k []
    let w := (blk.getD m.r (0, [])).2
    (muRowK cert.d m.k m.a w).map (KVal.mul m.mu))

def sumRows (d : ℕ) (rows : List (List KVal)) : List KVal :=
  rows.foldl vecAddK (evalRowZero d)

def certCheck (cert : CertData) : Bool :=
  decide (2 ≤ cert.d ∧ cert.d ≤ 4) &&
  wDataCheck cert.d cert.wData &&
  (cert.tri.all fun t =>
    decide (-1 ≤ t.a) && decide (t.a ≤ 3 / 10) &&
    decide (-1 ≤ t.b) && decide (t.b ≤ 3 / 10) &&
    decide (-1 ≤ t.c) && decide (t.c ≤ 3 / 10) &&
    decide (0 ≤ 1 + 2 * t.a * t.b * t.c - t.a ^ 2 - t.b ^ 2 - t.c ^ 2) &&
    decide (0 ≤ t.w)) &&
  (cert.psd.all fun p => decide (p.k < cert.d + 1) && decide (0 < p.w)) &&
  (cert.gh.all fun g => decide (0 < g.w)) &&
  (cert.eq.all fun e => eqKindOk e.kind) &&
  (cert.mu.all fun m =>
    decide (m.k < cert.d + 1) &&
    decide (m.r < (cert.wData.getD m.k []).length) &&
    decide (m.a < cert.d - m.k + 1)) &&
  decide (cert.diffRhs < 0) &&
  (sumRows cert.d (certRows cert) == constRowK cert.d (KVal.ofRat cert.diffRhs))

private lemma dotK_sumRows_add (d : ℕ) (rows : List (List KVal)) (init : List KVal) (vars : List ℝ)
    (hi : init.length = (evalRowZero d).length)
    (hrows : ∀ r ∈ rows, r.length = (evalRowZero d).length)
    (hpos : ∀ r ∈ rows, 0 ≤ dotK r vars) :
    dotK init vars ≤ dotK (rows.foldl vecAddK init) vars := by
  induction rows generalizing init with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons]
    have hr := hrows r (by simp)
    have hlen : (vecAddK init r).length = (evalRowZero d).length := by
      unfold vecAddK; simp [hi, hr]
    have hle : dotK init vars ≤ dotK (vecAddK init r) vars := by
      rw [dotK_vecAddK init r vars (by rw [hi, hr])]
      linarith [hpos r (by simp)]
    exact le_trans hle (ih (vecAddK init r) hlen (fun x hx => hrows x (by simp [hx])) (fun x hx => hpos x (by simp [hx])))

private lemma cTriangles_sub (F G : ℝ → ℝ → ℝ → ℝ) (X : Points 8) :
    cTriangles (fun a b c => F a b c - G a b c) X = cTriangles F X - cTriangles G X := by
  unfold cTriangles; simp only [Finset.sum_sub_distrib]

private lemma cTriangles_smul (k : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (X : Points 8) :
    cTriangles (fun a b c => k * F a b c) X = k * cTriangles F X := by
  unfold cTriangles
  simp only [Finset.mul_sum]

private lemma cTriangles_sum_mul {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F : ι → ℝ → ℝ → ℝ → ℝ) (X : Points 8) :
    cTriangles (fun a b c => ∑ x ∈ s, w x * F x a b c) X = ∑ x ∈ s, w x * cTriangles (F x) X := by
  unfold cTriangles
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

private lemma cTriangles_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ → ℝ → ℝ) (X : Points 8) :
    cTriangles (fun a b c => ∑ x ∈ s, F x a b c) X = ∑ x ∈ s, cTriangles (F x) X := by
  induction s using Finset.induction with
  | empty => unfold cTriangles; simp only [Finset.sum_empty, Finset.sum_const_zero]
  | insert x xs hx ih =>
    have hsub : (fun a b c => ∑ y ∈ insert x xs, F y a b c) =
        fun a b c => F x a b c + ∑ y ∈ xs, F y a b c := by
      ext a b c; exact Finset.sum_insert hx
    have hadd : ∀ G1 G2 : ℝ → ℝ → ℝ → ℝ, cTriangles (fun a b c => G1 a b c + G2 a b c) X = cTriangles G1 X + cTriangles G2 X := by
      intro G1 G2; unfold cTriangles; simp only [Finset.sum_add_distrib]
    rw [hsub, hadd, ih, Finset.sum_insert hx]

private lemma list_sum_eq_zero_of_nonneg (l : List ℝ) (hnn : ∀ x ∈ l, 0 ≤ x) (hsum : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.sum_cons] at hsum
    have hy : 0 ≤ y := hnn y (by simp)
    have hys : 0 ≤ ys.sum := List.sum_nonneg fun z hz => hnn z (by simp [hz])
    have hy0 : y = 0 := by linarith
    have hys0 : ys.sum = 0 := by linarith
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hy0
    · exact ih (fun z hz => hnn z (by simp [hz])) hys0 x hx

private lemma sum_poly_sq_mul {m n : ℕ} (c : Fin m → Fin n → ℝ) (t w : ℝ) :
    (∑ r : Fin m, (∑ i : Fin n, c r i * t ^ i.1) ^ 2) * w =
      ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin m, c r i * c r j) * ((t ^ i.1 * t ^ j.1) * w) := by
  have h1 : (∑ r : Fin m, (∑ i : Fin n, c r i * t ^ i.1) ^ 2) * w =
      ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, (c r i * c r j) * ((t ^ i.1 * t ^ j.1) * w) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

private lemma sum_gram_psd {m n : ℕ} (c : Fin m → Fin n → ℝ) (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (∑ r : Fin m, c r i * c r j) := by
  have h : (∑ r : Fin m, (∑ i : Fin n, u i * c r i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, u i * u j * (∑ r : Fin m, c r i * c r j) := by
    have h1 : (∑ r : Fin m, (∑ i : Fin n, u i * c r i) ^ 2) =
        ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, u i * u j * (c r i * c r j) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [← h]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

private lemma mem_allTriples8 (u v l : Fin 8) (huv : u.1 < v.1) (hvl : v.1 < l.1) :
    (u, v, l) ∈ allTriples8 := by
  unfold allTriples8
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
    decide_eq_true_eq, true_and, Prod.mk.injEq]
  exact ⟨u, ⟨v, huv, ⟨l, hvl, rfl, rfl, rfl⟩⟩⟩

private lemma getD_mem_of_lt {α : Type*} (l : List α) (dflt : α) {i : ℕ} (h : i < l.length) :
    l.getD i dflt ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ k => simp [List.getD]; exact Or.inr (ih (by simp at h; omega))

private lemma cTriangles_ker_sum (d : ℕ)
    (C : ∀ k : Fin (d + 1), Matrix (Fin (d - k.1 + 1)) (Fin (d - k.1 + 1)) ℝ) (X : Points 8) :
    cTriangles (fun a b c => ∑ k : Fin (d + 1), ∑ i : Fin (d - k.1 + 1),
      ∑ j : Fin (d - k.1 + 1), C k i j * cKernelPair k.1 i.1 j.1 a b c) X =
    ∑ k : Fin (d + 1), ∑ i : Fin (d - k.1 + 1), ∑ j : Fin (d - k.1 + 1),
      C k i j * cTriangles (cKernelPair k.1 i.1 j.1) X := by
  rw [cTriangles_sum _ (fun k a b c => ∑ i : Fin (d - k.1 + 1),
    ∑ j : Fin (d - k.1 + 1), C k i j * cKernelPair k.1 i.1 j.1 a b c)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cTriangles_sum _ (fun i a b c => ∑ j : Fin (d - k.1 + 1),
    C k i j * cKernelPair k.1 i.1 j.1 a b c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cTriangles_sum_mul Finset.univ (fun j => C k i j) (fun j => cKernelPair k.1 i.1 j.1) X

private lemma cTriangles_cent_sum (d : ℕ) (β : Fin (2 * d + 1) → ℝ) (X : Points 8) :
    cTriangles (fun a b c => ∑ j : Fin (2 * d + 1), β j * cCentered j.1 a b c) X =
      ∑ j : Fin (2 * d + 1), β j * cTriangles (cCentered j.1) X :=
  cTriangles_sum_mul Finset.univ β (fun j => cCentered j.1) X

private lemma const_term_eval (c : ℕ) (p1 p2 p3 : KVal) :
    (KVal.smulQ (c : ℚ)
      ((KVal.smulQ (1 / 6) (((p1.mul p1).add (p2.mul p2)).add (p3.mul p3))).sub
        (KVal.ofRat (16787 / 140000)))).eval =
    (c : ℝ) * ((p1.eval ^ 2 + p2.eval ^ 2 + p3.eval ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) := by
  simp only [KVal.eval_smulQ, KVal.eval_sub, KVal.eval_add, KVal.eval_mul, KVal.eval_ofRat]
  push_cast; ring

private lemma const_sum_ref_zero :
    cTriangles (fun a b c => (a ^ 2 + b ^ 2 + c ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) cReference = 0 := by
  have hc := constTriSum_ok
  simp only [beq_iff_eq] at hc
  have hev := foldl_KVal_add_eval ((List.finRange 10).map fun t =>
    let p := triK t
    ((((p.1.mul p.1).add (p.2.1.mul p.2.1)).add (p.2.2.mul p.2.2)).smulQ (1 / 6) |>.sub
      (KVal.ofRat (16787 / 140000))).smulQ (triCount t)) (0, 0)
  rw [hc, KVal.eval_zero, zero_add, List.map_map, Function.comp_def] at hev
  calc cTriangles (fun a b c => (a ^ 2 + b ^ 2 + c ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) cReference
      = ∑ t : Fin 10, (triCount t : ℝ) *
          (((triK t).1.eval ^ 2 + (triK t).2.1.eval ^ 2 + (triK t).2.2.eval ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) :=
        cTriangles_ref_eq_triSum (fun _ _ _ => by ring) (fun _ _ _ => by ring)
    _ = ((List.finRange 10).map fun t =>
          (let p := triK t
           KVal.smulQ (↑(triCount t))
             ((KVal.smulQ (1 / 6) (((p.1.mul p.1).add (p.2.1.mul p.2.1)).add (p.2.2.mul p.2.2))).sub
               (KVal.ofRat (16787 / 140000)))).eval).sum := by
        rw [← sum_finRange_real]; congr 1; apply List.map_congr_left; intro t _
        exact (const_term_eval (triCount t) (triK t).1 (triK t).2.1 (triK t).2.2).symm
    _ = 0 := hev.symm

private lemma cert_ker_blk_eq {n : ℕ} (k : ℕ) (Ck : Matrix (Fin n) (Fin n) ℝ) (hCk : Ck.IsHermitian)
    (blk : List (ℚ × List ℚ))
    (hterm : ∀ i j : Fin n, cTriangles (cKernelPair k i.1 j.1) cReference =
      (blk.map fun pw => (pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ)).sum) :
    (∑ i : Fin n, ∑ j : Fin n, Ck i j * cTriangles (cKernelPair k i.1 j.1) cReference) =
      (blk.map fun pw => (pw.1 : ℝ) *
        ((fun i : Fin n => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
         (Ck *ᵥ (fun i : Fin n => (pw.2.getD i.1 0 : ℝ))))).sum := by
  have h_id : (∑ i : Fin n, ∑ j : Fin n,
      Ck i j * (blk.map fun pw => (pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ)).sum) =
      (blk.map fun pw => (pw.1 : ℝ) *
        ((fun i : Fin n => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
         (Ck *ᵥ (fun i : Fin n => (pw.2.getD i.1 0 : ℝ))))).sum := by
    clear hterm
    induction blk with
    | nil => simp
    | cons pw rest ih =>
      have hstep : (∑ i : Fin n, ∑ j : Fin n,
          Ck i j * ((pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ))) =
          (pw.1 : ℝ) * ((fun i : Fin n => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
            (Ck *ᵥ (fun i : Fin n => (pw.2.getD i.1 0 : ℝ)))) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hsym : Ck j i = Ck i j := by simpa only [star_trivial] using hCk.apply i j
        rw [hsym]; ring
      have h1 : ∀ i j : Fin n,
          Ck i j * ((pw :: rest).map fun q => (q.1 : ℝ) * (q.2.getD i.1 0 : ℝ) * (q.2.getD j.1 0 : ℝ)).sum =
          Ck i j * ((pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ)) +
            Ck i j * (rest.map fun q => (q.1 : ℝ) * (q.2.getD i.1 0 : ℝ) * (q.2.getD j.1 0 : ℝ)).sum :=
        fun i j => by simp only [List.map_cons, List.sum_cons, mul_add]
      calc (∑ i : Fin n, ∑ j : Fin n,
              Ck i j * ((pw :: rest).map fun q => (q.1 : ℝ) * (q.2.getD i.1 0 : ℝ) * (q.2.getD j.1 0 : ℝ)).sum)
          = ∑ i : Fin n, ∑ j : Fin n,
              (Ck i j * ((pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ)) +
                Ck i j * (rest.map fun q => (q.1 : ℝ) * (q.2.getD i.1 0 : ℝ) * (q.2.getD j.1 0 : ℝ)).sum) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
        _ = ∑ i : Fin n,
              ((∑ j : Fin n, Ck i j * ((pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ))) +
                (∑ j : Fin n, Ck i j * (rest.map fun q => (q.1 : ℝ) * (q.2.getD i.1 0 : ℝ) * (q.2.getD j.1 0 : ℝ)).sum)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
        _ = (∑ i : Fin n, ∑ j : Fin n, Ck i j * ((pw.1 : ℝ) * (pw.2.getD i.1 0 : ℝ) * (pw.2.getD j.1 0 : ℝ))) +
              (∑ i : Fin n, ∑ j : Fin n, Ck i j * (rest.map fun q => (q.1 : ℝ) * (q.2.getD i.1 0 : ℝ) * (q.2.getD j.1 0 : ℝ)).sum) :=
              Finset.sum_add_distrib
        _ = (pw.1 : ℝ) * ((fun i : Fin n => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
              (Ck *ᵥ (fun i : Fin n => (pw.2.getD i.1 0 : ℝ)))) +
            (rest.map fun pw => (pw.1 : ℝ) *
              ((fun i : Fin n => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
               (Ck *ᵥ (fun i : Fin n => (pw.2.getD i.1 0 : ℝ))))).sum := by
              rw [hstep, ih]
        _ = ((pw :: rest).map fun pw => (pw.1 : ℝ) *
              ((fun i : Fin n => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
               (Ck *ᵥ (fun i : Fin n => (pw.2.getD i.1 0 : ℝ))))).sum := by
              simp only [List.map_cons, List.sum_cons]
  rw [← h_id]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hterm i j]

private lemma cLocal_decomp {d m : ℕ} (g h : Fin m → ℝ → ℝ)
    (cg ch : Fin m → Fin (d - 4) → ℝ)
    (hcg : ∀ r t, g r t = ∑ i : Fin (d - 4), cg r i * t ^ i.1)
    (hch : ∀ r t, h r t = ∑ i : Fin (d - 4), ch r i * t ^ i.1)
    (p : ℝ → ℝ)
    (hp_eq : ∀ t, p t = (0.3 - t) * (t + 0.9) ^ 2 * (t ^ 2 + 0.73 * t + 9e-2) ^ 2 *
      ((1 + t) * ∑ r : Fin m, g r t ^ 2 + (0.3 - t) * ∑ r : Fin m, h r t ^ 2))
    (G H : Fin (d - 4) → Fin (d - 4) → ℝ)
    (hGdef : ∀ i j, G i j = ∑ r : Fin m, cg r i * cg r j)
    (hHdef : ∀ i j, H i j = ∑ r : Fin m, ch r i * ch r j)
    (a b c : ℝ) :
    cLocal 1 p a b c =
      (∑ i : Fin (d - 4), ∑ j : Fin (d - 4), G i j * specReal false i.1 j.1 a b c) +
      (∑ i : Fin (d - 4), ∑ j : Fin (d - 4), H i j * specReal true i.1 j.1 a b c) := by
  have hterm : ∀ t u v : ℝ,
      p t * ((1 + 1 * t) * (73 / 25 - 1 - 1 * t) / 3 - (u + 1 * v) ^ 2) =
        (∑ i : Fin (d - 4), ∑ j : Fin (d - 4), G i j * specTermReal false i.1 j.1 t u v) +
        (∑ i : Fin (d - 4), ∑ j : Fin (d - 4), H i j * specTermReal true i.1 j.1 t u v) := by
    intro t u v
    let B : ℝ := (0.3 - t) * (t + 0.9) ^ 2 * (t ^ 2 + 0.73 * t + 9e-2) ^ 2
    let Q : ℝ := (1 + t) * (73 / 25 - 1 - t) / 3 - (u + v) ^ 2
    have hQt : (1 + 1 * t) * (73 / 25 - 1 - 1 * t) / 3 - (u + 1 * v) ^ 2 = Q := by ring
    rw [hQt, hp_eq t]
    have hG_t : ((B * ((1 + t) * ∑ r : Fin m, g r t ^ 2)) * Q) =
        ∑ i : Fin (d - 4), ∑ j : Fin (d - 4), G i j * specTermReal false i.1 j.1 t u v := by
      have hg2 : (∑ r : Fin m, g r t ^ 2) * (B * (1 + t) * Q) =
          ∑ i : Fin (d - 4), ∑ j : Fin (d - 4), G i j * ((t ^ i.1 * t ^ j.1) * (B * (1 + t) * Q)) := by
        simp_rw [hcg, hGdef]; exact sum_poly_sq_mul cg t (B * (1 + t) * Q)
      have hLHS : B * ((1 + t) * ∑ r : Fin m, g r t ^ 2) * Q = (∑ r : Fin m, g r t ^ 2) * (B * (1 + t) * Q) := by ring
      rw [hLHS, hg2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold specTermReal; dsimp only [B, Q]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hH_t : ((B * ((0.3 - t) * ∑ r : Fin m, h r t ^ 2)) * Q) =
        ∑ i : Fin (d - 4), ∑ j : Fin (d - 4), H i j * specTermReal true i.1 j.1 t u v := by
      have hh2 : (∑ r : Fin m, h r t ^ 2) * (B * (0.3 - t) * Q) =
          ∑ i : Fin (d - 4), ∑ j : Fin (d - 4), H i j * ((t ^ i.1 * t ^ j.1) * (B * (0.3 - t) * Q)) := by
        simp_rw [hch, hHdef]; exact sum_poly_sq_mul ch t (B * (0.3 - t) * Q)
      have hLHS : B * ((0.3 - t) * ∑ r : Fin m, h r t ^ 2) * Q = (∑ r : Fin m, h r t ^ 2) * (B * (0.3 - t) * Q) := by ring
      rw [hLHS, hh2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold specTermReal; dsimp only [B, Q]; simp only [↓reduceIte]; ring
    have hsplit : (B * ((1 + t) * ∑ r : Fin m, g r t ^ 2 + (0.3 - t) * ∑ r : Fin m, h r t ^ 2)) * Q =
        (B * ((1 + t) * ∑ r : Fin m, g r t ^ 2)) * Q + (B * ((0.3 - t) * ∑ r : Fin m, h r t ^ 2)) * Q := by ring
    dsimp only [B] at hsplit hG_t hH_t
    rw [hsplit, hG_t, hH_t]
  unfold cLocal specReal
  dsimp only
  rw [hterm a b c, hterm b a c, hterm c a b]
  simp only [mul_add, Finset.sum_add_distrib]
  ring


section M874Roots
open Polynomial

private lemma poly_cont (P : ℝ[X]) : Continuous fun t => P.eval t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact continuous_const.mul (continuous_pow n)

private lemma poly_sq_dvd_of_nonneg_near {Q : ℝ[X]} {r : ℝ}
    (hnn : ∀ᶠ t in nhds r, 0 ≤ Q.eval t) (hr : Q.eval r = 0) :
    (X - C r) ^ 2 ∣ Q := by
  rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨R, hQR⟩
  have hcont : Continuous fun t => R.eval t := poly_cont R
  have hev_nonneg : ∀ᶠ t in nhds r, 0 ≤ (t - r) * R.eval t := by
    filter_upwards [hnn] with t ht
    simpa [hQR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using ht
  have hR_ge : 0 ≤ R.eval r := by
    have hgt : ∀ᶠ t in nhdsWithin r (Set.Ioi r), 0 ≤ R.eval t := by
      filter_upwards [hev_nonneg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htr
      exact nonneg_of_mul_nonneg_right ht (sub_pos.mpr htr)
    exact ge_of_tendsto (hcont.continuousWithinAt) hgt
  have hR_le : R.eval r ≤ 0 := by
    have hlt : ∀ᶠ t in nhdsWithin r (Set.Iio r), R.eval t ≤ 0 := by
      filter_upwards [hev_nonneg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htr
      have hneg : t - r < 0 := sub_neg.mpr htr
      by_contra hpos
      have hm : (t - r) * R.eval t < 0 := mul_neg_of_neg_of_pos hneg (lt_of_not_ge hpos)
      linarith
    exact le_of_tendsto (hcont.continuousWithinAt) hlt
  have hR0 : R.eval r = 0 := le_antisymm hR_le hR_ge
  rcases Polynomial.dvd_iff_isRoot.mpr hR0 with ⟨S, hRS⟩
  exact ⟨S, by rw [hQR, hRS]; ring⟩

lemma zero_of_three_interior_one_right {m : ℕ} (hm : m ≤ 6) (f : ℝ → ℝ)
    (hf : cPoly m f) (hnn : ∀ t ∈ Set.Icc (-1 : ℝ) 0.3, 0 ≤ f t)
    {r0 r1 r2 r3 : ℝ}
    (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (hi0 : r0 ∈ Set.Ioo (-1 : ℝ) 0.3) (hi1 : r1 ∈ Set.Ioo (-1 : ℝ) 0.3) (hi2 : r2 ∈ Set.Ioo (-1 : ℝ) 0.3)
    (hz0 : f r0 = 0) (hz1 : f r1 = 0) (hz2 : f r2 = 0) (hz3 : f r3 = 0) :
    ∀ t, f t = 0 := by
  rcases hf with ⟨c, hc⟩
  let P : ℝ[X] := ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ j.1
  have hPeval : ∀ t, P.eval t = f t := fun t => by
    rw [hc]
    change Polynomial.evalRingHom t P = _
    dsimp only [P]
    rw [map_sum]
    simp
  have hPdeg : P.natDegree ≤ 6 := by
    refine le_trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_) hm
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (c j) j.1) (Nat.lt_succ_iff.mp j.isLt)
  have hP_nn : ∀ᶠ t in nhds r0, 0 ≤ P.eval t := by
    filter_upwards [isOpen_Ioo.eventually_mem hi0] with t ht
    rw [hPeval t]; exact hnn t ⟨ht.1.le, ht.2.le⟩
  rcases poly_sq_dvd_of_nonneg_near hP_nn (by rw [hPeval, hz0]) with ⟨Q1, hQ1⟩
  have hQ1_nn_Ioo : ∀ t ∈ Set.Ioo (-1 : ℝ) 0.3, t ≠ r0 → 0 ≤ Q1.eval t := by
    intro t ht hne
    have h0 : 0 ≤ P.eval t := by rw [hPeval t]; exact hnn t ⟨ht.1.le, ht.2.le⟩
    rw [hQ1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    exact nonneg_of_mul_nonneg_right h0 (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hQ1_ev1 : Q1.eval r1 = 0 := by
    have hp : P.eval r1 = 0 := by rw [hPeval, hz1]
    rw [hQ1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp
    rcases mul_eq_zero.mp hp with h | h
    · exact False.elim (sub_ne_zero.mpr h01.ne' (sq_eq_zero_iff.mp h))
    · exact h
  have hQ1_nn1 : ∀ᶠ t in nhds r1, 0 ≤ Q1.eval t := by
    filter_upwards [isOpen_Ioo.eventually_mem hi1, isOpen_ne.eventually_mem h01.ne'] with t ht hne
    exact hQ1_nn_Ioo t ht hne
  rcases poly_sq_dvd_of_nonneg_near hQ1_nn1 hQ1_ev1 with ⟨Q2, hQ2⟩
  have hQ2_nn_Ioo : ∀ t ∈ Set.Ioo (-1 : ℝ) 0.3, t ≠ r0 → t ≠ r1 → 0 ≤ Q2.eval t := by
    intro t ht h0 h1
    have h := hQ1_nn_Ioo t ht h0
    rw [hQ2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))
  have hQ2_ev2 : Q2.eval r2 = 0 := by
    have hp : P.eval r2 = 0 := by rw [hPeval, hz2]
    have hP2 : P = (X - C r0) ^ 2 * (X - C r1) ^ 2 * Q2 := by rw [hQ1, hQ2]; ring
    rw [hP2] at hp
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp
    rcases mul_eq_zero.mp hp with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact False.elim (sub_ne_zero.mpr (h01.trans h12).ne' (sq_eq_zero_iff.mp h))
      · exact False.elim (sub_ne_zero.mpr h12.ne' (sq_eq_zero_iff.mp h))
    · exact h
  have hQ2_nn2 : ∀ᶠ t in nhds r2, 0 ≤ Q2.eval t := by
    filter_upwards [isOpen_Ioo.eventually_mem hi2, isOpen_ne.eventually_mem (h01.trans h12).ne',
      isOpen_ne.eventually_mem h12.ne'] with t ht h0 h1
    exact hQ2_nn_Ioo t ht h0 h1
  rcases poly_sq_dvd_of_nonneg_near hQ2_nn2 hQ2_ev2 with ⟨Q3, hQ3⟩
  have hQ3_ev3 : Q3.eval r3 = 0 := by
    have hp : P.eval r3 = 0 := by rw [hPeval, hz3]
    have hP3 : P = (X - C r0) ^ 2 * (X - C r1) ^ 2 * (X - C r2) ^ 2 * Q3 := by rw [hQ1, hQ2, hQ3]; ring
    rw [hP3] at hp
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp
    rcases mul_eq_zero.mp hp with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact False.elim (sub_ne_zero.mpr ((h01.trans h12).trans h23).ne' (sq_eq_zero_iff.mp h))
        · exact False.elim (sub_ne_zero.mpr (h12.trans h23).ne' (sq_eq_zero_iff.mp h))
      · exact False.elim (sub_ne_zero.mpr h23.ne' (sq_eq_zero_iff.mp h))
    · exact h
  rcases Polynomial.dvd_iff_isRoot.mpr hQ3_ev3 with ⟨Q4, hQ4⟩
  have hP4 : P = (X - C r0) ^ 2 * (X - C r1) ^ 2 * (X - C r2) ^ 2 * (X - C r3) * Q4 := by
    rw [hQ1, hQ2, hQ3, hQ4]; ring
  have hP0 : P = 0 := by
    by_contra hne
    have hQ4ne : Q4 ≠ 0 := fun h => hne (by simp [hP4, h])
    let D : ℝ[X] := (X - C r0) ^ 2 * (X - C r1) ^ 2 * (X - C r2) ^ 2 * (X - C r3)
    have hD_monic : D.Monic :=
      ((((Polynomial.monic_X_sub_C r0).pow 2).mul ((Polynomial.monic_X_sub_C r1).pow 2)).mul
        ((Polynomial.monic_X_sub_C r2).pow 2)).mul (Polynomial.monic_X_sub_C r3)
    have hD_deg : D.natDegree = 7 := by
      have hm0 : ((X - C r0) ^ 2).Monic := (Polynomial.monic_X_sub_C r0).pow 2
      have hm1 : ((X - C r1) ^ 2).Monic := (Polynomial.monic_X_sub_C r1).pow 2
      have hm2 : ((X - C r2) ^ 2).Monic := (Polynomial.monic_X_sub_C r2).pow 2
      have hm3 : (X - C r3).Monic := Polynomial.monic_X_sub_C r3
      have hd0 : ((X - C r0) ^ 2).natDegree = 2 := by rw [Polynomial.natDegree_pow', Polynomial.natDegree_X_sub_C]; simp
      have hd1 : ((X - C r1) ^ 2).natDegree = 2 := by rw [Polynomial.natDegree_pow', Polynomial.natDegree_X_sub_C]; simp
      have hd2 : ((X - C r2) ^ 2).natDegree = 2 := by rw [Polynomial.natDegree_pow', Polynomial.natDegree_X_sub_C]; simp
      have hd3 : (X - C r3).natDegree = 1 := Polynomial.natDegree_X_sub_C r3
      dsimp [D]
      rw [(hm0.mul hm1 |>.mul hm2).natDegree_mul' hm3.ne_zero, (hm0.mul hm1).natDegree_mul' hm2.ne_zero,
        hm0.natDegree_mul' hm1.ne_zero, hd0, hd1, hd2, hd3]
    have hdeg : P.natDegree = 7 + Q4.natDegree := by
      rw [hP4, show (X - C r0) ^ 2 * (X - C r1) ^ 2 * (X - C r2) ^ 2 * (X - C r3) * Q4 = D * Q4 from rfl]
      rw [hD_monic.natDegree_mul' hQ4ne, hD_deg]
    omega
  intro t
  rw [← hPeval t, hP0, Polynomial.eval_zero]

end M874Roots

def nodeK : Fin 6 → KVal
  | ⟨0, _⟩ => (-9 / 10, 0)
  | ⟨1, _⟩ => (-73 / 200, -1 / 200)
  | ⟨2, _⟩ => (-73 / 200, 1 / 200)
  | ⟨3, _⟩ => (3 / 10, 0)
  | ⟨4, _⟩ => (-27 / 100, -1 / 100)
  | ⟨5, _⟩ => (-27 / 100, 1 / 100)

def slotVal (t : Fin 10) (s : Fin 3) : KVal :=
  match s with
  | ⟨0, _⟩ => (triK t).1
  | ⟨1, _⟩ => (triK t).2.1
  | ⟨2, _⟩ => (triK t).2.2

def slotIdx (t : Fin 10) (s : Fin 3) : Fin 6 :=
  match t, s with
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨5, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨5, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨6, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨6, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨6, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨7, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨7, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨8, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨8, _⟩, ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨8, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨9, _⟩, ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨9, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨9, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩

lemma slotIdx_ok :
    ((List.finRange 10).all fun t => (List.finRange 3).all fun s => slotVal t s == nodeK (slotIdx t s)) = true := by
  decide +kernel

lemma slotVal_eval (t : Fin 10) (s : Fin 3) : (slotVal t s).eval = (nodeK (slotIdx t s)).eval := by
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp slotIdx_ok) t (List.mem_finRange t))) s (List.mem_finRange s)
  simp only [beq_iff_eq] at h
  exact congrArg KVal.eval h

def locWeightK (σ : ℚ) (t u v : KVal) : KVal :=
  ((((KVal.ofRat 1).add (t.smulQ σ)).mul ((KVal.ofRat (48 / 25)).sub (t.smulQ σ))).smulQ (1 / 3)).sub
    ((u.add (v.smulQ σ)).pow 2)

lemma locWeightK_eval (σ : ℚ) (t u v : KVal) :
    (locWeightK σ t u v).eval =
      (1 + (σ : ℝ) * t.eval) * (73 / 25 - 1 - (σ : ℝ) * t.eval) / 3 - (u.eval + (σ : ℝ) * v.eval) ^ 2 := by
  simp only [locWeightK, KVal.eval_sub, KVal.eval_smulQ, KVal.eval_mul, KVal.eval_add, KVal.eval_ofRat, KVal.eval_pow]
  norm_num; ring

def locSlotWeightK (σ : ℚ) (t : Fin 10) (s : Fin 3) : KVal :=
  match s with
  | ⟨0, _⟩ => locWeightK σ (triK t).1 (triK t).2.1 (triK t).2.2
  | ⟨1, _⟩ => locWeightK σ (triK t).2.1 (triK t).1 (triK t).2.2
  | ⟨2, _⟩ => locWeightK σ (triK t).2.2 (triK t).1 (triK t).2.1

def locNodeCoeffK (σ : ℚ) (j : Fin 6) : KVal :=
  ((List.finRange 10).flatMap fun t =>
    (List.finRange 3).map fun s =>
      if slotIdx t s = j then (locSlotWeightK σ t s).smulQ (triCount t) else (0, 0)).foldl KVal.add (0, 0)

lemma locNodeCoeffK_eval (σ : ℚ) (j : Fin 6) :
    (locNodeCoeffK σ j).eval =
      ∑ t : Fin 10, ∑ s : Fin 3, if slotIdx t s = j then (triCount t : ℝ) * (locSlotWeightK σ t s).eval else 0 := by
  unfold locNodeCoeffK
  rw [foldl_KVal_add_eval, KVal.eval_zero, zero_add, List.map_flatMap, sum_flatMap_real]
  simp_rw [List.map_map, Function.comp_def]
  rw [sum_finRange_real]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_finRange_real]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : slotIdx t s = j
  · simp only [h, ↓reduceIte, KVal.eval_smulQ, Rat.cast_natCast]
  · simp only [h, ite_false, KVal.eval_zero]

lemma cTriangles_cLocal_eq_nodeSum (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (f : ℝ → ℝ) :
    cTriangles (cLocal (σ : ℝ) f) cReference =
      ∑ j : Fin 6, (locNodeCoeffK σ j).eval * f (nodeK j).eval := by
  have hsym_ab : ∀ a b c : ℝ, cLocal (σ : ℝ) f b a c = cLocal (σ : ℝ) f a b c := by
    rcases hσ with rfl | rfl <;> exact fun a b c => by simp only [cLocal]; ring
  have hsym_bc : ∀ a b c : ℝ, cLocal (σ : ℝ) f a c b = cLocal (σ : ℝ) f a b c := by
    rcases hσ with rfl | rfl <;> exact fun a b c => by simp only [cLocal]; ring
  rw [cTriangles_ref_eq_triSum hsym_ab hsym_bc]
  have htri : ∀ t : Fin 10,
      (triCount t : ℝ) * cLocal (σ : ℝ) f (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval =
        ∑ j : Fin 6, ∑ s : Fin 3,
          if slotIdx t s = j then (triCount t : ℝ) * (locSlotWeightK σ t s).eval * f (nodeK j).eval else 0 := by
    intro t
    have hsplit : cLocal (σ : ℝ) f (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval =
        ∑ s : Fin 3, (locSlotWeightK σ t s).eval * f (slotVal t s).eval := by
      rw [Fin.sum_univ_three]
      dsimp only [cLocal, locSlotWeightK, slotVal]
      rw [locWeightK_eval, locWeightK_eval, locWeightK_eval]
      ring
    rw [hsplit, Finset.mul_sum]
    have hstep : ∀ s : Fin 3,
        (triCount t : ℝ) * ((locSlotWeightK σ t s).eval * f (slotVal t s).eval) =
          ∑ j : Fin 6, if slotIdx t s = j then (triCount t : ℝ) * (locSlotWeightK σ t s).eval * f (nodeK j).eval else 0 := by
      intro s
      rw [slotVal_eval t s]
      have heq : (∑ j : Fin 6, if slotIdx t s = j then (triCount t : ℝ) * (locSlotWeightK σ t s).eval * f (nodeK j).eval else 0) =
          (triCount t : ℝ) * (locSlotWeightK σ t s).eval * f (nodeK (slotIdx t s)).eval := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heq]; ring
    simp_rw [hstep]
    exact Finset.sum_comm
  simp_rw [htri]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [locNodeCoeffK_eval σ j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : slotIdx t s = j <;> simp [h]

lemma locCoeff1_nn_ok : ((List.finRange 6).all fun j => (locNodeCoeffK 1 j).isNonneg) = true := by decide +kernel
lemma locCoeffm_nn_ok : ((List.finRange 6).all fun j => (locNodeCoeffK (-1) j).isNonneg) = true := by decide +kernel
lemma locNode_lo_ok : ((List.finRange 6).all fun j => ((nodeK j).sub (KVal.ofRat (-1))).isNonneg) = true := by decide +kernel
lemma locNode_hi_ok : ((List.finRange 6).all fun j => ((KVal.ofRat (3 / 10)).sub (nodeK j)).isNonneg) = true := by decide +kernel

lemma locCoeff1_pos_ok (j : Fin 4) : (locNodeCoeffK 1 ⟨j.1, by omega⟩).isPos = true := by fin_cases j <;> decide +kernel
lemma locCoeffm_pos_ok (j : Fin 4) : (locNodeCoeffK (-1) ⟨j.1, by omega⟩).isPos = true := by fin_cases j <;> decide +kernel

lemma locOrd_01_ok : ((nodeK ⟨1, by decide⟩).sub (nodeK ⟨0, by decide⟩)).isPos = true := by decide +kernel
lemma locOrd_12_ok : ((nodeK ⟨2, by decide⟩).sub (nodeK ⟨1, by decide⟩)).isPos = true := by decide +kernel
lemma locOrd_23_ok : ((nodeK ⟨3, by decide⟩).sub (nodeK ⟨2, by decide⟩)).isPos = true := by decide +kernel

lemma locInt_lo_ok (j : Fin 3) : ((nodeK ⟨j.1, by omega⟩).sub (KVal.ofRat (-1))).isPos = true := by fin_cases j <;> decide +kernel
lemma locInt_hi_ok (j : Fin 3) : ((KVal.ofRat (3 / 10)).sub (nodeK ⟨j.1, by omega⟩)).isPos = true := by fin_cases j <;> decide +kernel

lemma cWeight_zero_of_cLocal_ref {d : ℕ} (hd : 2 * d - 2 ≤ 6) {σ : ℚ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hf : cWeight d f) (hz : cTriangles (cLocal (σ : ℝ) f) cReference = 0) :
    ∀ t, f t = 0 := by
  have hdom_node : ∀ j : Fin 6, (nodeK j).eval ∈ Set.Icc (-1 : ℝ) 0.3 := fun j => by
    have hlo := KVal.eval_nonneg_of_isNonneg ((List.all_eq_true.mp locNode_lo_ok) j (List.mem_finRange j))
    have hhi := KVal.eval_nonneg_of_isNonneg ((List.all_eq_true.mp locNode_hi_ok) j (List.mem_finRange j))
    simp only [KVal.eval_sub, KVal.eval_ofRat] at hlo hhi
    push_cast at hlo hhi
    have h03 : (0.3 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
    rw [h03]
    exact ⟨by linarith, by linarith⟩
  have hc_nn : ∀ j : Fin 6, 0 ≤ (locNodeCoeffK σ j).eval := fun j => by
    rcases hσ with rfl | rfl
    · exact KVal.eval_nonneg_of_isNonneg ((List.all_eq_true.mp locCoeff1_nn_ok) j (List.mem_finRange j))
    · exact KVal.eval_nonneg_of_isNonneg ((List.all_eq_true.mp locCoeffm_nn_ok) j (List.mem_finRange j))
  have hc_pos : ∀ j : Fin 4, 0 < (locNodeCoeffK σ ⟨j.1, by omega⟩).eval := fun j => by
    rcases hσ with rfl | rfl
    · exact KVal.eval_pos_of_isPos (locCoeff1_pos_ok j)
    · exact KVal.eval_pos_of_isPos (locCoeffm_pos_ok j)
  rw [cTriangles_cLocal_eq_nodeSum σ hσ] at hz
  have hall_term0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hc_nn j) (hf.2 (nodeK j).eval (hdom_node j))).mp hz
  have hroot : ∀ j : Fin 4, f (nodeK ⟨j.1, by omega⟩).eval = 0 := fun j => by
    have h0 := hall_term0 ⟨j.1, by omega⟩ (Finset.mem_univ _)
    exact (mul_eq_zero.mp h0).resolve_left (hc_pos j).ne'
  have h01 : (nodeK ⟨0, by decide⟩).eval < (nodeK ⟨1, by decide⟩).eval := by
    have hv := KVal.eval_pos_of_isPos locOrd_01_ok; simp only [KVal.eval_sub] at hv; linarith
  have h12 : (nodeK ⟨1, by decide⟩).eval < (nodeK ⟨2, by decide⟩).eval := by
    have hv := KVal.eval_pos_of_isPos locOrd_12_ok; simp only [KVal.eval_sub] at hv; linarith
  have h23 : (nodeK ⟨2, by decide⟩).eval < (nodeK ⟨3, by decide⟩).eval := by
    have hv := KVal.eval_pos_of_isPos locOrd_23_ok; simp only [KVal.eval_sub] at hv; linarith
  have mk_ioo : ∀ j : Fin 3, (nodeK ⟨j.1, by omega⟩).eval ∈ Set.Ioo (-1 : ℝ) 0.3 := fun j => by
    have h1 := KVal.eval_pos_of_isPos (locInt_lo_ok j)
    have h2 := KVal.eval_pos_of_isPos (locInt_hi_ok j)
    simp only [KVal.eval_sub, KVal.eval_ofRat] at h1 h2
    push_cast at h1 h2
    have h03 : (0.3 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
    rw [h03]
    exact ⟨by linarith, by linarith⟩
  exact zero_of_three_interior_one_right hd f hf.1 hf.2 h01 h12 h23
    (mk_ioo ⟨0, by decide⟩) (mk_ioo ⟨1, by decide⟩) (mk_ioo ⟨2, by decide⟩)
    (hroot ⟨0, by decide⟩) (hroot ⟨1, by decide⟩) (hroot ⟨2, by decide⟩) (hroot ⟨3, by decide⟩)

lemma verified_of_cert (cert : CertData) (hchk : certCheck cert = true)
    (hM871 : M871) (hM872 : M872) :
    ¬ cCertificate cert.d (16787 / 2500) := by
  intro hCert
  rcases hCert with ⟨C, β, p, q, hC_psd, hp_w, hq_w, hSlack_dom⟩
  have hchk' := hchk
  unfold certCheck at hchk'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk'
  rcases hchk' with ⟨⟨⟨⟨⟨⟨⟨⟨hd5, hwdata⟩, htri⟩, hpsd⟩, hgh⟩, heq⟩, hmu⟩, hneg⟩, hsum_eq⟩
  simp only [beq_iff_eq] at hsum_eq
  have hC_sym : ∀ k, (C k).IsHermitian := fun k => (hC_psd k).1
  let Sraw : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    (a ^ 2 + b ^ 2 + c ^ 2) / 6 - (16787 / 2500 : ℝ) / 56 -
      ∑ k : Fin (cert.d + 1), ∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
        C k i j * cKernelPair k.1 i.1 j.1 a b c -
      ∑ j : Fin (2 * cert.d + 1), β j * cCentered j.1 a b c -
      cLocal 1 p a b c - cLocal (-1) q a b c
  have hSraw_ab : ∀ a b c, Sraw b a c = Sraw a b c := by
    intro a b c; dsimp [Sraw]
    have hk : ∀ k : Fin (cert.d + 1), ∀ i j : Fin (cert.d - k.1 + 1),
        cKernelPair k.1 i.1 j.1 b a c = cKernelPair k.1 i.1 j.1 a b c := by
      intro k i j; rw [cKernelPair_eq_kerReal, cKernelPair_eq_kerReal, kerReal_swap_ab]
    have hc : ∀ j : Fin (2 * cert.d + 1), cCentered j.1 b a c = cCentered j.1 a b c := fun j => by
      simp [cCentered]; ring
    have hl1 : cLocal 1 p b a c = cLocal 1 p a b c := by simp [cLocal]; ring
    have hlm : cLocal (-1) q b a c = cLocal (-1) q a b c := by simp [cLocal]; ring
    simp_rw [hk, hc]; rw [hl1, hlm]; ring
  have hSraw_bc : ∀ a b c, Sraw a c b = Sraw a b c := by
    intro a b c; dsimp [Sraw]
    have hk : ∀ k : Fin (cert.d + 1), ∀ i j : Fin (cert.d - k.1 + 1),
        cKernelPair k.1 i.1 j.1 a c b = cKernelPair k.1 i.1 j.1 a b c := by
      intro k i j; rw [cKernelPair_eq_kerReal, cKernelPair_eq_kerReal, kerReal_swap_bc]
    have hc : ∀ j : Fin (2 * cert.d + 1), cCentered j.1 a c b = cCentered j.1 a b c := fun j => by
      simp [cCentered]; ring
    have hl1 : cLocal 1 p a c b = cLocal 1 p a b c := by simp [cLocal]; ring
    have hlm : cLocal (-1) q a c b = cLocal (-1) q a b c := by simp [cLocal]; ring
    simp_rw [hk, hc]; rw [hl1, hlm]; ring
  have href_dom : ∀ t ∈ allTriples8,
      cTriangleDomain (inner ℝ (cReference t.1) (cReference t.2.1))
        (inner ℝ (cReference t.1) (cReference t.2.2)) (inner ℝ (cReference t.2.1) (cReference t.2.2)) := by
    intro t ht
    rw [refDot_eq, refDot_eq, refDot_eq]
    have hok := (List.all_eq_true.mp refBucket_ok) t ht
    simp only [beq_iff_eq] at hok
    have hok1 : (permTri (refBucket t.1 t.2.1 t.2.2).2 (triK (refBucket t.1 t.2.1 t.2.2).1)).1 = refDotK t.1 t.2.1 := congrArg Prod.fst hok
    have hok2 : (permTri (refBucket t.1 t.2.1 t.2.2).2 (triK (refBucket t.1 t.2.1 t.2.2).1)).2.1 = refDotK t.1 t.2.2 := congrArg (fun p => p.2.1) hok
    have hok3 : (permTri (refBucket t.1 t.2.1 t.2.2).2 (triK (refBucket t.1 t.2.1 t.2.2).1)).2.2 = refDotK t.2.1 t.2.2 := congrArg (fun p => p.2.2) hok
    rw [← hok1, ← hok2, ← hok3, (permTri_KVal_eval _ _).1, (permTri_KVal_eval _ _).2.1, (permTri_KVal_eval _ _).2.2]
    exact cTriangleDomain_perm _ (triK_domain _)
  have href_Sraw_nn : ∀ t ∈ allTriples8,
      0 ≤ Sraw (inner ℝ (cReference t.1) (cReference t.2.1))
        (inner ℝ (cReference t.1) (cReference t.2.2)) (inner ℝ (cReference t.2.1) (cReference t.2.2)) :=
    fun t ht => hSlack_dom _ _ _ (href_dom t ht)
  have h_const_sum : cTriangles (fun a b c => (a ^ 2 + b ^ 2 + c ^ 2) / 6 - (16787 / 2500 : ℝ) / 56) cReference = 0 :=
    const_sum_ref_zero
  unfold wDataCheck at hwdata
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hwdata
  rcases hwdata with ⟨hlen_w, hk_ok⟩
  have h_ker_blk : ∀ k : Fin (cert.d + 1),
      (∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
        C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference) =
      ((cert.wData.getD k.1 []).map fun pw => (pw.1 : ℝ) *
        ((fun i : Fin (cert.d - k.1 + 1) => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
         (C k *ᵥ (fun i : Fin (cert.d - k.1 + 1) => (pw.2.getD i.1 0 : ℝ))))).sum := by
    intro k
    rcases hk_ok k (List.mem_finRange k) with ⟨_, hij_ok⟩
    refine cert_ker_blk_eq k.1 (C k) (hC_sym k) (cert.wData.getD k.1 []) fun i j => ?_
    have hm := (hij_ok i (List.mem_finRange i)) j (List.mem_finRange j)
    have hm' := congrArg KVal.eval hm
    rw [mkEntry_eval, KVal.eval_ofRat, foldl_rat_sum] at hm'
    simpa using hm'
  have h_ker_k_nn : ∀ k : Fin (cert.d + 1),
      0 ≤ ∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
        C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference := by
    intro k
    rw [h_ker_blk k]
    rcases hk_ok k (List.mem_finRange k) with ⟨hpw_ok, _⟩
    refine List.sum_nonneg fun r hr => ?_
    simp only [List.mem_map] at hr
    rcases hr with ⟨pw, hpw, rfl⟩
    rcases hpw_ok pw hpw with ⟨hpiv_pos, _⟩
    exact mul_nonneg (by exact_mod_cast hpiv_pos.le) (by simpa only [star_trivial] using (hC_psd k).dotProduct_mulVec_nonneg _)
  have h_ker_nn : 0 ≤ ∑ k : Fin (cert.d + 1), ∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
      C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference :=
    Finset.sum_nonneg fun k _ => h_ker_k_nn k
  have h_cent_zero : ∀ j : Fin (2 * cert.d + 1), β j * cTriangles (cCentered j.1) cReference = 0 := fun j => by
    rw [hM871.2.2.2.2 cReference j.1 hM871.1 hM871.2.1, mul_zero]
  have h_loc1_nn : 0 ≤ cTriangles (cLocal 1 p) cReference :=
    hM872.1 cReference 1 p hM871.1 hM871.2.2.1 hM871.2.2.2.1.le (Or.inl rfl) hp_w.2
  have h_locm_nn : 0 ≤ cTriangles (cLocal (-1) q) cReference :=
    hM872.1 cReference (-1) q hM871.1 hM871.2.2.1 hM871.2.2.2.1.le (Or.inr rfl) hq_w.2
  have h_cTri_Sraw : cTriangles Sraw cReference =
      -(∑ k : Fin (cert.d + 1), ∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
        C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference) -
      cTriangles (cLocal 1 p) cReference - cTriangles (cLocal (-1) q) cReference := by
    dsimp only [Sraw]
    rw [cTriangles_sub, cTriangles_sub, cTriangles_sub, cTriangles_sub, h_const_sum]
    have hker : cTriangles (fun a b c => ∑ k : Fin (cert.d + 1), ∑ i : Fin (cert.d - k.1 + 1),
        ∑ j : Fin (cert.d - k.1 + 1), C k i j * cKernelPair k.1 i.1 j.1 a b c) cReference =
        ∑ k : Fin (cert.d + 1), ∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
          C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference :=
      cTriangles_ker_sum cert.d C cReference
    have hcent : cTriangles (fun a b c => ∑ j : Fin (2 * cert.d + 1), β j * cCentered j.1 a b c) cReference = 0 := by
      rw [cTriangles_cent_sum]
      exact Finset.sum_eq_zero fun j _ => h_cent_zero j
    rw [hker, hcent]
    ring
  have h_tri_Sraw_nn : 0 ≤ cTriangles Sraw cReference := by
    rw [cTriangles_eq_allTriples8]
    refine List.sum_nonneg fun x hx => ?_
    simp only [List.mem_map] at hx
    rcases hx with ⟨t, ht, rfl⟩
    exact href_Sraw_nn t ht
  have h_ker_sum_zero : (∑ k : Fin (cert.d + 1), ∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
      C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference) = 0 := by linarith
  have h_loc1_zero : cTriangles (cLocal 1 p) cReference = 0 := by linarith
  have h_locm_zero : cTriangles (cLocal (-1) q) cReference = 0 := by linarith
  have h_tri_Sraw_zero : cTriangles Sraw cReference = 0 := by linarith
  have href_Sraw_eq0 : ∀ t ∈ allTriples8,
      Sraw (inner ℝ (cReference t.1) (cReference t.2.1))
        (inner ℝ (cReference t.1) (cReference t.2.2)) (inner ℝ (cReference t.2.1) (cReference t.2.2)) = 0 := by
    have hsum0 : (allTriples8.map fun t => Sraw (inner ℝ (cReference t.1) (cReference t.2.1))
        (inner ℝ (cReference t.1) (cReference t.2.2)) (inner ℝ (cReference t.2.1) (cReference t.2.2))).sum = 0 := by
      rw [← cTriangles_eq_allTriples8]; exact h_tri_Sraw_zero
    have hall0 := list_sum_eq_zero_of_nonneg _ (fun x hx => by
      simp only [List.mem_map] at hx; rcases hx with ⟨t, ht, rfl⟩; exact href_Sraw_nn t ht) hsum0
    intro t ht
    exact hall0 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hSraw_tri0 : ∀ t : Fin 10, Sraw (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval = 0 := by
    intro t
    have hcw := (List.all_eq_true.mp canonWitness_ok) t (List.mem_finRange t)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcw
    rcases hcw with ⟨⟨huv, hvl⟩, hpt⟩
    set w := canonWitness t
    have hw_mem : (w.1, w.2.1, w.2.2.1) ∈ allTriples8 := mem_allTriples8 w.1 w.2.1 w.2.2.1 huv hvl
    have h0 := href_Sraw_eq0 (w.1, w.2.1, w.2.2.1) hw_mem
    rw [refDot_eq, refDot_eq, refDot_eq] at h0
    have h1 := permTri_invar hSraw_ab hSraw_bc w.2.2.2
      (refDotK w.1 w.2.1).eval (refDotK w.1 w.2.2.1).eval (refDotK w.2.1 w.2.2.1).eval
    have hperm_eval : permTri w.2.2.2 ((refDotK w.1 w.2.1).eval, (refDotK w.1 w.2.2.1).eval, (refDotK w.2.1 w.2.2.1).eval) =
        ((triK t).1.eval, (triK t).2.1.eval, (triK t).2.2.eval) := by
      have hp' := congrArg (fun q : KVal × KVal × KVal => (q.1.eval, q.2.1.eval, q.2.2.eval)) hpt
      have hpe : ∀ (x : Fin 6) (u v l : KVal),
          permTri x (u.eval, v.eval, l.eval) = ((permTri x (u, v, l)).1.eval, (permTri x (u, v, l)).2.1.eval, (permTri x (u, v, l)).2.2.eval) := by
        intro x u v l; fin_cases x <;> rfl
      rw [hpe]; exact hp'
    rw [hperm_eval] at h1
    rw [h1]; exact h0
  have hp_zero : ∀ t, p t = 0 :=
    cWeight_zero_of_cLocal_ref (by omega) (Or.inl rfl) hp_w h_loc1_zero
  have hq_zero : ∀ t, q t = 0 :=
    cWeight_zero_of_cLocal_ref (by omega) (Or.inr rfl) hq_w (by simpa using h_locm_zero)
  let G : Fin (cert.d - 4) → Fin (cert.d - 4) → ℝ := fun _ _ => 0
  let H : Fin (cert.d - 4) → Fin (cert.d - 4) → ℝ := fun _ _ => 0
  have hGsym : ∀ i j, G j i = G i j := fun _ _ => rfl
  have hHsym : ∀ i j, H j i = H i j := fun _ _ => rfl
  have hGpsd : ∀ u : Fin (cert.d - 4) → ℝ, 0 ≤ ∑ i, ∑ j, u i * u j * G i j := fun u => by simp [G]
  have hHpsd : ∀ u : Fin (cert.d - 4) → ℝ, 0 ≤ ∑ i, ∑ j, u i * u j * H i j := fun u => by simp [H]
  have hslack_eq : ∀ a b c, slackGH cert.d C G H β a b c = Sraw a b c := by
    intro a b c
    have hG0 : (∑ i : Fin (cert.d - 4), ∑ j : Fin (cert.d - 4), G i j * specReal false i.1 j.1 a b c) = 0 := by
      simp [G]
    have hH0 : (∑ i : Fin (cert.d - 4), ∑ j : Fin (cert.d - 4), H i j * specReal true i.1 j.1 a b c) = 0 := by
      simp [H]
    have hp0 : cLocal 1 p a b c = 0 := by simp [cLocal, hp_zero]
    have hq0 : cLocal (-1) q a b c = 0 := by simp [cLocal, hq_zero]
    dsimp only [slackGH, Sraw]
    rw [hG0, hH0, hp0, hq0]
  have hSlackGH_dom : ∀ a b c : ℝ, cTriangleDomain a b c → 0 ≤ slackGH cert.d C G H β a b c := fun a b c h => by
    rw [hslack_eq a b c]; exact hSlack_dom a b c h
  have hSlackGH_tri0 : ∀ t : Fin 10, slackGH cert.d C G H β (triK t).1.eval (triK t).2.1.eval (triK t).2.2.eval = 0 := fun t => by
    rw [hslack_eq]; exact hSraw_tri0 t
  have hC_mulVec_zero : ∀ k : Fin (cert.d + 1), ∀ pw ∈ cert.wData.getD k.1 [], ∀ a : Fin (cert.d - k.1 + 1),
      (C k *ᵥ (fun i : Fin (cert.d - k.1 + 1) => (pw.2.getD i.1 0 : ℝ))) a = 0 := by
    intro k pw hpw a
    have hsum_k0 : (∑ i : Fin (cert.d - k.1 + 1), ∑ j : Fin (cert.d - k.1 + 1),
        C k i j * cTriangles (cKernelPair k.1 i.1 j.1) cReference) = 0 := by
      have h1 : (∑ k' : Fin (cert.d + 1), ∑ i : Fin (cert.d - k'.1 + 1), ∑ j : Fin (cert.d - k'.1 + 1),
          C k' i j * cTriangles (cKernelPair k'.1 i.1 j.1) cReference) = 0 := h_ker_sum_zero
      have hge := Finset.single_le_sum (f := fun k' : Fin (cert.d + 1) =>
          ∑ i : Fin (cert.d - k'.1 + 1), ∑ j : Fin (cert.d - k'.1 + 1),
            C k' i j * cTriangles (cKernelPair k'.1 i.1 j.1) cReference)
        (fun k' _ => h_ker_k_nn k') (Finset.mem_univ k)
      linarith [h_ker_k_nn k]
    rw [h_ker_blk k] at hsum_k0
    rcases hk_ok k (List.mem_finRange k) with ⟨hpw_ok, _⟩
    have hall0 := list_sum_eq_zero_of_nonneg _ (fun x hx => by
      simp only [List.mem_map] at hx; rcases hx with ⟨q, hq, rfl⟩
      rcases hpw_ok q hq with ⟨hpiv, _⟩
      exact mul_nonneg (by exact_mod_cast hpiv.le) (by simpa only [star_trivial] using (hC_psd k).dotProduct_mulVec_nonneg _)) hsum_k0
    have hterm0 := hall0 _ (List.mem_map.mpr ⟨pw, hpw, rfl⟩)
    rcases hpw_ok pw hpw with ⟨hpiv, _⟩
    have hpivR : (0 : ℝ) < (pw.1 : ℝ) := by exact_mod_cast hpiv
    have hquad0 : ((fun i : Fin (cert.d - k.1 + 1) => (pw.2.getD i.1 0 : ℝ)) ⬝ᵥ
        (C k *ᵥ (fun i : Fin (cert.d - k.1 + 1) => (pw.2.getD i.1 0 : ℝ)))) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hpivR.ne'
    exact posSemidef_mulVec_eq_zero (C k) (hC_psd k) _ hquad0 a
  let vars := varsList cert.d C G H β
  have h_eq_zero : ∀ e ∈ cert.eq, dotK (eqRowK cert.d e.kind) vars = 0 := by
    intro e he_mem
    have heok := heq e he_mem
    cases hk : e.kind with
    | val t =>
      rw [hk] at heok
      unfold eqKindOk at heok; simp only [decide_eq_true_eq] at heok
      unfold eqRowK
      simp only [Nat.mod_eq_of_lt heok]
      rw [← slackGH_eq_dot_evalRowVal cert.d C hC_sym G H hGsym hHsym β]
      exact hSlackGH_tri0 ⟨t, heok⟩
    | deriv t c =>
      rw [hk] at heok
      unfold eqKindOk at heok; dsimp only at heok
      split_ifs at heok with ht
      rcases Bool.and_eq_true _ _ |>.mp heok with ⟨hdet_pos, hc_pos⟩
      let p0 := triK ⟨t, ht⟩
      have hdom_p := triK_domain ⟨t, ht⟩
      have hdetR : 0 < 1 + 2 * p0.1.eval * p0.2.1.eval * p0.2.2.eval - p0.1.eval ^ 2 - p0.2.1.eval ^ 2 - p0.2.2.eval ^ 2 := by
        have hv := KVal.eval_pos_of_isPos hdet_pos
        rw [detK_eval] at hv; exact hv
      have hz := hSlackGH_tri0 ⟨t, ht⟩
      unfold eqRowK
      simp only [Nat.mod_eq_of_lt ht]
      match c with
      | 0 =>
        simp only [Bool.and_eq_true] at hc_pos
        have ha1 : (-1 : ℝ) < p0.1.eval := by
          have hv := KVal.eval_pos_of_isPos hc_pos.1
          simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
        have ha2 : p0.1.eval < 0.3 := by
          have hv := KVal.eval_pos_of_isPos hc_pos.2
          simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
        exact interior_deriv_zero_0 cert.d C hC_sym G H hGsym hHsym β hSlackGH_dom
          p0.1.eval p0.2.1.eval p0.2.2.eval ⟨ha1, ha2⟩ hdom_p.2.1 hdom_p.2.2.1 hdetR hz p0.1 rfl p0.2.1 rfl p0.2.2 rfl
      | 1 =>
        simp only [Bool.and_eq_true] at hc_pos
        have hb1 : (-1 : ℝ) < p0.2.1.eval := by
          have hv := KVal.eval_pos_of_isPos hc_pos.1
          simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
        have hb2 : p0.2.1.eval < 0.3 := by
          have hv := KVal.eval_pos_of_isPos hc_pos.2
          simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
        exact interior_deriv_zero_1 cert.d C hC_sym G H hGsym hHsym β hSlackGH_dom
          p0.1.eval p0.2.1.eval p0.2.2.eval hdom_p.1 ⟨hb1, hb2⟩ hdom_p.2.2.1 hdetR hz p0.1 rfl p0.2.1 rfl p0.2.2 rfl
      | 2 =>
        simp only [Bool.and_eq_true] at hc_pos
        have hc1 : (-1 : ℝ) < p0.2.2.eval := by
          have hv := KVal.eval_pos_of_isPos hc_pos.1
          simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
        have hc2 : p0.2.2.eval < 0.3 := by
          have hv := KVal.eval_pos_of_isPos hc_pos.2
          simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
        exact interior_deriv_zero_2 cert.d C hC_sym G H hGsym hHsym β hSlackGH_dom
          p0.1.eval p0.2.1.eval p0.2.2.eval hdom_p.1 hdom_p.2.1 ⟨hc1, hc2⟩ hdetR hz p0.1 rfl p0.2.1 rfl p0.2.2 rfl
      | n + 3 => simp at hc_pos
    | tan01 t =>
      rw [hk] at heok
      unfold eqKindOk at heok; dsimp only at heok
      split_ifs at heok with ht
      simp only [Bool.and_eq_true, beq_iff_eq] at heok
      rcases heok with ⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hdet0⟩, hlt⟩
      let p0 := triK ⟨t, ht⟩
      have hdom_p := triK_domain ⟨t, ht⟩
      have ha1' : (-1 : ℝ) < p0.1.eval := by
        have hv := KVal.eval_pos_of_isPos ha1; simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
      have ha2' : p0.1.eval < 0.3 := by
        have hv := KVal.eval_pos_of_isPos ha2; simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
      have hb1' : (-1 : ℝ) < p0.2.1.eval := by
        have hv := KVal.eval_pos_of_isPos hb1; simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
      have hb2' : p0.2.1.eval < 0.3 := by
        have hv := KVal.eval_pos_of_isPos hb2; simp only [KVal.eval_sub, KVal.eval_ofRat] at hv; push_cast at hv; linarith
      have hdetR0 : 1 + 2 * p0.1.eval * p0.2.1.eval * p0.2.2.eval - p0.1.eval ^ 2 - p0.2.1.eval ^ 2 - p0.2.2.eval ^ 2 = 0 := by
        have hv := congrArg KVal.eval hdet0
        rw [detK_eval, KVal.eval_zero] at hv; exact hv
      have hltR : p0.1.eval < p0.2.1.eval * p0.2.2.eval := by
        have hv := KVal.eval_pos_of_isPos hlt
        simp only [KVal.eval_sub, KVal.eval_mul] at hv; linarith
      unfold eqRowK
      simp only [Nat.mod_eq_of_lt ht]
      exact tan01_deriv_zero cert.d C hC_sym G H hGsym hHsym β hSlackGH_dom
        p0.1 p0.2.1 p0.2.2 ⟨ha1', ha2'⟩ ⟨hb1', hb2'⟩ hdom_p.2.2.1 hdetR0 hltR (hSlackGH_tri0 ⟨t, ht⟩)
  have hrows_len : ∀ r ∈ certRows cert, r.length = (evalRowZero cert.d).length := by
    intro r hr
    unfold certRows at hr
    simp only [List.mem_append, List.mem_map] at hr
    rcases hr with (((⟨t, _, rfl⟩ | ⟨p', _, rfl⟩) | ⟨g', _, rfl⟩) | ⟨e', _, rfl⟩) | ⟨m', _, rfl⟩
    · simp [evalRowVal_len]
    · simp [psdRowK_len]
    · simp [ghRowK_len]
    · simp [eqRowK_len]
    · simp [muRowK_len]
  have hrows_nn : ∀ r ∈ certRows cert, 0 ≤ dotK r vars := by
    intro r hr
    unfold certRows at hr
    simp only [List.mem_append, List.mem_map] at hr
    rcases hr with (((⟨t, ht_m, rfl⟩ | ⟨p', hp_m, rfl⟩) | ⟨g', hg_m, rfl⟩) | ⟨e', he_m, rfl⟩) | ⟨m', hm_m, rfl⟩
    · rcases htri t ht_m with ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hdet⟩, hw⟩
      rw [dotK_smul, KVal.eval_ofRat]
      have hdom_t : cTriangleDomain (KVal.ofRat t.a).eval (KVal.ofRat t.b).eval (KVal.ofRat t.c).eval := by
        simp only [KVal.eval_ofRat]
        have ha2' : (t.a : ℝ) ≤ 0.3 := le_trans (show (t.a : ℝ) ≤ ((3 / 10 : ℚ) : ℝ) by exact_mod_cast ha2) (by norm_num)
        have hb2' : (t.b : ℝ) ≤ 0.3 := le_trans (show (t.b : ℝ) ≤ ((3 / 10 : ℚ) : ℝ) by exact_mod_cast hb2) (by norm_num)
        have hc2' : (t.c : ℝ) ≤ 0.3 := le_trans (show (t.c : ℝ) ≤ ((3 / 10 : ℚ) : ℝ) by exact_mod_cast hc2) (by norm_num)
        exact ⟨⟨by exact_mod_cast ha1, ha2'⟩, ⟨by exact_mod_cast hb1, hb2'⟩, ⟨by exact_mod_cast hc1, hc2'⟩, by exact_mod_cast hdet⟩
      rw [← slackGH_eq_dot_evalRowVal cert.d C hC_sym G H hGsym hHsym β]
      exact mul_nonneg (by exact_mod_cast hw) (hSlackGH_dom _ _ _ hdom_t)
    · rcases hpsd p' hp_m with ⟨hpk, hpw⟩
      rw [dotK_smul, KVal.eval_ofRat]
      exact mul_nonneg (by exact_mod_cast hpw.le) (dotK_psdRowK cert.d p'.k hpk p'.u C hC_psd G H β)
    · have hgw := hgh g' hg_m
      rw [dotK_smul, KVal.eval_ofRat]
      exact mul_nonneg (by exact_mod_cast hgw.le) (dotK_ghRowK cert.d g'.isH g'.v C G H hGsym hHsym hGpsd hHpsd β)
    · rw [dotK_smul, h_eq_zero e' he_m, mul_zero]
    · rcases hmu m' hm_m with ⟨⟨hmk, hmr⟩, hma⟩
      rw [dotK_smul, dotK_muRowK cert.d m'.k m'.a hmk hma _ C hC_sym G H β, mul_zero]
      exact hC_mulVec_zero ⟨m'.k, hmk⟩ _ (getD_mem_of_lt (cert.wData.getD m'.k []) (0, []) hmr) ⟨m'.a, hma⟩
  have hzero_len : (evalRowZero cert.d).length = (evalRowZero cert.d).length := rfl
  have h_sum_ge := dotK_sumRows_add cert.d (certRows cert) (evalRowZero cert.d) vars hzero_len hrows_len hrows_nn
  have hz0 : dotK (evalRowZero cert.d) vars = 0 := dotK_eq_zero_of_all _ _ fun y hy => by
    unfold evalRowZero at hy
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (((⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl <;> rfl
  change dotK (evalRowZero cert.d) vars ≤ dotK (sumRows cert.d (certRows cert)) vars at h_sum_ge
  rw [hz0, hsum_eq, dotK_constRowK, KVal.eval_ofRat] at h_sum_ge
  have hnegR : (cert.diffRhs : ℝ) < 0 := by exact_mod_cast hneg
  linarith


/-! ## 9. Fast Nat.gcd FQ checker and equivalence bridge -/

structure FQ where
  n : ℤ
  d1 : ℕ
  deriving DecidableEq, Repr

def FQ.denom (x : FQ) : ℕ := x.d1 + 1
def FQ.toQ (x : FQ) : ℚ := (x.n : ℚ) / (x.denom : ℚ)

private lemma fq_denom_nat_pos (x : FQ) : 0 < x.denom := Nat.succ_pos x.d1

private lemma fq_denom_pos (x : FQ) : (0 : ℚ) < (x.denom : ℚ) := by
  unfold FQ.denom
  exact_mod_cast Nat.succ_pos x.d1

def fqZero : FQ := ⟨0, 0⟩
def fqOne : FQ := ⟨1, 0⟩

def fqNorm (n : ℤ) (d : ℕ) : FQ :=
  if n == 0 then fqZero
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : ℤ), d / g - 1⟩

private lemma fqNorm_toQ (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (fqNorm n d).toQ = (n : ℚ) / (d : ℚ) := by
  unfold fqNorm
  split_ifs with hn
  · simp only [beq_iff_eq] at hn
    simp [fqZero, FQ.toQ, hn]
  · set g := Nat.gcd n.natAbs d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hg_dvd_n : (g : ℤ) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
    have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
    have hd_sub : d / g - 1 + 1 = d / g := Nat.sub_add_cancel hdg_pos
    have hgZ : ((g : ℤ) : ℚ) = (g : ℚ) := Int.cast_natCast g
    have hn_mulZ : n / (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hg_dvd_n
    have hn_mul : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
      calc ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)
          = ((n / (g : ℤ) : ℤ) : ℚ) * ((g : ℤ) : ℚ) := by rw [hgZ]
        _ = ((n / (g : ℤ) * (g : ℤ) : ℤ) : ℚ) := by rw [← Int.cast_mul]
        _ = (n : ℚ) := by rw [hn_mulZ]
    have hd_mulN : d / g * g = d := Nat.div_mul_cancel hg_dvd_d
    have hd_mul : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by
      rw [← Nat.cast_mul, hd_mulN]
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hdgQ : ((d / g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdg_pos.ne'
    unfold FQ.toQ FQ.denom
    rw [hd_sub, div_eq_div_iff hdgQ hdQ]
    calc ((n / (g : ℤ) : ℤ) : ℚ) * (d : ℚ)
        = ((n / (g : ℤ) : ℤ) : ℚ) * (((d / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hd_mul]
      _ = (((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)) * ((d / g : ℕ) : ℚ) := by ring
      _ = (n : ℚ) * ((d / g : ℕ) : ℚ) := by rw [hn_mul]

def fqNeg (x : FQ) : FQ := ⟨-x.n, x.d1⟩
def fqAdd (x y : FQ) : FQ :=
  if x.n == 0 then y
  else if y.n == 0 then x
  else if x.d1 == y.d1 then fqNorm (x.n + y.n) x.denom
  else fqNorm (x.n * (y.denom : ℤ) + y.n * (x.denom : ℤ)) (x.denom * y.denom)
def fqSub (x y : FQ) : FQ := fqAdd x (fqNeg y)
def fqMul (x y : FQ) : FQ :=
  if x.n == 0 || y.n == 0 then fqZero
  else if x.d1 == 0 && y.d1 == 0 then ⟨x.n * y.n, 0⟩
  else fqNorm (x.n * y.n) (x.denom * y.denom)
def fqPow (x : FQ) : ℕ → FQ
  | 0 => fqOne
  | n + 1 => fqMul (fqPow x n) x

def fqEq (x y : FQ) : Bool := decide (x.n * (y.denom : ℤ) == y.n * (x.denom : ℤ))
def fqLe (x y : FQ) : Bool := decide (x.n * (y.denom : ℤ) ≤ y.n * (x.denom : ℤ))
def fqLt (x y : FQ) : Bool := decide (x.n * (y.denom : ℤ) < y.n * (x.denom : ℤ))

@[simp] lemma fqZero_toQ : fqZero.toQ = 0 := by simp [fqZero, FQ.toQ]
@[simp] lemma fqOne_toQ : fqOne.toQ = 1 := by simp [fqOne, FQ.toQ, FQ.denom]
@[simp] lemma fqNeg_toQ (x : FQ) : (fqNeg x).toQ = -x.toQ := by
  simp only [FQ.toQ, FQ.denom, fqNeg, Int.cast_neg, neg_div]

@[simp] lemma fqAdd_toQ (x y : FQ) : (fqAdd x y).toQ = x.toQ + y.toQ := by
  unfold fqAdd
  split_ifs with hx hy hd
  · simp only [beq_iff_eq] at hx; simp [FQ.toQ, hx]
  · simp only [beq_iff_eq] at hy; simp [FQ.toQ, hy]
  · simp only [beq_iff_eq] at hd
    rw [fqNorm_toQ _ (fq_denom_nat_pos x)]
    have hdeq : (x.denom : ℚ) = (y.denom : ℚ) := by simp [FQ.denom, hd]
    simp only [FQ.toQ, hdeq, Int.cast_add, add_div]
  · rw [fqNorm_toQ _ (Nat.mul_pos (fq_denom_nat_pos x) (fq_denom_nat_pos y))]
    simp only [FQ.toQ, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [(fq_denom_pos x).ne', (fq_denom_pos y).ne']

@[simp] lemma fqSub_toQ (x y : FQ) : (fqSub x y).toQ = x.toQ - y.toQ := by
  simp [fqSub, sub_eq_add_neg]

@[simp] lemma fqMul_toQ (x y : FQ) : (fqMul x y).toQ = x.toQ * y.toQ := by
  unfold fqMul
  split_ifs with h0 h1
  · simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with hx | hy
    · simp [FQ.toQ, fqZero, hx]
    · simp [FQ.toQ, fqZero, hy]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    simp [FQ.toQ, FQ.denom, h1.1, h1.2]
  · rw [fqNorm_toQ _ (Nat.mul_pos (fq_denom_nat_pos x) (fq_denom_nat_pos y))]
    simp only [FQ.toQ, Int.cast_mul, Nat.cast_mul]
    field_simp [(fq_denom_pos x).ne', (fq_denom_pos y).ne']

@[simp] lemma fqPow_toQ (x : FQ) (n : ℕ) : (fqPow x n).toQ = x.toQ ^ n := by
  induction n with
  | zero => rw [fqPow, fqOne_toQ, pow_zero]
  | succ n ih => rw [fqPow, fqMul_toQ, ih, pow_succ]

lemma fqEq_sound {x y : FQ} (h : fqEq x y = true) : x.toQ = y.toQ := by
  unfold fqEq at h
  simp only [decide_eq_true_eq, beq_iff_eq] at h
  have hQ : (x.n : ℚ) * (y.denom : ℚ) = (y.n : ℚ) * (x.denom : ℚ) := by exact_mod_cast h
  simp only [FQ.toQ]
  exact (div_eq_div_iff (fq_denom_pos x).ne' (fq_denom_pos y).ne').mpr hQ

lemma fqLe_sound {x y : FQ} (h : fqLe x y = true) : x.toQ ≤ y.toQ := by
  unfold fqLe at h
  simp only [decide_eq_true_eq] at h
  have hQ : (x.n : ℚ) * (y.denom : ℚ) ≤ (y.n : ℚ) * (x.denom : ℚ) := by exact_mod_cast h
  simp only [FQ.toQ]
  exact (div_le_div_iff₀ (fq_denom_pos x) (fq_denom_pos y)).mpr hQ

lemma fqLt_sound {x y : FQ} (h : fqLt x y = true) : x.toQ < y.toQ := by
  unfold fqLt at h
  simp only [decide_eq_true_eq] at h
  have hQ : (x.n : ℚ) * (y.denom : ℚ) < (y.n : ℚ) * (x.denom : ℚ) := by exact_mod_cast h
  simp only [FQ.toQ]
  exact (div_lt_div_iff₀ (fq_denom_pos x) (fq_denom_pos y)).mpr hQ

abbrev KValF := FQ × FQ

def KValF.toK (x : KValF) : KVal := (x.1.toQ, x.2.toQ)
def KValF.ofFQ (r : FQ) : KValF := (r, fqZero)
def KValF.neg (x : KValF) : KValF := (fqNeg x.1, fqNeg x.2)
def KValF.add (x y : KValF) : KValF := (fqAdd x.1 y.1, fqAdd x.2 y.2)
def KValF.sub (x y : KValF) : KValF := (fqSub x.1 y.1, fqSub x.2 y.2)
def KValF.mul (x y : KValF) : KValF :=
  (fqAdd (fqMul x.1 y.1) (fqMul ⟨1729, 0⟩ (fqMul x.2 y.2)), fqAdd (fqMul x.1 y.2) (fqMul x.2 y.1))
def KValF.smulQ (r : FQ) (x : KValF) : KValF := (fqMul r x.1, fqMul r x.2)
def KValF.pow : KValF → ℕ → KValF
  | _, 0 => KValF.ofFQ fqOne
  | x, n + 1 => KValF.mul (KValF.pow x n) x
def KValF.eqb (x y : KValF) : Bool := fqEq x.1 y.1 && fqEq x.2 y.2

def KValF.isNonneg (x : KValF) : Bool :=
  (fqLe fqZero x.2 && fqLe fqZero (fqAdd x.1 (fqMul ⟨41, 0⟩ x.2))) ||
  (fqLt x.2 fqZero && fqLe fqZero (fqAdd x.1 (fqMul ⟨42, 0⟩ x.2)))

def KValF.isPos (x : KValF) : Bool :=
  (fqLe fqZero x.2 && fqLt fqZero (fqAdd x.1 (fqMul ⟨41, 0⟩ x.2))) ||
  (fqLt x.2 fqZero && fqLt fqZero (fqAdd x.1 (fqMul ⟨42, 0⟩ x.2)))

@[simp] lemma KValF.toK_zero : KValF.toK (fqZero, fqZero) = (0, 0) := by
  simp [KValF.toK]
@[simp] lemma KValF.toK_ofFQ (r : FQ) : (KValF.ofFQ r).toK = KVal.ofRat r.toQ := by
  simp [KValF.toK, KValF.ofFQ, KVal.ofRat]
@[simp] lemma KValF.toK_neg (x : KValF) : x.neg.toK = x.toK.neg := by
  simp [KValF.toK, KValF.neg, KVal.neg]
@[simp] lemma KValF.toK_add (x y : KValF) : (x.add y).toK = x.toK.add y.toK := by
  simp [KValF.toK, KValF.add, KVal.add]
@[simp] lemma KValF.toK_sub (x y : KValF) : (x.sub y).toK = x.toK.sub y.toK := by
  simp [KValF.toK, KValF.sub, KVal.sub]
@[simp] lemma KValF.toK_mul (x y : KValF) : (x.mul y).toK = x.toK.mul y.toK := by
  have h1729 : (⟨1729, 0⟩ : FQ).toQ = 1729 := by norm_num [FQ.toQ, FQ.denom]
  simp [KValF.toK, KValF.mul, KVal.mul, h1729, mul_assoc]
@[simp] lemma KValF.toK_smulQ (r : FQ) (x : KValF) : (x.smulQ r).toK = x.toK.smulQ r.toQ := by
  simp [KValF.toK, KValF.smulQ, KVal.smulQ]
@[simp] lemma KValF.toK_pow (x : KValF) (n : ℕ) : (x.pow n).toK = x.toK.pow n := by
  induction n with
  | zero => rw [KValF.pow, KVal.pow, KValF.toK_ofFQ, fqOne_toQ]
  | succ n ih => rw [KValF.pow, KVal.pow, KValF.toK_mul, ih]

lemma KValF.toK_eq_of_eqb {x y : KValF} (h : x.eqb y = true) : x.toK = y.toK := by
  unfold KValF.eqb at h
  simp only [Bool.and_eq_true] at h
  exact Prod.ext (fqEq_sound h.1) (fqEq_sound h.2)

lemma KValF.isPos_toK {x : KValF} (h : x.isPos = true) : x.toK.isPos = true := by
  have hc41 : (⟨41, 0⟩ : FQ).toQ = 41 := by norm_num [FQ.toQ, FQ.denom]
  have hc42 : (⟨42, 0⟩ : FQ).toQ = 42 := by norm_num [FQ.toQ, FQ.denom]
  unfold KValF.isPos at h
  unfold KVal.isPos
  simp only [Bool.or_eq_true, Bool.and_eq_true, KValF.toK] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have h1' := fqLe_sound h1
    have h2' := fqLt_sound h2
    simp only [fqZero_toQ, fqAdd_toQ, fqMul_toQ, hc41] at h1' h2'
    exact ⟨decide_eq_true h1', decide_eq_true h2'⟩
  · right
    have h1' := fqLt_sound h1
    have h2' := fqLt_sound h2
    simp only [fqZero_toQ, fqAdd_toQ, fqMul_toQ, hc42] at h1' h2'
    exact ⟨decide_eq_true h1', decide_eq_true h2'⟩

abbrev DKF := KValF × KValF
def DKF.toDK (x : DKF) : DK := (x.1.toK, x.2.toK)
def DKF.ofK (x : KValF) : DKF := (x, (fqZero, fqZero))
def DKF.ofFQ (r : FQ) : DKF := DKF.ofK (KValF.ofFQ r)
def DKF.add (x y : DKF) : DKF := (x.1.add y.1, x.2.add y.2)
def DKF.sub (x y : DKF) : DKF := (x.1.sub y.1, x.2.sub y.2)
def DKF.smulQ (r : FQ) (x : DKF) : DKF := (x.1.smulQ r, x.2.smulQ r)
def DKF.mul (x y : DKF) : DKF := (x.1.mul y.1, (x.1.mul y.2).add (x.2.mul y.1))
def DKF.pow : DKF → ℕ → DKF
  | _, 0 => DKF.ofFQ fqOne
  | x, n + 1 => DKF.mul (DKF.pow x n) x

@[simp] lemma DKF.toDK_ofK (x : KValF) : (DKF.ofK x).toDK = DK.ofK x.toK := by
  simp [DKF.toDK, DKF.ofK, DK.ofK]
@[simp] lemma DKF.toDK_ofFQ (r : FQ) : (DKF.ofFQ r).toDK = DK.ofRat r.toQ := by
  simp [DKF.ofFQ, DK.ofRat]
@[simp] lemma DKF.toDK_add (x y : DKF) : (x.add y).toDK = x.toDK.add y.toDK := by
  simp [DKF.toDK, DKF.add, DK.add]
@[simp] lemma DKF.toDK_sub (x y : DKF) : (x.sub y).toDK = x.toDK.sub y.toDK := by
  simp [DKF.toDK, DKF.sub, DK.sub]
@[simp] lemma DKF.toDK_smulQ (r : FQ) (x : DKF) : (x.smulQ r).toDK = x.toDK.smulQ r.toQ := by
  simp [DKF.toDK, DKF.smulQ, DK.smulQ]
@[simp] lemma DKF.toDK_mul (x y : DKF) : (x.mul y).toDK = x.toDK.mul y.toDK := by
  simp [DKF.toDK, DKF.mul, DK.mul]
@[simp] lemma DKF.toDK_pow (x : DKF) (n : ℕ) : (x.pow n).toDK = x.toDK.pow n := by
  induction n with
  | zero => rw [DKF.pow, DK.pow, DKF.toDK_ofFQ, fqOne_toQ]
  | succ n ih => rw [DKF.pow, DK.pow, DKF.toDK_mul, ih]

def projPairKF (a b c : DKF) : ℕ → DKF × DKF
  | 0 => (c.sub (a.mul b), DKF.ofFQ fqOne)
  | k + 1 =>
    let p := projPairKF a b c k
    let u2 := (DKF.ofFQ fqOne).sub (a.pow 2)
    let v2 := (DKF.ofFQ fqOne).sub (b.pow 2)
    let nxt := (((c.sub (a.mul b)).smulQ ⟨2, 0⟩).mul p.1).sub ((u2.mul v2).mul p.2)
    (nxt, p.1)

def projKF (a b c : DKF) (k : ℕ) : DKF := (projPairKF a b c k).2

@[simp] lemma projPairKF_toDK (a b c : DKF) (k : ℕ) :
    ((projPairKF a b c k).1.toDK, (projPairKF a b c k).2.toDK) = projPairK a.toDK b.toDK c.toDK k := by
  induction k with
  | zero => simp [projPairKF, projPairK]
  | succ k ih =>
    have h1 : (projPairKF a b c k).1.toDK = (projPairK a.toDK b.toDK c.toDK k).1 := congrArg Prod.fst ih
    have h2 : (projPairKF a b c k).2.toDK = (projPairK a.toDK b.toDK c.toDK k).2 := congrArg Prod.snd ih
    have hc2 : (⟨2, 0⟩ : FQ).toQ = 2 := by norm_num [FQ.toQ, FQ.denom]
    simp only [projPairKF, projPairK, DKF.toDK_sub, DKF.toDK_mul, DKF.toDK_pow, DKF.toDK_smulQ,
      DKF.toDK_ofFQ, fqOne_toQ, h1, h2, hc2]

@[simp] lemma projKF_toDK (a b c : DKF) (k : ℕ) :
    (projKF a b c k).toDK = projK a.toDK b.toDK c.toDK k := by
  exact congrArg Prod.snd (projPairKF_toDK a b c k)

def kerJetKF (k i j : ℕ) (a b c : DKF) : DKF :=
  let tA := (((DKF.ofFQ fqOne).sub (a.pow 2)).pow k).mul ((a.pow i).mul (a.pow j))
  let tB := (((DKF.ofFQ fqOne).sub (b.pow 2)).pow k).mul ((b.pow i).mul (b.pow j))
  let tC := (((DKF.ofFQ fqOne).sub (c.pow 2)).pow k).mul ((c.pow i).mul (c.pow j))
  let diag := ((tA.add tB).add tC).smulQ ⟨1, 5⟩
  let cAB := ((((a.pow i).mul (b.pow j)).add ((b.pow i).mul (a.pow j))).mul (projKF a b c k)).smulQ ⟨1, 1⟩
  let cAC := ((((a.pow i).mul (c.pow j)).add ((c.pow i).mul (a.pow j))).mul (projKF a c b k)).smulQ ⟨1, 1⟩
  let cBC := ((((b.pow i).mul (c.pow j)).add ((c.pow i).mul (b.pow j))).mul (projKF b c a k)).smulQ ⟨1, 1⟩
  ((diag.add cAB).add cAC).add cBC

@[simp] lemma kerJetKF_toDK (k i j : ℕ) (a b c : DKF) :
    (kerJetKF k i j a b c).toDK = kerJetK k i j a.toDK b.toDK c.toDK := by
  have h16 : (⟨1, 5⟩ : FQ).toQ = 1 / 6 := by norm_num [FQ.toQ, FQ.denom]
  have h12 : (⟨1, 1⟩ : FQ).toQ = 1 / 2 := by norm_num [FQ.toQ, FQ.denom]
  simp only [kerJetKF, kerJetK, DKF.toDK_add, DKF.toDK_sub, DKF.toDK_mul, DKF.toDK_pow,
    DKF.toDK_smulQ, DKF.toDK_ofFQ, fqOne_toQ, projKF_toDK, h16, h12]

def specTermJetF (isH : Bool) (i j : ℕ) (t u v : DKF) : DKF :=
  let base1 := ((DKF.ofFQ ⟨3, 9⟩).sub t).mul ((t.add (DKF.ofFQ ⟨9, 9⟩)).pow 2)
  let base2 := (((t.pow 2).add (t.smulQ ⟨73, 99⟩)).add (DKF.ofFQ ⟨9, 99⟩)).pow 2
  let extra := if isH then (DKF.ofFQ ⟨3, 9⟩).sub t else (DKF.ofFQ fqOne).add t
  let q1 := ((((DKF.ofFQ fqOne).add t).mul (((DKF.ofFQ ⟨73, 24⟩).sub (DKF.ofFQ fqOne)).sub t)).smulQ ⟨1, 2⟩).sub ((u.add v).pow 2)
  (((base1.mul base2).mul extra).mul ((t.pow i).mul (t.pow j))).mul q1

@[simp] lemma specTermJetF_toDK (isH : Bool) (i j : ℕ) (t u v : DKF) :
    (specTermJetF isH i j t u v).toDK = specTermJet isH i j t.toDK u.toDK v.toDK := by
  have h310 : (⟨3, 9⟩ : FQ).toQ = 3 / 10 := by norm_num [FQ.toQ, FQ.denom]
  have h910 : (⟨9, 9⟩ : FQ).toQ = 9 / 10 := by norm_num [FQ.toQ, FQ.denom]
  have h73100 : (⟨73, 99⟩ : FQ).toQ = 73 / 100 := by norm_num [FQ.toQ, FQ.denom]
  have h9100 : (⟨9, 99⟩ : FQ).toQ = 9 / 100 := by norm_num [FQ.toQ, FQ.denom]
  have h7325 : (⟨73, 24⟩ : FQ).toQ = 73 / 25 := by norm_num [FQ.toQ, FQ.denom]
  have h13 : (⟨1, 2⟩ : FQ).toQ = 1 / 3 := by norm_num [FQ.toQ, FQ.denom]
  cases isH <;> simp only [specTermJetF, specTermJet, Bool.false_eq_true, ↓reduceIte,
    DKF.toDK_mul, DKF.toDK_pow, DKF.toDK_sub, DKF.toDK_add, DKF.toDK_smulQ, DKF.toDK_ofFQ,
    fqOne_toQ, h310, h910, h73100, h9100, h7325, h13]

def specJetKF (isH : Bool) (i j : ℕ) (a b c : DKF) : DKF :=
  ((specTermJetF isH i j a b c).add (specTermJetF isH i j b a c)).add (specTermJetF isH i j c a b)

@[simp] lemma specJetKF_toDK (isH : Bool) (i j : ℕ) (a b c : DKF) :
    (specJetKF isH i j a b c).toDK = specJetK isH i j a.toDK b.toDK c.toDK := by
  simp [specJetKF, specJetK]

def linIdJetKF (j : ℕ) (a b c : DKF) : DKF :=
  let s1 := (((a.pow j).mul (b.add c)).add ((b.pow j).mul (a.add c))).add ((c.pow j).mul (a.add b))
  let s2 := ((((DKF.ofFQ fqOne).add a).mul (a.pow j)).add (((DKF.ofFQ fqOne).add b).mul (b.pow j))).add (((DKF.ofFQ fqOne).add c).mul (c.pow j))
  s1.add (s2.smulQ ⟨1, 2⟩)

@[simp] lemma linIdJetKF_toDK (j : ℕ) (a b c : DKF) :
    (linIdJetKF j a b c).toDK = linIdJetK j a.toDK b.toDK c.toDK := by
  have h13 : (⟨1, 2⟩ : FQ).toQ = 1 / 3 := by norm_num [FQ.toQ, FQ.denom]
  simp only [linIdJetKF, linIdJetK, DKF.toDK_add, DKF.toDK_smulQ, DKF.toDK_mul, DKF.toDK_pow,
    DKF.toDK_ofFQ, fqOne_toQ, h13]

def constJetKF (a b c : DKF) : DKF :=
  ((((a.pow 2).add (b.pow 2)).add (c.pow 2)).smulQ ⟨1, 5⟩).sub (DKF.ofFQ ⟨16787, 139999⟩)

@[simp] lemma constJetKF_toDK (a b c : DKF) :
    (constJetKF a b c).toDK = constJetK a.toDK b.toDK c.toDK := by
  have h16 : (⟨1, 5⟩ : FQ).toQ = 1 / 6 := by norm_num [FQ.toQ, FQ.denom]
  have hc : (⟨16787, 139999⟩ : FQ).toQ = 16787 / 140000 := by norm_num [FQ.toQ, FQ.denom]
  simp only [constJetKF, constJetK, DKF.toDK_sub, DKF.toDK_smulQ, DKF.toDK_add, DKF.toDK_pow,
    DKF.toDK_ofFQ, h16, hc]

def evalRowKF (d : ℕ) (ja jb jc : DKF) : List DKF :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
        (kerJetKF k.1 i.1 j.1 ja jb jc).smulQ (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      (specJetKF false i.1 j.1 ja jb jc).smulQ (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩)
  let hPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      (specJetKF true i.1 j.1 ja jb jc).smulQ (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩)
  let bPart := (List.finRange (2 * d + 1)).map fun j => linIdJetKF j.1 ja jb jc
  cPart ++ gPart ++ hPart ++ bPart ++ [constJetKF ja jb jc]

private lemma smulQ_ite_one_two (p : Prop) [Decidable p] (x : DKF) :
    (x.smulQ (if p then (⟨1, 0⟩ : FQ) else ⟨2, 0⟩)).toDK =
      x.toDK.smulQ (if p then (1 : ℚ) else 2) := by
  by_cases h : p
  · simp only [h, ↓reduceIte, DKF.toDK_smulQ]; norm_num [FQ.toQ, FQ.denom]
  · simp only [h, ite_false, DKF.toDK_smulQ]; norm_num [FQ.toQ, FQ.denom]

private lemma evalRowKF_cPart (d : ℕ) (ja jb jc : DKF) :
    ((List.finRange (d + 1)).flatMap fun k =>
      (List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
          (kerJetKF k.1 i.1 j.1 ja jb jc).smulQ (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩)).map DKF.toDK =
    ((List.finRange (d + 1)).flatMap fun k =>
      (List.finRange (d - k.1 + 1)).flatMap fun i =>
        ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
          (kerJetK k.1 i.1 j.1 ja.toDK jb.toDK jc.toDK).smulQ (if i = j then 1 else 2)) := by
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  refine congrArg List.flatten (List.map_congr_left fun k _ => congrArg List.flatten
    (List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_))
  rw [smulQ_ite_one_two (i = j), kerJetKF_toDK]

private lemma evalRowKF_sPart (isH : Bool) (d : ℕ) (ja jb jc : DKF) :
    ((List.finRange (d - 4)).flatMap fun i =>
      ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
        (specJetKF isH i.1 j.1 ja jb jc).smulQ (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩)).map DKF.toDK =
    ((List.finRange (d - 4)).flatMap fun i =>
      ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
        (specJetK isH i.1 j.1 ja.toDK jb.toDK jc.toDK).smulQ (if i = j then 1 else 2)) := by
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  refine congrArg List.flatten (List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_)
  rw [smulQ_ite_one_two (i = j), specJetKF_toDK]

private lemma evalRowKF_bPart (d : ℕ) (ja jb jc : DKF) :
    ((List.finRange (2 * d + 1)).map fun j => linIdJetKF j.1 ja jb jc).map DKF.toDK =
    ((List.finRange (2 * d + 1)).map fun j => linIdJetK j.1 ja.toDK jb.toDK jc.toDK) := by
  simp only [List.map_map, Function.comp_def, linIdJetKF_toDK]

@[simp] lemma evalRowKF_toDK (d : ℕ) (ja jb jc : DKF) :
    (evalRowKF d ja jb jc).map DKF.toDK = evalRowK d ja.toDK jb.toDK jc.toDK := by
  dsimp only [evalRowKF, evalRowK]
  rw [List.map_append, List.map_append, List.map_append, List.map_append]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact evalRowKF_cPart d ja jb jc
        · exact evalRowKF_sPart false d ja jb jc
      · exact evalRowKF_sPart true d ja jb jc
    · exact evalRowKF_bPart d ja jb jc
  · rw [List.map_singleton, constJetKF_toDK]

def evalRowValF (d : ℕ) (a b c : KValF) : List KValF :=
  (evalRowKF d (DKF.ofK a) (DKF.ofK b) (DKF.ofK c)).map Prod.fst

def evalRowDerF (d : ℕ) (ja jb jc : DKF) : List KValF :=
  (evalRowKF d ja jb jc).map Prod.snd

@[simp] lemma evalRowValF_toK (d : ℕ) (a b c : KValF) :
    (evalRowValF d a b c).map KValF.toK = evalRowVal d a.toK b.toK c.toK := by
  unfold evalRowValF evalRowVal
  rw [List.map_map]
  have h : (KValF.toK ∘ Prod.fst : DKF → KVal) = Prod.fst ∘ DKF.toDK := rfl
  rw [h, ← List.map_map, evalRowKF_toDK, DKF.toDK_ofK, DKF.toDK_ofK, DKF.toDK_ofK]

@[simp] lemma evalRowDerF_toK (d : ℕ) (ja jb jc : DKF) :
    (evalRowDerF d ja jb jc).map KValF.toK = evalRowDer d ja.toDK jb.toDK jc.toDK := by
  unfold evalRowDerF evalRowDer
  rw [List.map_map]
  have h : (KValF.toK ∘ Prod.snd : DKF → KVal) = Prod.snd ∘ DKF.toDK := rfl
  rw [h, ← List.map_map, evalRowKF_toDK]

def triKF (t : Fin 10) : KValF × KValF × KValF :=
  match t with
  | ⟨0, _⟩ => ((⟨-27, 99⟩, ⟨1, 99⟩), (⟨3, 9⟩, ⟨0, 0⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨1, _⟩ => ((⟨-73, 199⟩, ⟨-1, 199⟩), (⟨-73, 199⟩, ⟨-1, 199⟩), (⟨-27, 99⟩, ⟨1, 99⟩))
  | ⟨2, _⟩ => ((⟨-9, 9⟩, ⟨0, 0⟩), (⟨-27, 99⟩, ⟨1, 99⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨3, _⟩ => ((⟨-27, 99⟩, ⟨-1, 99⟩), (⟨3, 9⟩, ⟨0, 0⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨4, _⟩ => ((⟨-73, 199⟩, ⟨-1, 199⟩), (⟨3, 9⟩, ⟨0, 0⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨5, _⟩ => ((⟨-9, 9⟩, ⟨0, 0⟩), (⟨-73, 199⟩, ⟨-1, 199⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨6, _⟩ => ((⟨-73, 199⟩, ⟨1, 199⟩), (⟨3, 9⟩, ⟨0, 0⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨7, _⟩ => ((⟨-9, 9⟩, ⟨0, 0⟩), (⟨-73, 199⟩, ⟨1, 199⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨8, _⟩ => ((⟨-9, 9⟩, ⟨0, 0⟩), (⟨-27, 99⟩, ⟨-1, 99⟩), (⟨3, 9⟩, ⟨0, 0⟩))
  | ⟨9, _⟩ => ((⟨-27, 99⟩, ⟨-1, 99⟩), (⟨-73, 199⟩, ⟨1, 199⟩), (⟨-73, 199⟩, ⟨1, 199⟩))

lemma triKF_toK (t : Fin 10) :
    ((triKF t).1.toK, (triKF t).2.1.toK, (triKF t).2.2.toK) = triK t := by
  fin_cases t <;> norm_num [triKF, triK, KValF.toK, FQ.toQ, FQ.denom]

def detKF (a b c : KValF) : KValF :=
  ((((KValF.ofFQ fqOne).add (KValF.smulQ ⟨2, 0⟩ ((a.mul b).mul c))).sub (a.pow 2)).sub (b.pow 2)).sub (c.pow 2)

@[simp] lemma detKF_toK (a b c : KValF) : (detKF a b c).toK = detK a.toK b.toK c.toK := by
  have hc2 : (⟨2, 0⟩ : FQ).toQ = 2 := by norm_num [FQ.toQ, FQ.denom]
  simp only [detKF, detK, KValF.toK_sub, KValF.toK_add, KValF.toK_ofFQ, fqOne_toQ,
    KValF.toK_smulQ, hc2, KValF.toK_mul, KValF.toK_pow]

def evalRowZeroF (d : ℕ) : List KValF :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => (fqZero, fqZero)
  cPart ++ gPart ++ hPart ++ bPart ++ [(fqZero, fqZero)]

@[simp] lemma evalRowZeroF_toK (d : ℕ) : (evalRowZeroF d).map KValF.toK = evalRowZero d := by
  unfold evalRowZeroF evalRowZero
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_cons, List.map_nil, KValF.toK_zero]

def constRowKF (d : ℕ) (x : KValF) : List KValF :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => (fqZero, fqZero)
  cPart ++ gPart ++ hPart ++ bPart ++ [x]

@[simp] lemma constRowKF_toK (d : ℕ) (x : KValF) : (constRowKF d x).map KValF.toK = constRowK d x.toK := by
  unfold constRowKF constRowK
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_cons, List.map_nil, KValF.toK_zero]

lemma constRowKF_len (d : ℕ) (x : KValF) : (constRowKF d x).length = (evalRowZero d).length := by
  rw [← List.length_map KValF.toK, constRowKF_toK, constRowK_len]

def psdRowKF (d kTarget : ℕ) (u : List KValF) : List KValF :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
        if k.1 = kTarget then
          ((u.getD i.1 (fqZero, fqZero)).mul (u.getD j.1 (fqZero, fqZero))).neg.smulQ (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩)
        else (fqZero, fqZero)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => (fqZero, fqZero)
  cPart ++ gPart ++ hPart ++ bPart ++ [(fqZero, fqZero)]

private lemma getD_map_toK (u : List KValF) (i : ℕ) :
    (u.getD i (fqZero, fqZero)).toK = (u.map KValF.toK).getD i (0, 0) := by
  induction u generalizing i with
  | nil => exact KValF.toK_zero
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private lemma getD_map_toQ (v : List FQ) (i : ℕ) :
    (v.getD i fqZero).toQ = (v.map FQ.toQ).getD i 0 := by
  induction v generalizing i with
  | nil => exact fqZero_toQ
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private lemma kvalf_smulQ_ite_one_two (p : Prop) [Decidable p] (x : KValF) :
    (x.smulQ (if p then (⟨1, 0⟩ : FQ) else ⟨2, 0⟩)).toK =
      x.toK.smulQ (if p then (1 : ℚ) else 2) := by
  by_cases h : p <;> norm_num [h, KValF.toK_smulQ, FQ.toQ, FQ.denom]

@[simp] lemma psdRowKF_toK (d kTarget : ℕ) (u : List KValF) :
    (psdRowKF d kTarget u).map KValF.toK = psdRowK d kTarget (u.map KValF.toK) := by
  unfold psdRowKF psdRowK
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_cons, List.map_nil, KValF.toK_zero]
  congr 1; congr 1; congr 1; congr 1
  refine congrArg List.flatten (List.map_congr_left fun k _ => congrArg List.flatten
    (List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_))
  by_cases h : k.1 = kTarget
  · simp only [h, ↓reduceIte, kvalf_smulQ_ite_one_two, KValF.toK_neg, KValF.toK_mul, getD_map_toK]
  · simp only [h, ite_false, KValF.toK_zero]

def ghRowKF (d : ℕ) (isH : Bool) (v : List FQ) : List KValF :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      if !isH then KValF.ofFQ (fqMul (fqNeg (fqMul (v.getD i.1 fqZero) (v.getD j.1 fqZero))) (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩))
      else (fqZero, fqZero)
  let hPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun j =>
      if isH then KValF.ofFQ (fqMul (fqNeg (fqMul (v.getD i.1 fqZero) (v.getD j.1 fqZero))) (if i = j then ⟨1, 0⟩ else ⟨2, 0⟩))
      else (fqZero, fqZero)
  let bPart := (List.finRange (2 * d + 1)).map fun _ => (fqZero, fqZero)
  cPart ++ gPart ++ hPart ++ bPart ++ [(fqZero, fqZero)]

private lemma fq_mul_ite_one_two (p : Prop) [Decidable p] (x : FQ) :
    (fqMul x (if p then (⟨1, 0⟩ : FQ) else ⟨2, 0⟩)).toQ =
      x.toQ * (if p then (1 : ℚ) else 2) := by
  by_cases h : p
  · simp only [h, ↓reduceIte, fqMul_toQ]; norm_num [FQ.toQ, FQ.denom]
  · simp only [h, ite_false, fqMul_toQ]; norm_num [FQ.toQ, FQ.denom]

@[simp] lemma ghRowKF_toK (d : ℕ) (isH : Bool) (v : List FQ) :
    (ghRowKF d isH v).map KValF.toK = ghRowK d isH (v.map FQ.toQ) := by
  unfold ghRowKF ghRowK
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_cons, List.map_nil, KValF.toK_zero]
  congr 1; congr 1; congr 1
  · congr 1
    refine congrArg List.flatten (List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_)
    cases isH
    · simp only [Bool.not_false, ↓reduceIte, KValF.toK_ofFQ]
      rw [fq_mul_ite_one_two, fqNeg_toQ, fqMul_toQ, getD_map_toQ, getD_map_toQ]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, KValF.toK_zero]
  · refine congrArg List.flatten (List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_)
    cases isH
    · simp only [Bool.false_eq_true, ↓reduceIte, KValF.toK_zero]
    · simp only [↓reduceIte, KValF.toK_ofFQ]
      rw [fq_mul_ite_one_two, fqNeg_toQ, fqMul_toQ, getD_map_toQ, getD_map_toQ]

def muRowKF (d kTarget aTarget : ℕ) (w : List FQ) : List KValF :=
  let cPart := (List.finRange (d + 1)).flatMap fun k =>
    (List.finRange (d - k.1 + 1)).flatMap fun i =>
      ((List.finRange (d - k.1 + 1)).filter fun j => i.1 ≤ j.1).map fun j =>
        if k.1 = kTarget then
          let cval : FQ :=
            if i = j then (if i.1 = aTarget then w.getD i.1 fqZero else fqZero)
            else if i.1 = aTarget then w.getD j.1 fqZero
            else if j.1 = aTarget then w.getD i.1 fqZero
            else fqZero
          KValF.ofFQ (fqNeg cval)
        else (fqZero, fqZero)
  let gPart := (List.finRange (d - 4)).flatMap fun i =>
    ((List.finRange (d - 4)).filter fun j => i.1 ≤ j.1).map fun _ => (fqZero, fqZero)
  let hPart := gPart
  let bPart := (List.finRange (2 * d + 1)).map fun _ => (fqZero, fqZero)
  cPart ++ gPart ++ hPart ++ bPart ++ [(fqZero, fqZero)]

@[simp] lemma muRowKF_toK (d kTarget aTarget : ℕ) (w : List FQ) :
    (muRowKF d kTarget aTarget w).map KValF.toK = muRowK d kTarget aTarget (w.map FQ.toQ) := by
  unfold muRowKF muRowK
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_cons, List.map_nil, KValF.toK_zero]
  congr 1; congr 1; congr 1; congr 1
  refine congrArg List.flatten (List.map_congr_left fun k _ => congrArg List.flatten
    (List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_))
  by_cases h : k.1 = kTarget
  · simp only [h, ↓reduceIte, KValF.toK_ofFQ, fqNeg_toQ]
    congr 2
    split_ifs
    · exact getD_map_toQ w i.1
    · exact fqZero_toQ
    · exact getD_map_toQ w j.1
    · exact getD_map_toQ w i.1
    · exact fqZero_toQ
  · simp only [h, ite_false, KValF.toK_zero]

def eqRowKF (d : ℕ) (k : EqKind) : List KValF :=
  match k with
  | .val tidx =>
    let p := triKF ⟨tidx % 10, Nat.mod_lt _ (by decide)⟩
    evalRowValF d p.1 p.2.1 p.2.2
  | .deriv tidx coord =>
    let p := triKF ⟨tidx % 10, Nat.mod_lt _ (by decide)⟩
    match coord with
    | 0 => evalRowDerF d (p.1, (fqOne, fqZero)) (DKF.ofK p.2.1) (DKF.ofK p.2.2)
    | 1 => evalRowDerF d (DKF.ofK p.1) (p.2.1, (fqOne, fqZero)) (DKF.ofK p.2.2)
    | _ => evalRowDerF d (DKF.ofK p.1) (DKF.ofK p.2.1) (p.2.2, (fqOne, fqZero))
  | .tan01 tidx =>
    let p := triKF ⟨tidx % 10, Nat.mod_lt _ (by decide)⟩
    let detA := KValF.smulQ ⟨2, 0⟩ ((p.2.1.mul p.2.2).sub p.1)
    let negDetB := KValF.smulQ ⟨2, 0⟩ (p.2.1.sub (p.1.mul p.2.2))
    evalRowDerF d (p.1, negDetB) (p.2.1, detA) (DKF.ofK p.2.2)

@[simp] lemma eqRowKF_toK (d : ℕ) (k : EqKind) :
    (eqRowKF d k).map KValF.toK = eqRowK d k := by
  have hc2 : (⟨2, 0⟩ : FQ).toQ = 2 := by norm_num [FQ.toQ, FQ.denom]
  have h10 (x : KValF) : DKF.toDK (x, (fqOne, fqZero)) = (x.toK, (1, 0)) := by
    simp only [DKF.toDK, KValF.toK, fqOne_toQ, fqZero_toQ]
  have htr : ∀ t : Fin 10, (triKF t).1.toK = (triK t).1 ∧ (triKF t).2.1.toK = (triK t).2.1 ∧ (triKF t).2.2.toK = (triK t).2.2 :=
    fun t => by have h := triKF_toK t; exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩
  cases k with
  | val t =>
    unfold eqRowKF eqRowK
    have ht := htr ⟨t % 10, Nat.mod_lt _ (by decide)⟩
    rw [evalRowValF_toK, ht.1, ht.2.1, ht.2.2]
  | deriv t c =>
    have ht := htr ⟨t % 10, Nat.mod_lt _ (by decide)⟩
    dsimp only [eqRowKF, eqRowK]
    split
    · rw [evalRowDerF_toK, h10, DKF.toDK_ofK, DKF.toDK_ofK, ht.1, ht.2.1, ht.2.2]
    · rw [evalRowDerF_toK, DKF.toDK_ofK, h10, DKF.toDK_ofK, ht.1, ht.2.1, ht.2.2]
    · rw [evalRowDerF_toK, DKF.toDK_ofK, DKF.toDK_ofK, h10, ht.1, ht.2.1, ht.2.2]
  | tan01 t =>
    have ht := htr ⟨t % 10, Nat.mod_lt _ (by decide)⟩
    dsimp only [eqRowKF, eqRowK]
    have hp1 : DKF.toDK ((triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).1,
        KValF.smulQ ⟨2, 0⟩ ((triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.1.sub
          ((triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).1.mul (triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.2))) =
        ((triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).1,
          KVal.smulQ 2 ((triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.1.sub
            ((triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).1.mul (triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.2))) := by
      simp only [DKF.toDK, KValF.toK_smulQ, KValF.toK_sub, KValF.toK_mul, hc2, ht.1, ht.2.1, ht.2.2]
    have hp2 : DKF.toDK ((triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.1,
        KValF.smulQ ⟨2, 0⟩ (((triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.1.mul
          (triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.2).sub (triKF ⟨t % 10, Nat.mod_lt _ (by decide)⟩).1)) =
        ((triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.1,
          KVal.smulQ 2 (((triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.1.mul
            (triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).2.2).sub (triK ⟨t % 10, Nat.mod_lt _ (by decide)⟩).1)) := by
      simp only [DKF.toDK, KValF.toK_smulQ, KValF.toK_sub, KValF.toK_mul, hc2, ht.1, ht.2.1, ht.2.2]
    rw [evalRowDerF_toK, hp1, hp2, DKF.toDK_ofK, ht.2.2]

def eqKindOkF (kind : EqKind) : Bool :=
  match kind with
  | .val t => decide (t < 10)
  | .deriv t c =>
    if h : t < 10 then
      let p := triKF ⟨t, h⟩
      let (x0, x1, x2) := p
      let det := detKF x0 x1 x2
      det.isPos &&
        match c with
        | 0 => (x0.sub (KValF.ofFQ ⟨-1, 0⟩)).isPos && ((KValF.ofFQ ⟨3, 9⟩).sub x0).isPos
        | 1 => (x1.sub (KValF.ofFQ ⟨-1, 0⟩)).isPos && ((KValF.ofFQ ⟨3, 9⟩).sub x1).isPos
        | 2 => (x2.sub (KValF.ofFQ ⟨-1, 0⟩)).isPos && ((KValF.ofFQ ⟨3, 9⟩).sub x2).isPos
        | _ => false
    else false
  | .tan01 t =>
    if h : t < 10 then
      let p := triKF ⟨t, h⟩
      (p.1.sub (KValF.ofFQ ⟨-1, 0⟩)).isPos && ((KValF.ofFQ ⟨3, 9⟩).sub p.1).isPos &&
      (p.2.1.sub (KValF.ofFQ ⟨-1, 0⟩)).isPos && ((KValF.ofFQ ⟨3, 9⟩).sub p.2.1).isPos &&
      (detKF p.1 p.2.1 p.2.2).eqb (fqZero, fqZero) &&
      ((p.2.1.mul p.2.2).sub p.1).isPos
    else false

lemma eqKindOkF_sound (kind : EqKind) (h : eqKindOkF kind = true) : eqKindOk kind = true := by
  have hm1 : (⟨-1, 0⟩ : FQ).toQ = -1 := by norm_num [FQ.toQ, FQ.denom]
  have h310 : (⟨3, 9⟩ : FQ).toQ = 3 / 10 := by norm_num [FQ.toQ, FQ.denom]
  have htr : ∀ t : Fin 10, (triKF t).1.toK = (triK t).1 ∧ (triKF t).2.1.toK = (triK t).2.1 ∧ (triKF t).2.2.toK = (triK t).2.2 :=
    fun t => by have ht := triKF_toK t; exact ⟨congrArg Prod.fst ht, congrArg (fun p => p.2.1) ht, congrArg (fun p => p.2.2) ht⟩
  cases kind with
  | val t => simpa [eqKindOkF, eqKindOk] using h
  | deriv t c =>
    dsimp only [eqKindOkF] at h
    dsimp only [eqKindOk]
    split_ifs at h with ht
    · simp only [ht, ↓reduceDIte, Bool.and_eq_true] at h ⊢
      have hp := htr ⟨t, ht⟩
      refine ⟨?_, ?_⟩
      · have hd := KValF.isPos_toK h.1
        rw [detKF_toK, hp.1, hp.2.1, hp.2.2] at hd; exact hd
      · rcases c with _ | _ | _ | c
        · simp only [Bool.and_eq_true] at h ⊢
          have h21 := KValF.isPos_toK h.2.1
          have h22 := KValF.isPos_toK h.2.2
          rw [KValF.toK_sub, KValF.toK_ofFQ, hm1, hp.1] at h21
          rw [KValF.toK_sub, KValF.toK_ofFQ, h310, hp.1] at h22
          exact ⟨h21, h22⟩
        · simp only [Bool.and_eq_true] at h ⊢
          have h21 := KValF.isPos_toK h.2.1
          have h22 := KValF.isPos_toK h.2.2
          rw [KValF.toK_sub, KValF.toK_ofFQ, hm1, hp.2.1] at h21
          rw [KValF.toK_sub, KValF.toK_ofFQ, h310, hp.2.1] at h22
          exact ⟨h21, h22⟩
        · simp only [Bool.and_eq_true] at h ⊢
          have h21 := KValF.isPos_toK h.2.1
          have h22 := KValF.isPos_toK h.2.2
          rw [KValF.toK_sub, KValF.toK_ofFQ, hm1, hp.2.2] at h21
          rw [KValF.toK_sub, KValF.toK_ofFQ, h310, hp.2.2] at h22
          exact ⟨h21, h22⟩
        · simp at h
  | tan01 t =>
    dsimp only [eqKindOkF] at h
    dsimp only [eqKindOk]
    split_ifs at h with ht
    · simp only [ht, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hdet⟩, hlt⟩
      have hp := htr ⟨t, ht⟩
      have hdetK := KValF.toK_eq_of_eqb hdet
      rw [detKF_toK, hp.1, hp.2.1, hp.2.2, KValF.toK_zero] at hdetK
      have ha1' := KValF.isPos_toK ha1; rw [KValF.toK_sub, KValF.toK_ofFQ, hm1, hp.1] at ha1'
      have ha2' := KValF.isPos_toK ha2; rw [KValF.toK_sub, KValF.toK_ofFQ, h310, hp.1] at ha2'
      have hb1' := KValF.isPos_toK hb1; rw [KValF.toK_sub, KValF.toK_ofFQ, hm1, hp.2.1] at hb1'
      have hb2' := KValF.isPos_toK hb2; rw [KValF.toK_sub, KValF.toK_ofFQ, h310, hp.2.1] at hb2'
      have hlt' := KValF.isPos_toK hlt; rw [KValF.toK_sub, KValF.toK_mul, hp.1, hp.2.1, hp.2.2] at hlt'
      exact ⟨⟨⟨⟨⟨ha1', ha2'⟩, hb1'⟩, hb2'⟩, hdetK⟩, hlt'⟩

def mkEntryF (k i j : ℕ) : KValF :=
  ((List.finRange 10).map fun t =>
    let p := triKF t
    ((kerJetKF k i j (DKF.ofK p.1) (DKF.ofK p.2.1) (DKF.ofK p.2.2)).1.smulQ ⟨triCount t, 0⟩)).foldl KValF.add (fqZero, fqZero)

private lemma foldl_KValF_add_toK (xs : List KValF) (init : KValF) :
    (xs.foldl KValF.add init).toK = (xs.map KValF.toK).foldl KVal.add init.toK := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, ih, KValF.toK_add]

@[simp] lemma mkEntryF_toK (k i j : ℕ) : (mkEntryF k i j).toK = mkEntry k i j := by
  unfold mkEntryF mkEntry
  rw [foldl_KValF_add_toK, KValF.toK_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have hp := triKF_toK t
  have hp1 : (triKF t).1.toK = (triK t).1 := congrArg Prod.fst hp
  have hp2 : (triKF t).2.1.toK = (triK t).2.1 := congrArg (fun p => p.2.1) hp
  have hp3 : (triKF t).2.2.toK = (triK t).2.2 := congrArg (fun p => p.2.2) hp
  have htc : (⟨triCount t, 0⟩ : FQ).toQ = (triCount t : ℚ) := by simp [FQ.toQ, FQ.denom]
  have hker := kerJetKF_toDK k i j (DKF.ofK (triKF t).1) (DKF.ofK (triKF t).2.1) (DKF.ofK (triKF t).2.2)
  have h1 : (kerJetKF k i j (DKF.ofK (triKF t).1) (DKF.ofK (triKF t).2.1) (DKF.ofK (triKF t).2.2)).1.toK =
      (kerJetK k i j (DK.ofK (triK t).1) (DK.ofK (triK t).2.1) (DK.ofK (triK t).2.2)).1 := by
    have h1' := congrArg Prod.fst hker
    rw [DKF.toDK, DKF.toDK_ofK, DKF.toDK_ofK, DKF.toDK_ofK, hp1, hp2, hp3] at h1'
    exact h1'
  simp only [Function.comp_def, KValF.toK_smulQ, htc, h1]

def wDataCheckF (d : ℕ) (wData : List (List (FQ × List FQ))) : Bool :=
  (wData.length == d + 1) &&
  (List.finRange (d + 1)).all fun k =>
    let blk := wData.getD k.1 []
    (blk.all fun pw => fqLt fqZero pw.1 && (pw.2.length == d - k.1 + 1)) &&
    (List.finRange (d - k.1 + 1)).all fun i =>
      (List.finRange (d - k.1 + 1)).all fun j =>
        (mkEntryF k.1 i.1 j.1).eqb (KValF.ofFQ (blk.foldl (fun s pw => fqAdd s (fqMul (fqMul pw.1 (pw.2.getD i.1 fqZero)) (pw.2.getD j.1 fqZero))) fqZero))

private lemma foldl_fqAdd_sum {α : Type*} (l : List α) (f : α → FQ) (init : FQ) :
    (l.foldl (fun s x => fqAdd s (f x)) init).toQ = l.foldl (fun s x => s + (f x).toQ) init.toQ := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, fqAdd_toQ]

lemma wDataCheckF_sound (d : ℕ) (wData : List (List (FQ × List FQ)))
    (h : wDataCheckF d wData = true) :
    wDataCheck d (wData.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)) = true := by
  unfold wDataCheckF at h
  unfold wDataCheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.length_map] at h ⊢
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' := h.2 k hk
  have hget : (wData.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD k.1 [] =
      (wData.getD k.1 []).map fun pw => (pw.1.toQ, pw.2.map FQ.toQ) := by
    have hi : ∀ (xs : List (List (FQ × List FQ))) (i : ℕ),
        (xs.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD i [] =
          (xs.getD i []).map fun pw => (pw.1.toQ, pw.2.map FQ.toQ) := by
      intro xs i
      induction xs generalizing i with
      | nil => rfl
      | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i
    exact hi wData k.1
  rw [hget]
  refine ⟨fun pw hpw => ?_, fun i hi j hj => ?_⟩
  · simp only [List.mem_map] at hpw
    rcases hpw with ⟨pw0, hpw0, rfl⟩
    have hp := hk'.1 pw0 hpw0
    exact ⟨fqZero_toQ ▸ fqLt_sound hp.1, by rw [List.length_map]; exact hp.2⟩
  · have hm := KValF.toK_eq_of_eqb (hk'.2 i hi j hj)
    rw [mkEntryF_toK, KValF.toK_ofFQ, foldl_fqAdd_sum, fqZero_toQ] at hm
    have hfold : (wData.getD k.1 []).foldl (fun s pw => s + (fqMul (fqMul pw.1 (pw.2.getD i.1 fqZero)) (pw.2.getD j.1 fqZero)).toQ) 0 =
        ((wData.getD k.1 []).map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).foldl (fun s pw => s + pw.1 * pw.2.getD i.1 0 * pw.2.getD j.1 0) 0 := by
      clear hm
      have hgen : ∀ (l : List (FQ × List FQ)) (init : ℚ),
          l.foldl (fun s pw => s + (fqMul (fqMul pw.1 (pw.2.getD i.1 fqZero)) (pw.2.getD j.1 fqZero)).toQ) init =
            (l.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).foldl (fun s pw => s + pw.1 * pw.2.getD i.1 0 * pw.2.getD j.1 0) init := by
        intro l init
        induction l generalizing init with
        | nil => rfl
        | cons pw xs ih =>
          rw [List.foldl_cons, List.map_cons, List.foldl_cons, fqMul_toQ, fqMul_toQ, getD_map_toQ, getD_map_toQ]
          exact ih _
      exact hgen (wData.getD k.1 []) 0
    rw [hfold] at hm
    exact hm

structure TriTermF where
  a : FQ
  b : FQ
  c : FQ
  w : FQ
  deriving Repr

structure PsdTermF where
  k : ℕ
  w : FQ
  u : List KValF
  deriving Repr

structure GhTermF where
  isH : Bool
  w : FQ
  v : List FQ
  deriving Repr

structure EqTermF where
  kind : EqKind
  lam : KValF
  deriving Repr

structure MuTermF where
  k : ℕ
  r : ℕ
  a : ℕ
  mu : KValF
  deriving Repr

structure CertDataF where
  d : ℕ
  wData : List (List (FQ × List FQ))
  tri : List TriTermF
  psd : List PsdTermF
  gh : List GhTermF
  eq : List EqTermF
  mu : List MuTermF
  diffRhs : FQ
  deriving Repr

def CertDataF.toCert (c : CertDataF) : CertData := {
  d := c.d,
  wData := c.wData.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ),
  tri := c.tri.map fun t => { a := t.a.toQ, b := t.b.toQ, c := t.c.toQ, w := t.w.toQ },
  psd := c.psd.map fun p => { k := p.k, w := p.w.toQ, u := p.u.map KValF.toK },
  gh := c.gh.map fun g => { isH := g.isH, w := g.w.toQ, v := g.v.map FQ.toQ },
  eq := c.eq.map fun e => { kind := e.kind, lam := e.lam.toK },
  mu := c.mu.map fun m => { k := m.k, r := m.r, a := m.a, mu := m.mu.toK },
  diffRhs := c.diffRhs.toQ
}

def certRowsF (cert : CertDataF) : List (List KValF) :=
  (cert.tri.map fun t => (evalRowValF cert.d (KValF.ofFQ t.a) (KValF.ofFQ t.b) (KValF.ofFQ t.c)).map (KValF.mul (KValF.ofFQ t.w))) ++
  (cert.psd.map fun p => (psdRowKF cert.d p.k p.u).map (KValF.mul (KValF.ofFQ p.w))) ++
  (cert.gh.map fun g => (ghRowKF cert.d g.isH g.v).map (KValF.mul (KValF.ofFQ g.w))) ++
  (cert.eq.map fun e => (eqRowKF cert.d e.kind).map (KValF.mul e.lam.neg)) ++
  (cert.mu.map fun m =>
    let blk := cert.wData.getD m.k []
    let w := (blk.getD m.r (fqZero, [])).2
    (muRowKF cert.d m.k m.a w).map (KValF.mul m.mu))

private lemma map_toK_mul (k : KValF) (xs : List KValF) :
    xs.map (fun x => (k.mul x).toK) = (xs.map KValF.toK).map (KVal.mul k.toK) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, List.map_cons, KValF.toK_mul, ih]

lemma certRowsF_toCert (cert : CertDataF) :
    (certRowsF cert).map (List.map KValF.toK) = certRows cert.toCert := by
  unfold certRowsF certRows CertDataF.toCert
  simp only [List.map_append, List.map_map, Function.comp_def]
  congr 1; congr 1; congr 1; congr 1
  · apply List.map_congr_left; intro t _
    rw [map_toK_mul, KValF.toK_ofFQ, evalRowValF_toK, KValF.toK_ofFQ, KValF.toK_ofFQ, KValF.toK_ofFQ]
  · apply List.map_congr_left; intro p _
    rw [map_toK_mul, KValF.toK_ofFQ, psdRowKF_toK]
  · apply List.map_congr_left; intro g _
    rw [map_toK_mul, KValF.toK_ofFQ, ghRowKF_toK]
  · apply List.map_congr_left; intro e _
    rw [map_toK_mul, KValF.toK_neg, eqRowKF_toK]
  · apply List.map_congr_left; intro m _
    have hw : ((cert.wData.getD m.k []).getD m.r (fqZero, [])).2.map FQ.toQ =
        (((cert.wData.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD m.k []).getD m.r (0, [])).2 := by
      have h1 : ∀ (xs : List (List (FQ × List FQ))) (i : ℕ),
          (xs.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD i [] =
            (xs.getD i []).map fun pw => (pw.1.toQ, pw.2.map FQ.toQ) := by
        intro xs i; induction xs generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i
      have h2 : ∀ (ys : List (FQ × List FQ)) (j : ℕ),
          ((ys.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD j (0, [])).2 =
            (ys.getD j (fqZero, [])).2.map FQ.toQ := by
        intro ys j; induction ys generalizing j with | nil => rfl | cons y ys ih => cases j with | zero => rfl | succ j => exact ih j
      rw [h1, h2]
    rw [map_toK_mul, muRowKF_toK, hw]

def vecAddKF (a b : List KValF) : List KValF := List.zipWith KValF.add a b
def sumRowsF (d : ℕ) (rows : List (List KValF)) : List KValF := rows.foldl vecAddKF (evalRowZeroF d)

private lemma vecAddKF_toK (a b : List KValF) :
    (vecAddKF a b).map KValF.toK = vecAddK (a.map KValF.toK) (b.map KValF.toK) := by
  unfold vecAddKF vecAddK
  induction a generalizing b with
  | nil => simp
  | cons x xs ih => cases b with | nil => simp | cons y ys => simp [ih]

lemma sumRowsF_toK (d : ℕ) (rows : List (List KValF)) :
    (sumRowsF d rows).map KValF.toK = sumRows d (rows.map (List.map KValF.toK)) := by
  unfold sumRowsF sumRows
  have hgen : ∀ (rs : List (List KValF)) (init : List KValF),
      (rs.foldl vecAddKF init).map KValF.toK = (rs.map (List.map KValF.toK)).foldl vecAddK (init.map KValF.toK) := by
    intro rs init
    induction rs generalizing init with
    | nil => rfl
    | cons r rs ih => simp only [List.foldl_cons, List.map_cons, ih, vecAddKF_toK]
  rw [hgen, evalRowZeroF_toK]

lemma certRowsF_len (cert : CertDataF) (r : List KValF) (hr : r ∈ certRowsF cert) :
    r.length = (evalRowZero cert.d).length := by
  have hr' : r.map KValF.toK ∈ certRows cert.toCert := by
    rw [← certRowsF_toCert]; exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have hlen : (r.map KValF.toK).length = (evalRowZero cert.d).length := by
    have hr'' := hr'
    unfold certRows at hr''
    simp only [CertDataF.toCert, List.mem_append, List.mem_map] at hr''
    rcases hr'' with (((⟨t, _, hrt⟩ | ⟨p, _, hrp⟩) | ⟨g, _, hrg⟩) | ⟨e, _, hre⟩) | ⟨m, _, hrm⟩
    · rw [← hrt, List.length_map, evalRowVal_len]
    · rw [← hrp, List.length_map, psdRowK_len]
    · rw [← hrg, List.length_map, ghRowK_len]
    · rw [← hre, List.length_map, eqRowK_len]
    · rw [← hrm, List.length_map, muRowK_len]
  simpa using hlen

lemma sumRowsF_len (cert : CertDataF) :
    (sumRowsF cert.d (certRowsF cert)).length = (evalRowZero cert.d).length := by
  have hgen : ∀ (rs : List (List KValF)) (init : List KValF),
      init.length = (evalRowZero cert.d).length →
      (∀ r ∈ rs, r.length = (evalRowZero cert.d).length) →
      (rs.foldl vecAddKF init).length = (evalRowZero cert.d).length := by
    intro rs init hi hrs
    induction rs generalizing init with
    | nil => exact hi
    | cons r rs ih =>
      simp only [List.foldl_cons]
      apply ih
      · unfold vecAddKF; rw [List.length_zipWith, hi, hrs r List.mem_cons_self, min_self]
      · intro r' hr'; exact hrs r' (List.mem_cons_of_mem _ hr')
  exact hgen (certRowsF cert) (evalRowZeroF cert.d) (by rw [← List.length_map KValF.toK, evalRowZeroF_toK]) (certRowsF_len cert)

private lemma list_map_toK_eq_of_zipWith_eqb (xs ys : List KValF)
    (hl : xs.length = ys.length)
    (heq : (xs.zipWith KValF.eqb ys).all id = true) :
    xs.map KValF.toK = ys.map KValF.toK := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, id_eq] at heq
      simp only [List.map_cons, KValF.toK_eq_of_eqb heq.1, ih ys hl heq.2]

def sumEqConstF (cert : CertDataF) : Bool :=
  ((sumRowsF cert.d (certRowsF cert)).zipWith KValF.eqb (constRowKF cert.d (KValF.ofFQ cert.diffRhs))).all id

def certCheckF (cert : CertDataF) : Bool :=
  decide (2 ≤ cert.d ∧ cert.d ≤ 4) &&
  wDataCheckF cert.d cert.wData &&
  (cert.tri.all fun t =>
    fqLe ⟨-1, 0⟩ t.a && fqLe t.a ⟨3, 9⟩ &&
    fqLe ⟨-1, 0⟩ t.b && fqLe t.b ⟨3, 9⟩ &&
    fqLe ⟨-1, 0⟩ t.c && fqLe t.c ⟨3, 9⟩ &&
    fqLe fqZero (fqSub (fqSub (fqSub (fqAdd fqOne (fqMul (fqMul (fqMul ⟨2, 0⟩ t.a) t.b) t.c)) (fqMul t.a t.a)) (fqMul t.b t.b)) (fqMul t.c t.c)) &&
    fqLe fqZero t.w) &&
  (cert.psd.all fun p => decide (p.k < cert.d + 1) && fqLt fqZero p.w) &&
  (cert.gh.all fun g => fqLt fqZero g.w) &&
  (cert.eq.all fun e => eqKindOkF e.kind) &&
  (cert.mu.all fun m =>
    decide (m.k < cert.d + 1) &&
    decide (m.r < (cert.wData.getD m.k []).length) &&
    decide (m.a < cert.d - m.k + 1)) &&
  fqLt cert.diffRhs fqZero &&
  sumEqConstF cert

lemma certCheckF_sound (cert : CertDataF) (h : certCheckF cert = true) :
    certCheck cert.toCert = true := by
  have hm1 : (⟨-1, 0⟩ : FQ).toQ = -1 := by norm_num [FQ.toQ, FQ.denom]
  have h310 : (⟨3, 9⟩ : FQ).toQ = 3 / 10 := by norm_num [FQ.toQ, FQ.denom]
  have h2 : (⟨2, 0⟩ : FQ).toQ = 2 := by norm_num [FQ.toQ, FQ.denom]
  unfold certCheckF at h
  unfold certCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hd5, hw⟩, htri⟩, hpsd⟩, hgh⟩, heq⟩, hmu⟩, hneg⟩, hsum⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hd5, wDataCheckF_sound _ _ hw⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro t ht
    simp only [CertDataF.toCert, List.mem_map] at ht
    rcases ht with ⟨t0, ht0, rfl⟩
    have h0 := htri t0 ht0
    rcases h0 with ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hdet⟩, htw⟩
    have hdet' := fqLe_sound hdet
    simp only [fqZero_toQ, fqSub_toQ, fqAdd_toQ, fqOne_toQ, fqMul_toQ, h2] at hdet'
    have hdet'' : 0 ≤ 1 + 2 * t0.a.toQ * t0.b.toQ * t0.c.toQ - t0.a.toQ ^ 2 - t0.b.toQ ^ 2 - t0.c.toQ ^ 2 := by
      linarith [show t0.a.toQ ^ 2 = t0.a.toQ * t0.a.toQ from sq _,
        show t0.b.toQ ^ 2 = t0.b.toQ * t0.b.toQ from sq _,
        show t0.c.toQ ^ 2 = t0.c.toQ * t0.c.toQ from sq _]
    exact ⟨⟨⟨⟨⟨⟨⟨hm1 ▸ fqLe_sound ha1, h310 ▸ fqLe_sound ha2⟩, hm1 ▸ fqLe_sound hb1⟩, h310 ▸ fqLe_sound hb2⟩,
      hm1 ▸ fqLe_sound hc1⟩, h310 ▸ fqLe_sound hc2⟩, hdet''⟩, fqZero_toQ ▸ fqLe_sound htw⟩
  · intro p hp
    simp only [CertDataF.toCert, List.mem_map] at hp
    rcases hp with ⟨p0, hp0, rfl⟩
    exact ⟨(hpsd p0 hp0).1, fqZero_toQ ▸ fqLt_sound (hpsd p0 hp0).2⟩
  · intro g hg
    simp only [CertDataF.toCert, List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩
    exact fqZero_toQ ▸ fqLt_sound (hgh g0 hg0)
  · intro e he
    simp only [CertDataF.toCert, List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩
    exact eqKindOkF_sound e0.kind (heq e0 he0)
  · intro m hm
    simp only [CertDataF.toCert, List.mem_map] at hm
    rcases hm with ⟨m0, hm0, rfl⟩
    have hm' := hmu m0 hm0
    have hget : ((cert.wData.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD m0.k []).length =
        (cert.wData.getD m0.k []).length := by
      have hi : ∀ (xs : List (List (FQ × List FQ))) (i : ℕ),
          (xs.map fun blk => blk.map fun pw => (pw.1.toQ, pw.2.map FQ.toQ)).getD i [] =
            (xs.getD i []).map fun pw => (pw.1.toQ, pw.2.map FQ.toQ) := by
        intro xs i; induction xs generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i
      rw [hi, List.length_map]
    exact ⟨⟨hm'.1.1, hget ▸ hm'.1.2⟩, hm'.2⟩
  · exact fqZero_toQ ▸ fqLt_sound hneg
  · have hlen : (sumRowsF cert.d (certRowsF cert)).length = (constRowKF cert.d (KValF.ofFQ cert.diffRhs)).length := by
      rw [sumRowsF_len, constRowKF_len]
    have hmap := list_map_toK_eq_of_zipWith_eqb _ _ hlen hsum
    rw [sumRowsF_toK, certRowsF_toCert, constRowKF_toK, KValF.toK_ofFQ] at hmap
    exact hmap

theorem verified_of_certF (cert : CertDataF) (hchk : certCheckF cert = true)
    (hM871 : M871) (hM872 : M872) :
    ¬ cCertificate cert.d (16787 / 2500) :=
  verified_of_cert cert.toCert (certCheckF_sound cert hchk) hM871 hM872


end Sphere.Work.M874
