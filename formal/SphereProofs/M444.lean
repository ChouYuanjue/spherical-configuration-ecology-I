import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory Filter Topology
open scoped BigOperators

namespace M444Proof

noncomputable section
open Polynomial

def T : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => C 2 * (X * T (n+1)) - T n

private lemma eval_cos (n : ℕ) (x : ℝ) :
    eval (Real.cos x) (T n) = Real.cos (n*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h k =>
    rw [T, eval_sub, eval_mul, eval_C, eval_mul, eval_X, h, k]
    push_cast
    have eq := Real.cos_add_cos (((n:ℝ)+2)*x) (n*x)
    rw [show (((n:ℝ)+2)*x+n*x)/2 = (n+1)*x by ring,
      show (((n:ℝ)+2)*x-n*x)/2 = x by ring] at eq
    linarith

private lemma deg (n : ℕ) :
    (T n).natDegree = n ∧ 0 < (T n).leadingCoeff := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h k =>
    have nz : T (n+1) ≠ 0 := by
      intro e
      have a := k.2
      rw [e, leadingCoeff_zero] at a
      exact a.false
    have d : (C (2:ℝ) * (X * T (n+1))).natDegree = n+2 := by
      rw [natDegree_C_mul (by norm_num), natDegree_mul X_ne_zero nz, natDegree_X, k.1]
      omega
    have lt : (T n).natDegree < (C (2:ℝ) * (X * T (n+1))).natDegree := by
      rw [d, h.1]; omega
    rw [T, natDegree_sub_eq_left_of_natDegree_lt lt,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree lt), leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X]
    exact ⟨d, mul_pos (by norm_num) (mul_pos zero_lt_one k.2)⟩

def node (k : ℕ) (t : ℝ) (i : Fin k) : ℝ :=
  Real.cos (t + 2*Real.pi*i.val/k)

variable {k : ℕ} {t : ℝ}

private lemma angles (hk : 0 < k) (ht : t ∈ Set.Icc 0 (Real.pi/k)) (i : Fin k) :
    t ≤ t + 2*Real.pi*i.val/k ∧ t + 2*Real.pi*i.val/k ≤ 2*Real.pi-t := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
  have h := (le_div_iff₀ kp).mp ht.2
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [← le_sub_iff_add_le', div_le_iff₀ kp]
  nlinarith [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]

private lemma inj (hk : 0 < k) (ht : t ∈ Set.Ioo 0 (Real.pi/k)) :
    Function.Injective (node k t) := by
  intro i j e
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht' : t ∈ Set.Icc 0 (Real.pi/k) := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨ia,ib⟩ := angles hk ht' i
  obtain ⟨ja,jb⟩ := angles hk ht' j
  have hp := ht.1
  have pi := Real.pi_pos
  obtain ⟨m, eq | eq⟩ := Real.cos_eq_cos_iff.mp e
  · have lo : (-1:ℝ) < m := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi); linarith
    have hi : (m:ℝ) < 1 := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi); linarith
    have mz : m = 0 := by
      have : (-1:ℤ) < m := by exact_mod_cast lo
      have : m < 1 := by exact_mod_cast hi
      omega
    rw [mz, Int.cast_zero, mul_zero, zero_mul, zero_add] at eq
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)
      ((div_left_inj₀ kp.ne').mp (add_left_cancel eq)).symm))
  · have rel : (m*k-i.val-j.val:ℝ)*Real.pi = t*k := by
      field_simp at eq
      linarith
    have lo : 0 < (m*k-i.val-j.val:ℝ) := by
      apply pos_of_mul_pos_left _ pi.le
      rw [rel]
      exact mul_pos hp kp
    have hi : (m*k-i.val-j.val:ℝ) < 1 := by
      apply lt_of_mul_lt_mul_right _ pi.le
      rw [rel, one_mul]
      exact (lt_div_iff₀ kp).mp ht.2
    have : (0:ℤ) < m*(k:ℤ)-i.val-j.val := by exact_mod_cast lo
    have : m*(k:ℤ)-i.val-j.val < (1:ℤ) := by exact_mod_cast hi
    omega

private lemma factor (hk : 0 < k) (ht : t ∈ Set.Ioo 0 (Real.pi/k)) (x : ℝ) :
    movingPoly (node k) t x =
      (eval x (T k) - Real.cos (k*t)) / (T k).leadingCoeff := by
  classical
  have kp : (k:ℝ) ≠ 0 := by positivity
  let p : ℝ[X] := T k - C (Real.cos (k*t))
  have d : p.natDegree = k := by rw [show p = _ from rfl, natDegree_sub_C, (deg k).1]
  have lc : p.leadingCoeff = (T k).leadingCoeff := by
    unfold p
    apply leadingCoeff_sub_of_degree_lt
    apply degree_lt_degree
    rw [natDegree_C, (deg k).1]
    exact hk
  have nz : p ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at d
    omega
  let S := Finset.univ.image (node k t)
  have card : S.card = k := by
    rw [show S = _ from rfl, Finset.card_image_of_injective _ (inj hk ht),
      Finset.card_univ, Fintype.card_fin]
  have roots : p.roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ (by rw [d,card]) nz
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    unfold p node
    rw [eval_sub, eval_C, eval_cos]
    rw [show k*(t+2*Real.pi*i.val/k) = k*t + i.val*(2*Real.pi) by field_simp,
      Real.cos_add_nat_mul_two_pi, sub_self]
  have eq := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := p) (by rw [roots, Finset.card_val, card, d])
  rw [roots, lc] at eq
  change C (T k).leadingCoeff * S.prod (fun y => X - C y) = p at eq
  unfold S at eq
  rw [Finset.prod_image (inj hk ht).injOn] at eq
  apply (eq_div_iff (deg k).2.ne').mpr
  rw [mul_comm]
  simpa only [p, eval_mul, eval_C, eval_prod, eval_sub, eval_X, movingPoly] using
    congrArg (eval x) eq

private lemma moving (hk : 0 < k) (ht : t ∈ Set.Ioo 0 (Real.pi/k)) (x : ℝ) :
    deriv (fun u => movingPoly (node k) u x) t =
      (Real.sin (k*t)*k)/(T k).leadingCoeff := by
  let h := (hasDerivAt_id' t).const_mul (k:ℝ)
  have d := ((h.cos).const_sub (eval x (T k))).div_const (T k).leadingCoeff
  apply HasDerivAt.deriv
  simp only [mul_one, neg_mul, neg_neg] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact factor hk hu x

private lemma node_le (hk : 0 < k) (ht : t ∈ Set.Icc 0 (Real.pi/k)) (i : Fin k) :
    node k t i ≤ Real.cos t := by
  obtain ⟨lo,hi⟩ := angles hk ht i
  let y := t+2*Real.pi*i.val/k
  have a : t ∈ Set.Icc 0 Real.pi := ⟨ht.1, by linarith⟩
  by_cases e : y ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn a ⟨a.1.trans lo,e⟩ lo
  · change Real.cos y ≤ _
    rw [← Real.cos_two_pi_sub]
    change y ≤ 2*Real.pi-t at hi
    exact Real.strictAntiOn_cos.antitoneOn a ⟨by linarith [a.1],by linarith⟩ (by linarith)

private lemma smooth (s : ℝ) (i : ℕ) :
    iteratedDeriv i (expPot s) = fun x => s^i * expPot s x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have d := (((hasDerivAt_id' x).const_mul s).exp).const_mul (s^i)
    unfold expPot
    rw [d.deriv]
    ring

private lemma decreasing (hm : M406) (k : ℕ) (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun t => ∑ i, expPot s (node k t i)) (Set.Icc 0 (Real.pi/k)) := by
  cases k with
  | zero => omega
  | succ m =>
    let d := m+1
    change 0 < d at hk
    have kp : 0 < (d:ℝ) := by exact_mod_cast hk
    have smoothExp (p : ℕ) : ContDiff ℝ p (expPot s) := by unfold expPot; fun_prop
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact (show Continuous (fun t => ∑ i, expPot s (node d t i)) by
        unfold expPot node; fun_prop).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have bounds (i : Fin d) : node d t i ∈ Set.Icc (-1:ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have diff (i : Fin d) : DifferentiableAt ℝ (fun t => node d t i) t := by
      unfold node; fun_prop
    have e := (hm m (node d) t (-1) 1 (expPot s) (inj hk ht) bounds diff (smoothExp d)).2
    rw [e.deriv, neg_neg_iff_pos]
    let D := Real.sin (d*t)*d/(T d).leadingCoeff
    have pp : 0 < D := by
      have hi : d*t < Real.pi := by rw [mul_comm]; exact (lt_div_iff₀ kp).mp ht.2
      exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos kp ht.1) hi) kp) (deg d).2
    have eq : (fun x => deriv (expPot s) x * deriv (fun u => movingPoly (node d) u x) t) =
        fun x => (D*s) * expPot s x := by
      funext x
      rw [moving hk ht, ← iteratedDeriv_one, smooth, pow_one]
      unfold D
      ring
    rw [eq]
    obtain ⟨ξ,_,formula⟩ := (hm m (node d) t (-1) 1
      (fun x => (D*s) * expPot s x) (inj hk ht) bounds diff
      (contDiff_const.mul (smoothExp d))).1
    rw [formula, iteratedDeriv_const_mul _ (smoothExp m).contDiffAt, smooth]
    exact div_pos (mul_pos (mul_pos pp hs)
      (mul_pos (pow_pos hs _) (Real.exp_pos _))) (by positivity)

private lemma transfer (hm : M406) (k : ℕ) (hk : 0 < k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hu : θ < Real.pi/k) (a b : ℝ)
    (hr : 0 < Real.sqrt (1-a^2)*Real.sqrt (1-b^2)) (s : ℝ) (hs : 0 < s) :
    (∑ i, expPot s (crossRing k a b (Real.pi/k) i)) <
      ∑ i, expPot s (crossRing k a b θ i) := by
  let R := Real.sqrt (1-a^2)*Real.sqrt (1-b^2)
  have e (t : ℝ) : (∑ i, expPot s (crossRing k a b t i)) =
      Real.exp (s*(a*b)) * ∑ i, expPot (s*R) (node k t i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold expPot crossRing node R
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e,e]
  exact mul_lt_mul_of_pos_left (decreasing hm k hk (mul_pos hs hr) ⟨hθ, hu.le⟩
    ⟨hθ.trans hu.le, le_rfl⟩ hu) (Real.exp_pos _)

end
end M444Proof

theorem verifiedM444 (hM406 : M406) (hM201 : M201) (hM202 : M202) : M444 := by
  intro k a b θ f hk ha hb hθ hu hl hf
  have ka : 0 < k := by omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast ka
  have rr : 0 < Real.sqrt (1-a^2)*Real.sqrt (1-b^2) := by
    obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
    obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
    exact mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))
  let U := crossRing k a b (Real.pi/k)
  let V := crossRing k a b θ
  let j : Fin k := ⟨0,ka⟩
  have mx (i : Fin k) : U i ≤ V j := by
    have hi : Real.pi/k ≤ Real.pi := by
      rw [div_le_iff₀ kp]
      have hh : (1:ℝ) ≤ k := by exact_mod_cast ka
      exact le_mul_of_one_le_right Real.pi_pos.le hh
    have h := M444Proof.node_le ka ⟨hθ.trans hu.le,le_rfl⟩ i
    have c := Real.strictAntiOn_cos.antitoneOn
      (show θ ∈ Set.Icc 0 Real.pi from ⟨hθ,hu.le.trans hi⟩)
      (show Real.pi/k ∈ Set.Icc 0 Real.pi from ⟨hθ.trans hu.le,hi⟩) hu.le
    unfold U V crossRing
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ rr.le
    simpa only [M444Proof.node, j, Nat.cast_zero, mul_zero, zero_div, add_zero] using h.trans c
  refine ⟨?_,fun i => ⟨j, mx i⟩⟩
  obtain ⟨μ,c,hμ,e⟩ := (hM201 f).mp hf
  let S := fun (Z : Fin k → ℝ) (s : ℝ) => ∑ i, expPot s (Z i)
  have integ (Z : Fin k → ℝ) (h : ∀ i, Z i < 1) :
      Integrable (S Z) μ ∧ (∑ i, f (Z i)) = (∑ _i : Fin k, c) + ∫ s, S Z s ∂μ := by
    have hi (i : Fin k) (_ : i ∈ Finset.univ) := hμ.2.2 _ (h i)
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    unfold S
    rw [integral_finsetSum _ hi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => e _ (h i)
  obtain ⟨iU,eU⟩ := integ U (fun i => (mx i).trans_lt (hl j))
  obtain ⟨iV,eV⟩ := integ V hl
  change (∑ i, f (U i)) < ∑ i, f (V i)
  rw [eU,eV]
  apply add_lt_add_right
  have ap : ∀ᵐ s ∂μ, 0 < s := by
    rw [ae_iff]
    simpa only [not_lt, Set.Iic] using hμ.2.1
  have pos : ∀ᵐ s ∂μ, 0 < (S V - S U) s :=
    ap.mono fun s h => sub_pos.mpr (M444Proof.transfer hM406 k ka hθ hu a b rr s h)
  have sup : Function.support (S V - S U) =ᵐ[μ] Set.univ := by
    filter_upwards [pos] with s h
    exact iff_of_true h.ne' (Set.mem_univ _)
  rw [← sub_pos, ← integral_sub iV iU]
  apply (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ h => h.le) (iV.sub iU)).mpr
  rw [measure_congr sup]
  exact pos_iff_ne_zero.mpr (fun eq => hμ.1 (Measure.measure_univ_eq_zero.mp eq))

end Sphere.Proofs
