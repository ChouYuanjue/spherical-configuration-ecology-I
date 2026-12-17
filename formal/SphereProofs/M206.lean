import SphereTasks.Part2
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M206Aux

/- Coefficient tables are extended by zero, so every differentiation can use
   the same natural-number indexing, even for empty columns. -/

def poly (m : ℕ) (p : ℕ → ℝ) (x : ℝ) := ∑ j ∈ Finset.range m, p j * x^j

def slope (p : ℕ → ℝ) (j : ℕ) := (j+1 : ℝ) * p (j+1)

lemma poly_deriv {p : ℕ → ℝ} {m : ℕ} (hm : p m = 0) (x : ℝ) :
    HasDerivAt (poly m p) (poly m (slope p) x) x := by
  let f (j : ℕ) := p j * ((j : ℝ) * x^(j-1))
  have he : poly m (slope p) x = ∑ j ∈ Finset.range m, f j := by
    have hh := Finset.sum_range_succ' f m
    rw [Finset.sum_range_succ] at hh
    have h0 : f 0 = 0 := by simp [f]
    have hm' : f m = 0 := by simp [f,hm]
    rw [h0,hm',add_zero,add_zero] at hh
    rw [hh]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [slope,f,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  rw [he]
  exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow j x).const_mul (p j))

variable {k : ℕ} {b : Fin k → ℝ} {r : Fin k → ℕ} {p : Fin k → ℕ → ℝ}

def total (b : Fin k → ℝ) (r : Fin k → ℕ) (p : Fin k → ℕ → ℝ) (x : ℝ) :=
  ∑ i, expPot (b i) x * poly (r i) (p i) x

def drop (r : Fin k → ℕ) (i l : Fin k) := if l = i then r l - 1 else r l

def step (b : Fin k → ℝ) (p : Fin k → ℕ → ℝ) (i l : Fin k) (j : ℕ) :=
  (b l - b i) * p l j + slope (p l) j

def Supported (r : Fin k → ℕ) (p : Fin k → ℕ → ℝ) :=
  ∀ i j, r i ≤ j → p i j = 0

lemma supported_step (hp : Supported r p) (i : Fin k) :
    Supported (drop r i) (step b p i) := by
  intro l j h
  by_cases hl : l = i
  · subst l
    simp [drop] at h
    simp [step,slope,hp i (j+1) (by omega)]
  · simp [drop,hl] at h
    simp [step,slope,hp l j h,hp l (j+1) (by omega)]

lemma drop_sum (i : Fin k) (hi : 0 < r i) : (∑ l, drop r i l) + 1 = ∑ l, r l := by
  have he : (∑ l ∈ Finset.univ.erase i, drop r i l) =
      ∑ l ∈ Finset.univ.erase i, r l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [drop,(Finset.mem_erase.mp hl).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), he,
    ← Finset.sum_erase_add _ r (Finset.mem_univ i)]
  simp only [drop,ite_true]
  omega

lemma step_poly (hp : Supported r p) (i l : Fin k) (x : ℝ) :
    poly (drop r i l) (step b p i l) x =
      (b l-b i) * poly (r l) (p l) x + poly (r l) (slope (p l)) x := by
  have h : poly (drop r i l) (step b p i l) x = poly (r l) (step b p i l) x := by
    by_cases hl : l = i
    · subst l
      have hz := supported_step (b := b) hp i i (drop r i i) le_rfl
      simp only [drop,ite_true] at hz ⊢
      unfold poly
      cases hri : r i with
      | zero => rfl
      | succ m =>
        rw [Finset.sum_range_succ]
        rw [hri,Nat.add_sub_cancel] at hz
        simp [hz]
    · simp [drop,hl]
  rw [h]
  unfold poly
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold step
  ring

lemma lower (hp : Supported r p) (i : Fin k) :
    (fun x => deriv (total b r p) x - b i * total b r p x) =
      total b (drop r i) (step b p i) := by
  funext x
  have h : HasDerivAt (total b r p)
      (∑ l, (expPot (b l) x * b l * poly (r l) (p l) x +
        expPot (b l) x * poly (r l) (slope (p l)) x)) x := by
    unfold total
    apply HasDerivAt.fun_sum
    intro l _
    have hlin : HasDerivAt (fun y => b l*y) (b l) x := by
      simpa using (hasDerivAt_id' x).const_mul (b l)
    exact hlin.exp.fun_mul (poly_deriv (hp l _ le_rfl) x)
  rw [h.deriv,total,total,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [step_poly hp]
  ring

/-- The kernel of one first-order factor contains just its matching constant column.
    For any other column, a putative highest coefficient survives that factor. -/
lemma kernel (hb : Function.Injective b) (hp : Supported r p) (i : Fin k)
    (hz : ∀ l j, step b p i l j = 0) :
    (∀ l, l ≠ i → ∀ j, p l j = 0) ∧ (∀ j, j ≠ 0 → p i j = 0) := by
  constructor
  · intro l hli j
    by_contra hn
    let S := (Finset.range (r l)).filter (fun a => p l a ≠ 0)
    have hj : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_not_ge (hn ∘ hp l j)),hn⟩
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image id ⟨j,hj⟩
    have hnext : p l (a+1) = 0 := by
      by_contra hne
      have H := hmax (a+1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_not_ge (hne ∘ hp l (a+1))),hne⟩)
      exact (Nat.not_succ_le_self a) H
    have he := hz l a
    simp only [step,slope,hnext,mul_zero,add_zero] at he
    exact (mul_ne_zero (sub_ne_zero.mpr (hb.ne hli)) (Finset.mem_filter.mp ha).2) he
  · rintro (_|j) h
    · exact False.elim (h rfl)
    have he := hz i j
    simp only [step,sub_self,zero_mul,zero_add,slope] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma eliminate (hb : Function.Injective b) (hp : Supported r p) (hn : ∃ i j, p i j ≠ 0) :
    ∃ a : List ℝ, a.length < ∑ i, r i ∧
      ((∀ x, 0 < diffFactors a (total b r p) x) ∨ (∀ x, diffFactors a (total b r p) x < 0)) := by
  induction hsum : (∑ i, r i) using Nat.strong_induction_on generalizing r p with
  | ind N ih =>
    obtain ⟨i,j,hij⟩ := hn
    have hi : j < r i := lt_of_not_ge (hij ∘ hp i j)
    have hsize := drop_sum i (Nat.zero_lt_of_lt hi)
    by_cases he : ∃ l a, step b p i l a ≠ 0
    · obtain ⟨a,ha,hsgn⟩ := ih (∑ l, drop r i l) (by omega)
        (supported_step hp i) he rfl
      refine ⟨b i :: a,by rw [List.length_cons]; omega,?_⟩
      simp only [diffFactors,lower hp]
      exact hsgn
    push Not at he
    obtain ⟨hout,hin⟩ := kernel hb hp i he
    have hj : j = 0 := Classical.byContradiction fun h => hij (hin j h)
    subst j
    have eq (x : ℝ) : total b r p x = expPot (b i) x * p i 0 := by
      unfold total
      rw [Finset.sum_eq_single i]
      · unfold poly
        rw [Finset.sum_eq_single 0]
        · simp
        · intro l _ hl; rw [hin l hl,zero_mul]
        · exact fun h => False.elim (h (Finset.mem_range.mpr hi))
      · intro l _ hl
        simp [poly,hout l hl]
      · simp
    refine ⟨[],by simp; omega,?_⟩
    simp only [diffFactors,eq]
    rcases lt_or_gt_of_ne hij with h|h
    · exact Or.inr fun x => mul_neg_of_pos_of_neg (Real.exp_pos _) h
    · exact Or.inl fun x => mul_pos (Real.exp_pos _) h

lemma neg_factors (a : List ℝ) (g : ℝ → ℝ) :
    diffFactors a (-g) = -diffFactors a g := by
  induction a generalizing g with
  | nil => rfl
  | cons z a ih =>
    have he : (fun x => deriv (-g) x - z * (-g) x) = -(fun x => deriv g x - z * g x) := by
      funext x
      rw [deriv.neg,Pi.neg_apply,Pi.neg_apply]
      ring
    rw [diffFactors,diffFactors,he,ih]

lemma bound (hM205 : M205) (hb : Function.Injective b) (hp : Supported r p)
    (hn : ∃ i j, p i j ≠ 0) : ZeroBound (total b r p) Set.univ ((∑ i, r i)-1) := by
  obtain ⟨a,ha,hsgn⟩ := eliminate hb hp hn
  have hbound : ZeroBound (total b r p) Set.univ a.length := by
    rcases hsgn with h|h
    · refine ((hM205 a _).1 ?_ h).1
      intro m
      apply ContDiff.differentiable_iteratedDeriv'
      unfold total poly expPot
      fun_prop
    · have hd (m : ℕ) : Differentiable ℝ (iteratedDeriv m (-total b r p)) := by
        apply ContDiff.differentiable_iteratedDeriv'
        apply ContDiff.neg
        unfold total poly expPot
        fun_prop
      have hv := ((hM205 a _).1 hd (by
        intro x
        rw [neg_factors,Pi.neg_apply]
        exact neg_pos.mpr (h x))).1
      intro n t q ht hq
      refine hv n t q ht fun i => ⟨(hq i).1,(hq i).2.1,?_⟩
      intro j hj
      rw [iteratedDeriv_neg,(hq i).2.2 _ hj,neg_zero]
  exact fun n t q ht hq => (hbound n t q ht hq).trans (by omega)

/- Keep a free power index. A new real root combines two consecutive moments,
   so M202 supplies all differentiations without any division by root factors. -/

def mon (a : List ℝ) (k : ℕ) (x s : ℝ) :=
  s^k * (a.map (fun z => s-z)).prod * expPot s x

def momentAt (μ : Measure ℝ) (a : List ℝ) (k : ℕ) (x : ℝ) :=
  ∫ s, mon a k x s ∂μ

variable {μ : Measure ℝ}

lemma mon_cons (a : List ℝ) (z : ℝ) (k : ℕ) (x : ℝ) :
    mon (z::a) k x = fun s => mon a (k+1) x s - z * mon a k x s := by
  funext s
  simp only [mon,List.map_cons,List.prod_cons,pow_succ]
  ring

lemma integrable (hM202 : M202) (hμ : PosMeasure μ) (a : List ℝ)
    (k : ℕ) (x : ℝ) (hx : x < 1) : Integrable (mon a k x) μ := by
  induction a generalizing k with
  | nil =>
    have h := hM202 μ hμ k x hx
    by_contra hn
    have he := integral_undef hn
    simp only [mon,List.map_nil,List.prod_nil,mul_one] at he
    exact h.2.2.ne' (h.2.1.trans he)
  | cons z a ih =>
    rw [mon_cons]
    exact (ih (k+1)).sub ((ih k).const_mul z)

lemma recur (hM202 : M202) (hμ : PosMeasure μ) (a : List ℝ) (z : ℝ)
    (k : ℕ) (x : ℝ) (hx : x < 1) :
    momentAt μ (z::a) k x = momentAt μ a (k+1) x - z * momentAt μ a k x := by
  unfold momentAt
  simp only [mon_cons]
  rw [integral_sub (integrable hM202 hμ a _ x hx)
    ((integrable hM202 hμ a k x hx).const_mul z),integral_const_mul]

lemma derive (hM202 : M202) (hμ : PosMeasure μ)
    (a : List ℝ) (k : ℕ) (x : ℝ) (hx : x < 1) :
    HasDerivAt (momentAt μ a k) (momentAt μ a (k+1) x) x := by
  induction a generalizing k with
  | nil =>
    have h (j : ℕ) (y : ℝ) (hy : y < 1) :
        momentAt μ [] j y = iteratedDeriv j (Laplace μ) y := by
      simpa [momentAt,mon] using (hM202 μ hμ j y hy).2.1.symm
    rw [h _ _ hx,iteratedDeriv_succ]
    apply (hM202 μ hμ k x hx).1.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact h _ _ hy
  | cons z a ih =>
    rw [recur hM202 hμ a z _ _ hx]
    apply ((ih (k+1)).fun_sub ((ih k).const_mul z)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact recur hM202 hμ a z k y hy

lemma product_rule (hM202 : M202) (hμ : PosMeasure μ)
    (a b : List ℝ) (g : ℝ → ℝ) (hg : ∀ x, x < 1 → g x = momentAt μ b 0 x)
    (x : ℝ) (hx : x < 1) :
    diffFactors a g x = momentAt μ (a.reverse ++ b) 0 x := by
  induction a generalizing g b with
  | nil => simpa [diffFactors] using hg _ hx
  | cons z a ih =>
    rw [diffFactors,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    intro y hy
    have he : g =ᶠ[𝓝 y] momentAt μ b 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hy) fun _ h => hg _ h
    rw [he.deriv_eq,(derive hM202 hμ b 0 y hy).deriv,hg y hy,recur hM202 hμ b z 0 y hy]

end M206Aux

open M206Aux

theorem verifiedM206 (hM205 : M205) (hM202 : M202) : M206 := by
  constructor
  · intro k b r p hb hn
    let q := fun i (j : ℕ) => if h : j < r i then p i ⟨j,h⟩ else 0
    have hq : Supported r q := by
      intro i j h
      simp [q,not_lt.mpr h]
    obtain ⟨i,j,hij⟩ := hn
    have hn' : ∃ i j, q i j ≠ 0 := ⟨i,j.val,by simpa [q,j.isLt] using hij⟩
    have he : (fun x : ℝ => ∑ i, expPot (b i) x * ∑ j, p i j * x^j.val) =
        total b r q := by
      funext x
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold poly
      rw [← Fin.sum_univ_eq_sum_range]
      simp [q]
    rw [he]
    exact bound hM205 hb hq hn'
  · intro μ hμ a x hx
    have h (t : ℝ) (_ : t < 1) : Laplace μ t = momentAt μ [] 0 t := by
      simp [Laplace,momentAt,mon]
    simpa only [momentAt,mon,List.append_nil,List.map_reverse,List.prod_reverse,pow_zero,one_mul]
      using product_rule hM202 hμ a [] (Laplace μ) h x hx

end Sphere.Proofs
