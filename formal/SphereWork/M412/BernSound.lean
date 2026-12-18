import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
open Finset

namespace Sphere.Work.M412

/-- Pascal adjacent-sum operator used by the integer checker. -/
def pascal : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | x :: y :: xs => (x + y) :: pascal (y :: xs)

def splitL (k : ℕ) (a : List ℝ) : List ℝ :=
  match k with
  | 0 => []
  | k+1 => (a.getD 0 0) * (2 : ℝ)^k :: splitL k (pascal a)

def splitOf (a : List ℝ) : List ℝ := splitL a.length a

def splitR (a : List ℝ) : List ℝ := (splitOf a.reverse).reverse

/-- Bernstein evaluation of a coefficient list in degree `n`. -/
def bernEval (n : ℕ) (a : List ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1),
    a.getD i 0 * (Nat.choose n i : ℝ) * u^i * (1-u)^(n-i)

lemma length_pascal : ∀ (a : List ℝ), (pascal a).length = a.length - 1
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by simp [pascal, length_pascal (y :: xs)]

lemma pascal_getD_zero : ∀ (a : List ℝ) (i : ℕ), i + 1 < a.length →
    (pascal a).getD i 0 = a.getD i 0 + a.getD (i+1) 0
  | [], i, h => by simp at h
  | [x], i, h => by simp at h
  | x :: y :: xs, i, h => by
      cases i with
      | zero => simp [pascal]
      | succ i =>
          simp only [pascal, List.getD_cons_succ]
          exact pascal_getD_zero (y :: xs) i (by simpa using h)

lemma sum_pascal (b : ℕ → ℝ) (p : ℕ) :
    (∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * b j) +
      (∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * b (j+1)) =
    ∑ j ∈ Finset.range (p+2), (Nat.choose (p+1) j : ℝ) * b j := by
  rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (p+1) j : ℝ) * b j) (p+1)]
  have hleft : (∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * b j) =
      (∑ j ∈ Finset.range p, (Nat.choose p (j+1) : ℝ) * b (j+1)) +
        (Nat.choose p 0 : ℝ) * b 0 := by
    rw [Finset.sum_range_succ' (f := fun j => (Nat.choose p j : ℝ) * b j) p]
  rw [hleft]
  have hcombine : (∑ j ∈ Finset.range (p+1),
      (Nat.choose (p+1) (j+1) : ℝ) * b (j+1)) =
      (∑ j ∈ Finset.range p, (Nat.choose p j : ℝ) * b (j+1)) +
      (∑ j ∈ Finset.range p, (Nat.choose p (j+1) : ℝ) * b (j+1)) +
      (Nat.choose p p : ℝ) * b (p+1) := by
    rw [Finset.sum_range_succ (f := fun j => (Nat.choose (p+1) (j+1) : ℝ) * b (j+1)) p]
    have hlast : (Nat.choose (p+1) (p+1) : ℝ) * b (p+1) =
        (Nat.choose p p : ℝ) * b (p+1) := by
      rw [Nat.choose_self, Nat.choose_self]
    rw [hlast]
    have hmid : (∑ j ∈ Finset.range p, (Nat.choose (p+1) (j+1) : ℝ) * b (j+1)) =
        (∑ j ∈ Finset.range p, (Nat.choose p j : ℝ) * b (j+1)) +
        (∑ j ∈ Finset.range p, (Nat.choose p (j+1) : ℝ) * b (j+1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : (Nat.choose (p+1) (j+1) : ℝ) =
          (Nat.choose p j : ℝ) + (Nat.choose p (j+1) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_succ p j).symm
      rw [hc, add_mul]
    rw [hmid]
  rw [hcombine]
  have hsecond : (∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * b (j+1)) =
      (∑ j ∈ Finset.range p, (Nat.choose p j : ℝ) * b (j+1)) +
      (Nat.choose p p : ℝ) * b (p+1) := by
    rw [Finset.sum_range_succ]
  rw [hsecond]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  ring

lemma pascal_getD (a : List ℝ) (p i : ℕ) (h : i + p < a.length) :
    (pascal^[p] a).getD i 0 =
      ∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * a.getD (i+j) 0 := by
  induction p generalizing a i with
  | zero =>
      rw [Finset.sum_range_one]
      simp
  | succ p ih =>
      have hiter : pascal^[p+1] a = pascal^[p] (pascal a) := by
        rw [Function.iterate_succ_apply]
      rw [hiter]
      have hlen : i + p < (pascal a).length := by
        rw [length_pascal]
        omega
      rw [ih (pascal a) i hlen]
      have hsplit : ∀ j ∈ Finset.range (p+1),
          (pascal a).getD (i+j) 0 = a.getD (i+j) 0 + a.getD (i+(j+1)) 0 := by
        intro j hj
        have h := pascal_getD_zero a (i+j) (by
          have hj' := Finset.mem_range.mp hj; omega)
        simpa [Nat.add_assoc] using h
      rw [Finset.sum_congr rfl (fun j hj => by rw [hsplit j hj])]
      have hsum : ∑ j ∈ Finset.range (p+1),
          (Nat.choose p j : ℝ) * (a.getD (i+j) 0 + a.getD (i+(j+1)) 0) =
          (∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * a.getD (i+j) 0) +
          (∑ j ∈ Finset.range (p+1), (Nat.choose p j : ℝ) * a.getD (i+(j+1)) 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum]
      exact sum_pascal (fun j => a.getD (i+j) 0) p


lemma length_splitL : ∀ (k : ℕ) (a : List ℝ), (splitL k a).length = k
  | 0, a => rfl
  | k+1, a => by
      simp only [splitL, List.length_cons, length_splitL k (pascal a)]

lemma length_splitOf (a : List ℝ) : (splitOf a).length = a.length := by
  simp [splitOf, length_splitL]

lemma length_splitR (a : List ℝ) : (splitR a).length = a.length := by
  simp [splitR, splitOf, length_splitL]

lemma splitL_getD (a : List ℝ) (k i : ℕ) (hk : k ≤ a.length) (hi : i < k) :
    (splitL k a).getD i 0 =
      (2 : ℝ)^(k-1-i) * ∑ j ∈ Finset.range (i+1),
        (Nat.choose i j : ℝ) * a.getD j 0 := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
      cases i with
      | zero =>
          simp only [splitL, List.getD_cons_zero]
          rw [Finset.sum_range_one]
          norm_num
          ring
      | succ i =>
          have hk' : k ≤ (pascal a).length := by
            rw [length_pascal]
            omega
          have hi' : i < k := by omega
          have hstep : (splitL (k+1) a).getD (i+1) 0 =
              (splitL k (pascal a)).getD i 0 := by
            simp [splitL]
          rw [hstep, ih (pascal a) i hk' hi']
          -- expand (pascal a).getD j
          have hsplit : ∀ j ∈ Finset.range (i+1),
              (pascal a).getD j 0 = a.getD j 0 + a.getD (j+1) 0 := by
            intro j hj
            apply pascal_getD_zero
            have hj' := Finset.mem_range.mp hj
            omega
          rw [Finset.sum_congr rfl (fun j hj => by rw [hsplit j hj])]
          -- binomial sum identity
          have hsum : (∑ j ∈ Finset.range (i+1),
              (Nat.choose i j : ℝ) * (a.getD j 0 + a.getD (j+1) 0)) =
              (∑ j ∈ Finset.range (i+1), (Nat.choose i j : ℝ) * a.getD j 0) +
              (∑ j ∈ Finset.range (i+1), (Nat.choose i j : ℝ) * a.getD (j+1) 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hsum]
          -- equals sum for i+1
          have hnext : (∑ j ∈ Finset.range (i+1), (Nat.choose i j : ℝ) * a.getD j 0) +
              (∑ j ∈ Finset.range (i+1), (Nat.choose i j : ℝ) * a.getD (j+1) 0) =
              ∑ j ∈ Finset.range (i+2), (Nat.choose (i+1) j : ℝ) * a.getD j 0 :=
            sum_pascal (fun j => a.getD j 0) i
          rw [hnext]
          have hexp : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
          have hrange : i + 1 + 1 = i + 2 := by omega
          rw [hexp, hrange]



lemma sum_range_range_shift (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1), f i j) =
    ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1-j), f (j+k) j := by
  have h1 : ∀ i ∈ Finset.range (n+1),
      (∑ j ∈ Finset.range (i+1), f i j) =
      ∑ j ∈ Finset.range (n+1), if j ≤ i then f i j else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun j _ => rfl)
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hj
      refine ⟨?_, by omega⟩
      have hi' := Finset.mem_range.mp hi
      omega
    · rintro ⟨hj, hle⟩; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
  have hsplit : (∑ i ∈ Finset.range (n+1), if j ≤ i then f i j else 0) =
      (∑ i ∈ Finset.range j, if j ≤ i then f i j else 0) +
      (∑ k ∈ Finset.range (n+1-j), if j ≤ j+k then f (j+k) j else 0) := by
    have h := Finset.sum_range_add (fun i => if j ≤ i then f i j else 0) j (n+1-j)
    rw [show j + (n+1-j) = n+1 by omega] at h
    exact h
  rw [hsplit]
  have hzero : (∑ i ∈ Finset.range j, if j ≤ i then f i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ j ≤ i := by have := Finset.mem_range.mp hi; omega
    simp [this]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp


lemma choose_product (n j k : ℕ) (hjk : j + k ≤ n) :
    (Nat.choose (j+k) j : ℝ) * (Nat.choose n (j+k) : ℝ) =
      (Nat.choose n j : ℝ) * (Nat.choose (n-j) k : ℝ) := by
  have h := Nat.choose_mul (n := n) (k := j+k) (s := j) (by omega : j ≤ j+k)
  have hsub : j + k - j = k := by omega
  rw [hsub] at h
  have h' : n.choose (j+k) * (j+k).choose j = n.choose j * (n-j).choose k := h
  have h'' := congrArg (fun m : ℕ => (m : ℝ)) h'
  push_cast at h''
  rw [mul_comm] at h''
  exact h''

lemma evalBern_splitL (n : ℕ) (a : List ℝ) (ha : a.length = n+1) (u : ℝ) :
    bernEval n (splitOf a) (2*u) = (2:ℝ)^n * bernEval n a u := by
  have hli : ∀ i ∈ Finset.range (n+1),
      (splitOf a).getD i 0 =
        (2:ℝ)^(n-i) * ∑ j ∈ Finset.range (i+1),
          (Nat.choose i j : ℝ) * a.getD j 0 := by
    intro i hi
    rw [show splitOf a = splitL (n+1) a by simp [splitOf, ha]]
    have h := splitL_getD a (n+1) i (by omega) (by simpa using Finset.mem_range.mp hi)
    simpa using h
  calc
    bernEval n (splitOf a) (2*u)
      = ∑ i ∈ Finset.range (n+1),
          ((2:ℝ)^(n-i) * ∑ j ∈ Finset.range (i+1),
            (Nat.choose i j : ℝ) * a.getD j 0) *
            (Nat.choose n i : ℝ) * (2*u)^i * (1-2*u)^(n-i) := by
          unfold bernEval
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hli i hi]
    _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1),
          (2:ℝ)^(n-i) * (Nat.choose i j : ℝ) * a.getD j 0 *
            (Nat.choose n i : ℝ) * (2*u)^i * (1-2*u)^(n-i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          ring
    _ = ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1-j),
          (2:ℝ)^(n-(j+k)) * (Nat.choose (j+k) j : ℝ) * a.getD j 0 *
            (Nat.choose n (j+k) : ℝ) * (2*u)^(j+k) * (1-2*u)^(n-(j+k)) := by
          exact sum_range_range_shift
            (fun i j => (2:ℝ)^(n-i) * (Nat.choose i j : ℝ) * a.getD j 0 *
              (Nat.choose n i : ℝ) * (2*u)^i * (1-2*u)^(n-i)) n
    _ = ∑ j ∈ Finset.range (n+1),
          (2:ℝ)^n * (Nat.choose n j : ℝ) * a.getD j 0 * u^j *
            (1-u)^(n-j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
          have hinner : (∑ k ∈ Finset.range (n+1-j),
              (2:ℝ)^(n-(j+k)) * (Nat.choose (j+k) j : ℝ) * a.getD j 0 *
                (Nat.choose n (j+k) : ℝ) * (2*u)^(j+k) * (1-2*u)^(n-(j+k))) =
              (2:ℝ)^n * (Nat.choose n j : ℝ) * a.getD j 0 * u^j *
                ∑ k ∈ Finset.range (n+1-j),
                  (Nat.choose (n-j) k : ℝ) * u^k * (1-2*u)^(n-j-k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' : k ≤ n - j := by
              have := Finset.mem_range.mp hk; omega
            have hjk : j + k ≤ n := by omega
            have hp : (2:ℝ)^(n-(j+k)) * (2*u)^(j+k) =
                (2:ℝ)^n * u^j * u^k := by
              calc
                (2:ℝ)^(n-(j+k)) * (2*u)^(j+k)
                    = (2:ℝ)^(n-(j+k)) * ((2:ℝ)^(j+k) * u^(j+k)) := by rw [mul_pow]
                _ = ((2:ℝ)^(n-(j+k)) * (2:ℝ)^(j+k)) * u^(j+k) := by rw [mul_assoc]
                _ = (2:ℝ)^(n-(j+k)+(j+k)) * u^(j+k) := by rw [← pow_add]
                _ = (2:ℝ)^n * u^(j+k) := by rw [show n-(j+k)+(j+k)=n by omega]
                _ = (2:ℝ)^n * u^j * u^k := by rw [pow_add]; ring
            have hc := choose_product n j k hjk
            calc
              (2:ℝ)^(n-(j+k)) * (Nat.choose (j+k) j : ℝ) * a.getD j 0 *
                    (Nat.choose n (j+k) : ℝ) * (2*u)^(j+k) * (1-2*u)^(n-(j+k))
                  = ((2:ℝ)^(n-(j+k)) * (2*u)^(j+k)) *
                    ((Nat.choose (j+k) j : ℝ) * (Nat.choose n (j+k) : ℝ)) *
                    a.getD j 0 * (1-2*u)^(n-(j+k)) := by ring
              _ = ((2:ℝ)^n * u^j * u^k) *
                    ((Nat.choose n j : ℝ) * (Nat.choose (n-j) k : ℝ)) *
                    a.getD j 0 * (1-2*u)^(n-(j+k)) := by rw [hp, hc]
              _ = (2:ℝ)^n * (Nat.choose n j : ℝ) * a.getD j 0 * u^j *
                    ((Nat.choose (n-j) k : ℝ) * u^k * (1-2*u)^(n-j-k)) := by
                  have hexp : n - (j+k) = n - j - k := by omega
                  rw [hexp]
                  ring
          rw [hinner]
          congr 1
          have hadd := add_pow (u : ℝ) (1-2*u) (n-j)
          have hre : u + (1-2*u) = 1-u := by ring
          rw [hre] at hadd
          have hrange : n - j + 1 = n + 1 - j := by omega
          rw [← hrange]
          simpa [mul_comm, mul_left_comm, mul_assoc, Nat.sub_sub] using hadd.symm
    _ = (2:ℝ)^n * bernEval n a u := by
          unfold bernEval
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          ring


lemma getD_reverse (a : List ℝ) (i : ℕ) (hi : i < a.length) :
    a.reverse.getD i 0 = a.getD (a.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

lemma bernEval_reverse (n : ℕ) (a : List ℝ) (ha : a.length = n+1) (v : ℝ) :
    bernEval n a.reverse v = bernEval n a (1-v) := by
  unfold bernEval
  have hterm : ∀ i ∈ Finset.range (n+1),
      a.reverse.getD i 0 * (Nat.choose n i : ℝ) * v^i * (1-v)^(n-i) =
      a.getD (n-i) 0 * (Nat.choose n (n-i) : ℝ) * v^i * (1-v)^(n-i) := by
    intro i hi
    have hi' : i < a.length := by simpa [ha] using Finset.mem_range.mp hi
    rw [getD_reverse a i hi']
    have hsub : a.length - 1 - i = n - i := by omega
    rw [hsub, Nat.choose_symm (by omega : i ≤ n)]
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ → ℝ := fun j => a.getD j 0 * (Nat.choose n j : ℝ) * v^(n-j) * (1-v)^j
  have href := Finset.sum_range_reflect f (n+1)
  have hleft : (∑ i ∈ Finset.range (n+1),
      a.getD (n-i) 0 * (Nat.choose n (n-i) : ℝ) * v^i * (1-v)^(n-i)) =
      ∑ i ∈ Finset.range (n+1), f (n - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
    simp only [f]
    rw [show n - (n - i) = i by omega]
  calc
    (∑ i ∈ Finset.range (n+1),
      a.getD (n-i) 0 * (Nat.choose n (n-i) : ℝ) * v^i * (1-v)^(n-i))
        = ∑ i ∈ Finset.range (n+1), f (n - i) := hleft
    _ = ∑ j ∈ Finset.range (n+1), f j := by
          simpa using href
    _ = ∑ j ∈ Finset.range (n+1),
        a.getD j 0 * (Nat.choose n j : ℝ) * (1-v)^j * (1-(1-v))^(n-j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h : 1 - (1-v) = v := by ring
          rw [h]
          simp only [f]
          ring

lemma evalBern_splitR (n : ℕ) (a : List ℝ) (ha : a.length = n+1) (u : ℝ) :
    bernEval n (splitR a) (2*u-1) = (2:ℝ)^n * bernEval n a u := by
  have hrevlen : a.reverse.length = n+1 := by simp [ha]
  have h1 := evalBern_splitL n a.reverse hrevlen (1-u)
  have hret : 2*(1-u) = 1 - (2*u-1) := by ring
  unfold splitR
  have hlen : (splitOf a.reverse).length = n+1 := by
    rw [length_splitOf, hrevlen]
  rw [bernEval_reverse n (splitOf a.reverse) hlen (2*u-1)]
  rw [show 1 - (2*u-1) = 2*(1-u) by ring]
  rw [h1]
  rw [bernEval_reverse n a ha (1-u)]
  congr 1
  ring


def pascalZ : List Int → List Int
  | [] => []
  | [_] => []
  | x :: y :: xs => (x + y) :: pascalZ (y :: xs)

def splitLZ (k : ℕ) (a : List Int) : List Int :=
  match k with
  | 0 => []
  | k+1 => (a.getD 0 0) * (2:Int)^k :: splitLZ k (pascalZ a)

def splitOfZ (a : List Int) : List Int := splitLZ a.length a

def splitRZ (a : List Int) : List Int := (splitOfZ a.reverse).reverse

def allNonnegZ : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonnegZ xs

def check1Z : Nat → List Int → Bool
  | 0, a => allNonnegZ a
  | fuel+1, a =>
      if allNonnegZ a then true
      else check1Z fuel (splitLZ a.length a) && check1Z fuel (splitRZ a)

lemma map_pascalZ (a : List Int) :
    (pascalZ a).map (fun x : Int => (x : ℝ)) = pascal (a.map (fun x : Int => (x : ℝ))) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [pascalZ, pascal, List.map_cons, List.map_nil]
          rw [ih]
          simp [Int.cast_add]

lemma getD_map_cast (a : List Int) (i : ℕ) :
    (a.map (fun x : Int => (x : ℝ))).getD i 0 = (a.getD i 0 : ℝ) := by
  induction a generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih i

lemma map_splitLZ (k : ℕ) (a : List Int) :
    (splitLZ k a).map (fun x : Int => (x : ℝ)) = splitL k (a.map (fun x : Int => (x : ℝ))) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
      simp only [splitLZ, splitL, List.map_cons]
      rw [ih (pascalZ a), map_pascalZ a, getD_map_cast]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

lemma length_mapZ (a : List Int) : (a.map (fun x : Int => (x : ℝ))).length = a.length := by
  simp

lemma map_splitOfZ (a : List Int) :
    (splitOfZ a).map (fun x : Int => (x : ℝ)) = splitOf (a.map (fun x : Int => (x : ℝ))) := by
  unfold splitOfZ splitOf
  rw [map_splitLZ]
  congr 1
  simp

lemma map_splitRZ (a : List Int) :
    (splitRZ a).map (fun x : Int => (x : ℝ)) = splitR (a.map (fun x : Int => (x : ℝ))) := by
  unfold splitRZ splitR
  rw [List.map_reverse, map_splitOfZ, List.map_reverse]

lemma allNonnegZ_sound {a : List Int} (h : allNonnegZ a = true) :
    ∀ x ∈ a, (0 : ℝ) ≤ (x : ℝ) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      simp only [allNonnegZ, Bool.and_eq_true, decide_eq_true_eq] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact_mod_cast h.1
      · exact ih h.2 y hy

lemma getD_nonneg_of_allNonnegZ {a : List Int} (h : allNonnegZ a = true) (i : ℕ) :
    (0 : ℝ) ≤ (a.getD i 0 : ℝ) := by
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [Option.getD_some]
    exact allNonnegZ_sound h (a[i]) (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD]
    have hnone : a[i]? = none := List.getElem?_eq_none (by omega)
    simp [hnone]

lemma bernEval_nonneg_list {n : ℕ} {a : List Int}
    (h : allNonnegZ a = true) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bernEval n (a.map (fun x : Int => (x : ℝ))) u := by
  unfold bernEval
  refine Finset.sum_nonneg fun i hi => ?_
  have hx : 0 ≤ ((a.map (fun x : Int => (x : ℝ))).getD i 0) := by
    rw [getD_map_cast]
    exact getD_nonneg_of_allNonnegZ h i
  have hC : (0 : ℝ) ≤ (Nat.choose n i : ℝ) := by positivity
  have hu : 0 ≤ u^i := pow_nonneg hu0 i
  have h1u : 0 ≤ (1-u)^(n-i) := pow_nonneg (by linarith) _
  positivity


lemma length_splitLZ : ∀ (k : ℕ) (a : List Int), (splitLZ k a).length = k
  | 0, a => rfl
  | k+1, a => by
      simp only [splitLZ, List.length_cons, length_splitLZ k (pascalZ a)]

lemma length_splitOfZ (a : List Int) : (splitOfZ a).length = a.length := by
  simp [splitOfZ, length_splitLZ]

lemma length_splitRZ (a : List Int) : (splitRZ a).length = a.length := by
  simp [splitRZ, splitOfZ, length_splitLZ]

lemma check1Z_sound (fuel : ℕ) :
    ∀ (a : List Int) (n : ℕ), a.length = n+1 → check1Z fuel a = true →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ bernEval n (a.map (fun x : Int => (x : ℝ))) u := by
  induction fuel with
  | zero =>
      intro a n ha hcheck u hu0 hu1
      simp only [check1Z] at hcheck
      exact bernEval_nonneg_list hcheck hu0 hu1
  | succ fuel ih =>
      intro a n ha hcheck u hu0 hu1
      simp only [check1Z] at hcheck
      by_cases hnn : allNonnegZ a = true
      · exact bernEval_nonneg_list hnn hu0 hu1
      · simp only [hnn, Bool.false_eq_true, if_false, Bool.and_eq_true] at hcheck
        set l : List Int := splitLZ a.length a
        set r : List Int := splitRZ a
        have hl_len : l.length = n+1 := by
          simp [l, length_splitLZ, ha]
        have hr_len : r.length = n+1 := by
          simp [r, length_splitRZ, ha]
        have hl_check : check1Z fuel l = true := hcheck.1
        have hr_check : check1Z fuel r = true := hcheck.2
        set aR : List ℝ := a.map (fun x : Int => (x : ℝ))
        have haR : aR.length = n+1 := by simp [aR, ha]
        have hlR : l.map (fun x : Int => (x : ℝ)) = splitOf aR := by
          simp only [l, aR]
          rw [map_splitLZ]
          unfold splitOf
          simp [aR]
        have hrR : r.map (fun x : Int => (x : ℝ)) = splitR aR := by
          simp only [r, aR]
          rw [map_splitRZ]
        by_cases hu : u ≤ 1/2
        · have h2u0 : 0 ≤ 2*u := by linarith
          have h2u1 : 2*u ≤ 1 := by linarith
          have hL := ih l n hl_len hl_check (2*u) h2u0 h2u1
          rw [hlR] at hL
          have hsplit := evalBern_splitL n aR haR u
          have hpos : (0:ℝ) < (2:ℝ)^n := by positivity
          nlinarith
        · have hu' : 1/2 ≤ u := le_of_not_ge hu
          have h2u0 : 0 ≤ 2*u - 1 := by linarith
          have h2u1 : 2*u - 1 ≤ 1 := by linarith
          have hR := ih r n hr_len hr_check (2*u-1) h2u0 h2u1
          rw [hrR] at hR
          have hsplit := evalBern_splitR n aR haR u
          have hpos : (0:ℝ) < (2:ℝ)^n := by positivity
          nlinarith


def transposeZ : List (List Int) → List (List Int)
  | [] => []
  | r0 :: rs => (List.range r0.length).map (fun j => (r0 :: rs).map (fun r => r.getD j 0))

def allNonneg2Z : List (List Int) → Bool
  | [] => true
  | r :: rs => allNonnegZ r && allNonneg2Z rs

def check2Z : Nat → List (List Int) → Bool
  | 0, M => allNonneg2Z M
  | fuel+1, M =>
      if allNonneg2Z M then true
      else
        let L := M.map splitOfZ
        let R := M.map splitRZ
        check2Z fuel (transposeZ L) && check2Z fuel (transposeZ R)

lemma length_map_splitOfZ (M : List (List Int)) :
    (M.map splitOfZ).length = M.length := by simp
lemma length_map_splitRZ (M : List (List Int)) :
    (M.map splitRZ).length = M.length := by simp
lemma length_splitOfZ_eq (a : List Int) : (splitOfZ a).length = a.length := length_splitOfZ a
lemma length_splitRZ_eq (a : List Int) : (splitRZ a).length = a.length := length_splitRZ a

lemma getD_map_list (M : List (List Int)) (f : List Int → List Int)
    {i : ℕ} (hi : i < M.length) :
    (M.map f).getD i [] = f (M.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  simp

lemma transposeZ_getD (M : List (List Int)) {m n : ℕ}
    (hm : M.length = m) (hrows : ∀ i < m, (M.getD i []).length = n) (hn : 0 < n)
    {i j : ℕ} (hi : i < m) (hj : j < n) :
    ((transposeZ M).getD j []).getD i 0 = (M.getD i []).getD j 0 := by
  rcases M with _ | ⟨r0, rs⟩
  · simp at hm; omega
  · have hr0 : r0.length = n := by
      have := hrows 0 (by simp at hm; omega)
      simpa using this
    have hj0 : j < r0.length := by omega
    have h1 : (transposeZ (r0 :: rs)).getD j [] =
        (r0 :: rs).map (fun r => r.getD j 0) := by
      simp only [transposeZ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj0]
      simp
    rw [h1, List.getD_eq_getElem?_getD]
    have hi' : i < (r0 :: rs).length := by simpa [hm] using hi
    rw [List.getElem?_map, List.getElem?_eq_getElem hi']
    simp [List.getElem?_eq_getElem hi']

def castRow (r : List Int) : List ℝ := r.map (fun x : Int => (x : ℝ))
def castMat (M : List (List Int)) : List (List ℝ) := M.map castRow

lemma castMat_length (M : List (List Int)) : (castMat M).length = M.length := by simp [castMat]

lemma getD_map_castRow (M : List (List Int)) {i : ℕ} (hi : i < M.length) :
    (M.map castRow).getD i [] = castRow (M.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp [List.getElem?_eq_getElem hi]

lemma castMat_getD (M : List (List Int)) {i : ℕ} (hi : i < M.length) :
    (castMat M).getD i [] = castRow (M.getD i []) := by
  unfold castMat
  exact getD_map_castRow M hi

lemma castRow_length (r : List Int) : (castRow r).length = r.length := by simp [castRow]

def bernEval2 (n : ℕ) (M : List (List ℝ)) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1),
    bernEval n (M.getD i []) v * (Nat.choose n i : ℝ) * u^i * (1-u)^(n-i)



def Square (n : ℕ) (M : List (List Int)) : Prop :=
  M.length = n+1 ∧ ∀ i < n+1, (M.getD i []).length = n+1

lemma getD_castRow (r : List Int) (j : ℕ) :
    (castRow r).getD j 0 = (r.getD j 0 : ℝ) := by
  unfold castRow
  exact getD_map_cast r j

lemma bernEval2_castMat_getD (n : ℕ) {M : List (List Int)}
    (hM : Square n M) {i : ℕ} (hi : i < n+1) :
    (castMat M).getD i [] = castRow (M.getD i []) := by
  exact castMat_getD M (by rw [hM.1]; exact hi)

lemma square_transposeZ {n : ℕ} {M : List (List Int)} (hM : Square n M) :
    Square n (transposeZ M) := by
  constructor
  · rcases M with _ | ⟨r0, rs⟩
    · simp [Square] at hM
    · have hr0 : r0.length = n+1 := by
        have := hM.2 0 (by omega); simpa using this
      simp only [transposeZ, List.length_map, List.length_range, hr0]
  · intro j hj
    rcases M with _ | ⟨r0, rs⟩
    · simp [Square] at hM
    · have hr0 : r0.length = n+1 := by
        have := hM.2 0 (by omega); simpa using this
      have h1 : (transposeZ (r0 :: rs)).getD j [] =
          (r0 :: rs).map (fun r => r.getD j 0) := by
        simp only [transposeZ]
        have hj0 : j < r0.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj0]
        simp
      rw [h1]
      simp only [List.length_map]
      exact hM.1

lemma bernEval2_castMat_eq (n : ℕ) {M : List (List Int)} (hM : Square n M)
    (a b : ℝ) :
    bernEval2 n (castMat M) a b =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
        ((M.getD i []).getD j 0 : ℝ) * (Nat.choose n i : ℝ) * (Nat.choose n j : ℝ) *
          a^i * (1-a)^(n-i) * b^j * (1-b)^(n-j) := by
  unfold bernEval2
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n+1 := Finset.mem_range.mp hi
  rw [bernEval2_castMat_getD n hM hi']
  unfold bernEval
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_castRow]
  ring

lemma bernEval2_transpose {n : ℕ} {M : List (List Int)} (hM : Square n M) (a b : ℝ) :
    bernEval2 n (castMat (transposeZ M)) a b = bernEval2 n (castMat M) b a := by
  have hMT := square_transposeZ hM
  rw [bernEval2_castMat_eq n hMT, bernEval2_castMat_eq n hM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i < n+1 := Finset.mem_range.mp hi
  have hj' : j < n+1 := Finset.mem_range.mp hj
  have htr := transposeZ_getD M hM.1 hM.2 (by omega : 0 < n+1) hj' hi'
  -- htr: ((transposeZ M).getD i []).getD j 0 = (M.getD j []).getD i 0
  have htrR : (((transposeZ M).getD j []).getD i 0 : ℝ) = ((M.getD i []).getD j 0 : ℝ) := by
    -- need swapped indices: entry (j,i) of transpose = M_{i,j}
    have h2 := transposeZ_getD M hM.1 hM.2 (by omega : 0 < n+1) hi' hj'
    exact_mod_cast h2
  rw [htrR]
  -- htr unused
  ring


lemma square_map_splitOfZ {n : ℕ} {M : List (List Int)} (hM : Square n M) :
    Square n (M.map splitOfZ) := by
  constructor
  · simp [hM.1]
  · intro i hi
    have hiM : i < M.length := by rw [hM.1]; exact hi
    rw [getD_map_list M splitOfZ hiM, length_splitOfZ_eq, hM.2 i hi]

lemma square_map_splitRZ {n : ℕ} {M : List (List Int)} (hM : Square n M) :
    Square n (M.map splitRZ) := by
  constructor
  · simp [hM.1]
  · intro i hi
    have hiM : i < M.length := by rw [hM.1]; exact hi
    rw [getD_map_list M splitRZ hiM, length_splitRZ_eq, hM.2 i hi]

lemma getD_map_splitOfZ_cast (M : List (List Int)) (i : ℕ) :
    (castMat (M.map splitOfZ)).getD i [] =
      if i < M.length then splitOf (castRow (M.getD i [])) else [] := by
  by_cases hi : i < M.length
  · rw [if_pos hi]
    unfold castMat
    rw [getD_map_castRow (M.map splitOfZ) (by simp [hi])]
    have hrow : (M.map splitOfZ).getD i [] = splitOfZ (M.getD i []) := by
      simpa using getD_map_list M splitOfZ hi
    rw [hrow]
    unfold castRow
    exact map_splitOfZ (M.getD i [])
  · rw [if_neg hi]
    unfold castMat
    rw [List.getD_eq_getElem?_getD]
    have hnone : (M.map splitOfZ)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_map]; omega
    rw [List.getElem?_map, hnone]
    simp

lemma getD_map_splitRZ_cast (M : List (List Int)) (i : ℕ) :
    (castMat (M.map splitRZ)).getD i [] =
      if i < M.length then splitR (castRow (M.getD i [])) else [] := by
  by_cases hi : i < M.length
  · rw [if_pos hi]
    unfold castMat
    rw [getD_map_castRow (M.map splitRZ) (by simp [hi])]
    have hrow : (M.map splitRZ).getD i [] = splitRZ (M.getD i []) := by
      simpa using getD_map_list M splitRZ hi
    rw [hrow]
    unfold castRow
    exact map_splitRZ (M.getD i [])
  · rw [if_neg hi]
    unfold castMat
    rw [List.getD_eq_getElem?_getD]
    have hnone : (M.map splitRZ)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_map]; omega
    rw [List.getElem?_map, hnone]
    simp

lemma bernEval2_splitRowsL (n : ℕ) {M : List (List Int)} (hM : Square n M)
    (a v : ℝ) :
    bernEval2 n (castMat (M.map splitOfZ)) a (2*v) =
      (2:ℝ)^n * bernEval2 n (castMat M) a v := by
  unfold bernEval2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n+1 := Finset.mem_range.mp hi
  have hiM : i < M.length := by rw [hM.1]; exact hi'
  rw [getD_map_splitOfZ_cast M i, if_pos hiM]
  have hrowlen : (castRow (M.getD i [])).length = n+1 := by
    rw [castRow_length, hM.2 i hi']
  rw [evalBern_splitL n (castRow (M.getD i [])) hrowlen v]
  rw [castMat_getD M hiM]
  ring

lemma bernEval2_splitRowsR (n : ℕ) {M : List (List Int)} (hM : Square n M)
    (a v : ℝ) :
    bernEval2 n (castMat (M.map splitRZ)) a (2*v-1) =
      (2:ℝ)^n * bernEval2 n (castMat M) a v := by
  unfold bernEval2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n+1 := Finset.mem_range.mp hi
  have hiM : i < M.length := by rw [hM.1]; exact hi'
  rw [getD_map_splitRZ_cast M i, if_pos hiM]
  have hrowlen : (castRow (M.getD i [])).length = n+1 := by
    rw [castRow_length, hM.2 i hi']
  rw [evalBern_splitR n (castRow (M.getD i [])) hrowlen v]
  rw [castMat_getD M hiM]
  ring

lemma allNonneg2Z_row {M : List (List Int)} (h : allNonneg2Z M = true)
    {i : ℕ} (hi : i < M.length) : allNonnegZ (M.getD i []) = true := by
  induction M generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
      simp only [allNonneg2Z, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
          simp only [List.getD_cons_succ]
          exact ih h.2 (by simpa using hi)

lemma allNonneg2Z_getD {M : List (List Int)} (h : allNonneg2Z M = true)
    (i j : ℕ) : (0 : ℝ) ≤ ((M.getD i []).getD j 0 : ℝ) := by
  by_cases hi : i < M.length
  · have hrow := allNonneg2Z_row h hi
    exact getD_nonneg_of_allNonnegZ hrow j
  · rw [List.getD_eq_getElem?_getD]
    have hnone : M[i]? = none := List.getElem?_eq_none (by omega)
    simp [hnone]

lemma bernEval2_nonneg_allNonneg {n : ℕ} {M : List (List Int)}
    (h : allNonneg2Z M = true) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ bernEval2 n (castMat M) u v := by
  unfold bernEval2
  refine Finset.sum_nonneg fun i hi => ?_
  have hrow : allNonnegZ (M.getD i []) = true := by
    by_cases hiM : i < M.length
    · exact allNonneg2Z_row h hiM
    · rw [List.getD_eq_getElem?_getD]
      have hnone : M[i]? = none := List.getElem?_eq_none (by omega)
      simp [hnone, allNonnegZ]
  have hb : 0 ≤ bernEval n (castRow (M.getD i [])) v := by
    have := bernEval_nonneg_list (a := M.getD i []) hrow (n := n) hv0 hv1
    simpa [castRow] using this
  have hC : (0 : ℝ) ≤ (Nat.choose n i : ℝ) := by positivity
  have hu : 0 ≤ u^i := pow_nonneg hu0 i
  have h1u : 0 ≤ (1-u)^(n-i) := pow_nonneg (by linarith) _
  have hrowEq : (castMat M).getD i [] = castRow (M.getD i []) := by
    by_cases hiM : i < M.length
    · exact castMat_getD M hiM
    · have hlen : (castMat M).length ≤ i := by simp [castMat]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
      have hnoneM : M.getD i [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp
      rw [hnoneM]
      simp [castRow]
  rw [hrowEq]
  positivity

lemma check2Z_sound (fuel : ℕ) :
    ∀ (M : List (List Int)) (n : ℕ), Square n M → check2Z fuel M = true →
      ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        0 ≤ bernEval2 n (castMat M) u v := by
  induction fuel with
  | zero =>
      intro M n hM hcheck u v hu0 hu1 hv0 hv1
      simp only [check2Z] at hcheck
      exact bernEval2_nonneg_allNonneg hcheck hu0 hu1 hv0 hv1
  | succ fuel ih =>
      intro M n hM hcheck u v hu0 hu1 hv0 hv1
      simp only [check2Z] at hcheck
      by_cases hn : allNonneg2Z M = true
      · exact bernEval2_nonneg_allNonneg hn hu0 hu1 hv0 hv1
      · simp only [hn, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hcheck
        set L := M.map splitOfZ
        set R := M.map splitRZ
        have hLsq : Square n L := square_map_splitOfZ hM
        have hRsq : Square n R := square_map_splitRZ hM
        have hLt : Square n (transposeZ L) := square_transposeZ hLsq
        have hRt : Square n (transposeZ R) := square_transposeZ hRsq
        have hLcheck : check2Z fuel (transposeZ L) = true := hcheck.1
        have hRcheck : check2Z fuel (transposeZ R) = true := hcheck.2
        by_cases hv : v ≤ 1/2
        · have h2v0 : 0 ≤ 2*v := by linarith
          have h2v1 : 2*v ≤ 1 := by linarith
          have htrans := ih (transposeZ L) n hLt hLcheck (2*v) u h2v0 h2v1 hu0 hu1
          have hsym := bernEval2_transpose hLsq (2*v) u
          have hsplit := bernEval2_splitRowsL n hM u v
          have hpos : (0:ℝ) < (2:ℝ)^n := by positivity
          -- htrans : 0 ≤ bernEval2 n (castMat (transposeZ L)) (2*v) u
          rw [hsym] at htrans
          -- hsplit: bernEval2 n (castMat L) u (2*v) = 2^n * bernEval2 n (castMat M) u v
          have : 0 ≤ (2:ℝ)^n * bernEval2 n (castMat M) u v := by
            rw [← hsplit]; exact htrans
          nlinarith
        · have hv' : 1/2 ≤ v := le_of_not_ge hv
          have h2v0 : 0 ≤ 2*v - 1 := by linarith
          have h2v1 : 2*v - 1 ≤ 1 := by linarith
          have htrans := ih (transposeZ R) n hRt hRcheck (2*v-1) u h2v0 h2v1 hu0 hu1
          have hsym := bernEval2_transpose hRsq (2*v-1) u
          have hsplit := bernEval2_splitRowsR n hM u v
          have hpos : (0:ℝ) < (2:ℝ)^n := by positivity
          rw [hsym] at htrans
          have : 0 ≤ (2:ℝ)^n * bernEval2 n (castMat M) u v := by
            rw [← hsplit]; exact htrans
          nlinarith

end Sphere.Work.M412