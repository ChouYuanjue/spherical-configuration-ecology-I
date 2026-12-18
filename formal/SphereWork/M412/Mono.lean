import SphereWork.M412.BernSound

noncomputable section
open scoped BigOperators
open Finset

namespace Sphere.Work.M412

/-- A common multiple of the binomial coefficients C(n,j), j=0..n, for n=4..16. -/
def Lbin (n : ℕ) : ℕ :=
  match n with
  | 4 => 12 | 5 => 10 | 6 => 60 | 7 => 105 | 8 => 280 | 9 => 252
  | 10 => 2520 | 11 => 2310 | 12 => 27720 | 13 => 25740 | 14 => 24024
  | 15 => 45045 | 16 => 720720 | _ => 1

lemma Lbin_dvd {n j : ℕ} (hn : 4 ≤ n) (hn' : n ≤ 16) (hj : j ≤ n) :
    Nat.choose n j ∣ Lbin n := by
  interval_cases n <;> interval_cases j <;> decide

lemma list_sum_range_map (f : ℕ → Int) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Finset.sum_range_succ]

/-- Integer monomial-to-Bernstein conversion, scaled by `n!`. -/
def bern1Z (n : ℕ) (c : List Int) : List Int :=
  (List.range (n+1)).map (fun i =>
    ((List.range (i+1)).map (fun j => c.getD j 0 *
      ((Nat.choose i j * (Lbin n / Nat.choose n j) : ℕ) : Int))).sum)

def evalMonoZ (n : ℕ) (c : List Int) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (c.getD j 0 : ℝ) * u^j

lemma bern1Z_getD (n : ℕ) (c : List Int) {i : ℕ} (hi : i < n+1) :
    (bern1Z n c).getD i 0 =
      ∑ j ∈ Finset.range (i+1), c.getD j 0 *
        ((Nat.choose i j * (Lbin n / Nat.choose n j) : ℕ) : Int) := by
  unfold bern1Z
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [list_sum_range_map]

lemma bern_coeff_identity_nat (n j k : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 16)
    (hjk : j + k ≤ n) :
    Nat.choose (j+k) j * (Lbin n / Nat.choose n j) * Nat.choose n (j+k) =
      Lbin n * Nat.choose (n-j) k := by
  have hdvd := Lbin_dvd hn hn' (by omega : j ≤ n)
  have hq : Nat.choose n j * (Lbin n / Nat.choose n j) = Lbin n :=
    Nat.mul_div_cancel' hdvd
  have h1 := Nat.choose_mul (n := n) (k := j+k) (s := j) (by omega : j ≤ j+k)
  have hsub : j + k - j = k := by omega
  rw [hsub] at h1
  -- h1: n.choose (j+k) * (j+k).choose j = n.choose j * (n-j).choose k
  calc
    Nat.choose (j+k) j * (Lbin n / Nat.choose n j) * Nat.choose n (j+k)
        = (Nat.choose n (j+k) * Nat.choose (j+k) j) * (Lbin n / Nat.choose n j) := by ring
    _ = (Nat.choose n j * Nat.choose (n-j) k) * (Lbin n / Nat.choose n j) := by rw [h1]
    _ = (Nat.choose n j * (Lbin n / Nat.choose n j)) * Nat.choose (n-j) k := by ring
    _ = Lbin n * Nat.choose (n-j) k := by rw [hq]

lemma bern_coeff_identity (n j k : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 16)
    (hjk : j + k ≤ n) :
    ((Nat.choose (j+k) j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
        (Nat.choose n (j+k) : ℝ) =
      (Lbin n : ℝ) * (Nat.choose (n-j) k : ℝ) := by
  exact_mod_cast bern_coeff_identity_nat n j k hn hn' hjk

lemma bernEval_bern1Z (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 16) (c : List Int) (u : ℝ) :
    bernEval n ((bern1Z n c).map (fun x : Int => (x : ℝ))) u =
      (Lbin n : ℝ) * evalMonoZ n c u := by
  unfold bernEval evalMonoZ
  have hB : ∀ i ∈ Finset.range (n+1),
      ((bern1Z n c).map (fun x : Int => (x : ℝ))).getD i 0 =
      ∑ j ∈ Finset.range (i+1),
        (c.getD j 0 : ℝ) *
          ((Nat.choose i j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) := by
    intro i hi
    rw [getD_map_cast, bern1Z_getD n c (by simpa using Finset.mem_range.mp hi)]
    push_cast
    rfl
  calc
    (∑ i ∈ Finset.range (n+1),
      ((bern1Z n c).map (fun x : Int => (x : ℝ))).getD i 0 *
        (Nat.choose n i : ℝ) * u^i * (1-u)^(n-i))
      = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1),
          (c.getD j 0 : ℝ) *
            ((Nat.choose i j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
            (Nat.choose n i : ℝ) * u^i * (1-u)^(n-i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hB i hi, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1-j),
          (c.getD j 0 : ℝ) *
            ((Nat.choose (j+k) j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
            (Nat.choose n (j+k) : ℝ) * u^(j+k) * (1-u)^(n-(j+k)) := by
          exact sum_range_range_shift
            (fun i j => (c.getD j 0 : ℝ) *
              ((Nat.choose i j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
              (Nat.choose n i : ℝ) * u^i * (1-u)^(n-i)) n
    _ = ∑ j ∈ Finset.range (n+1),
          (Lbin n : ℝ) * (c.getD j 0 : ℝ) * u^j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
          have hinner : (∑ k ∈ Finset.range (n+1-j),
              (c.getD j 0 : ℝ) *
                ((Nat.choose (j+k) j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
                (Nat.choose n (j+k) : ℝ) * u^(j+k) * (1-u)^(n-(j+k))) =
              (Lbin n : ℝ) * (c.getD j 0 : ℝ) * u^j *
                ∑ k ∈ Finset.range (n+1-j),
                  (Nat.choose (n-j) k : ℝ) * u^k * (1-u)^(n-j-k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' : k ≤ n - j := by
              have := Finset.mem_range.mp hk; omega
            have hjk : j + k ≤ n := by omega
            have hpow : u^(j+k) = u^j * u^k := by rw [pow_add]
            have hexp : n - (j+k) = n - j - k := by omega
            rw [hpow, hexp]
            have hAB := bern_coeff_identity n j k hn hn' hjk
            calc
              (c.getD j 0 : ℝ) *
                  ((Nat.choose (j+k) j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
                  (Nat.choose n (j+k) : ℝ) * (u^j * u^k) * (1-u)^(n-j-k)
                  = (c.getD j 0 : ℝ) *
                    (((Nat.choose (j+k) j * (Lbin n / Nat.choose n j) : ℕ) : ℝ) *
                      (Nat.choose n (j+k) : ℝ)) * u^j * u^k * (1-u)^(n-j-k) := by ring
              _ = (c.getD j 0 : ℝ) *
                    ((Lbin n : ℝ) * (Nat.choose (n-j) k : ℝ)) *
                    u^j * u^k * (1-u)^(n-j-k) := by rw [hAB]
              _ = (Lbin n : ℝ) * (c.getD j 0 : ℝ) * u^j *
                    ((Nat.choose (n-j) k : ℝ) * u^k * (1-u)^(n-j-k)) := by ring
          rw [hinner]
          have hadd := add_pow (u : ℝ) (1-u) (n-j)
          have hre : u + (1-u) = 1 := by ring
          rw [hre, one_pow] at hadd
          have hrange : n - j + 1 = n + 1 - j := by omega
          rw [hrange] at hadd
          have hsum : (∑ k ∈ Finset.range (n+1-j),
              (Nat.choose (n-j) k : ℝ) * u^k * (1-u)^(n-j-k)) = 1 := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hadd.symm
          rw [hsum, mul_one]
    _ = (Lbin n : ℝ) * ∑ j ∈ Finset.range (n+1),
          (c.getD j 0 : ℝ) * u^j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          ring

end Sphere.Work.M412
