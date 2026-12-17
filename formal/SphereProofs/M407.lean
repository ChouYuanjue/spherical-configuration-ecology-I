import SphereTasks.Part4
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped BigOperators
open Sphere.Tasks

namespace M407W

def Pz (k : ℕ) (A B z : ℝ) : ℝ :=
  let δ := B - A
  let cz := (B^k - A^k - δ * (k:ℝ) * A^(k-1)) / δ^2
  let ez := (k:ℝ) * (B^(k-1) - A^(k-1)) / δ^2 - 2 * cz / δ
  A^k + (k:ℝ) * A^(k-1) * (z - A) + (z - A)^2 * (cz + ez * (z - B))

def lz (k : ℕ) (A B : ℝ) : ℝ :=
  ((k:ℝ) * (A^(k-1) + B^(k-1)) * (B - A) - 2 * (B^k - A^k)) / (B - A)^3

lemma Rz_succ (k : ℕ) (A B z : ℝ) (hk : 1 ≤ k) (hAB : A ≠ B) :
    z^(k+1) - Pz (k+1) A B z =
      z * (z^k - Pz k A B z) + lz k A B * ((z-A)^2 * (z-B)^2) := by
  cases k with
  | zero => omega
  | succ n =>
    unfold Pz lz
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hδ : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
    field_simp [hδ]
    ring

end M407W

namespace M407W

lemma deriv_powF (s : ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => (s * (1 + y)) ^ k) x = s * (k : ℝ) * (s * (1 + x)) ^ (k - 1) := by
  have hlin : HasDerivAt (fun y : ℝ => s * (1 + y)) s x := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    simpa using h1.const_mul s
  have hp := hlin.pow k
  convert hp.deriv using 1
  ring

lemma cubicAt_eq_Pz (k : ℕ) (s a b t : ℝ) (hs : s ≠ 0) (hab : a < b) :
    cubicAt (fun x : ℝ => (s * (1 + x)) ^ k) a b t =
      Pz k (s*(1+a)) (s*(1+b)) (s*(1+t)) := by
  unfold cubicAt Pz
  rw [deriv_powF s k a, deriv_powF s k b]
  have hd : b - a ≠ 0 := by linarith
  have hδ : s*(1+b) - s*(1+a) ≠ 0 := by
    have : s*(1+b) - s*(1+a) = s*(b-a) := by ring
    rw [this]; exact mul_ne_zero hs (by linarith)
  field_simp [hd, hδ]
  ring

end M407W

namespace M407W

def Hpoly (k : ℕ) (A B z : ℝ) : ℝ :=
  z^(k-4) + ∑ j ∈ Finset.Ico 4 k, lz j A B * z^(k-1-j)

lemma Hpoly_succ (k : ℕ) (A B z : ℝ) (hk : 4 ≤ k) :
    Hpoly (k+1) A B z = z * Hpoly k A B z + lz k A B := by
  unfold Hpoly
  have h1 : k + 1 - 4 = (k - 4) + 1 := by omega
  have h2 : k + 1 - 1 = k := by omega
  rw [h1, h2, pow_succ]
  have hsum : ∑ j ∈ Finset.Ico 4 (k+1), lz j A B * z ^ (k - j) =
      (∑ j ∈ Finset.Ico 4 k, lz j A B * z ^ (k - j)) + lz k A B := by
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp
  rw [hsum]
  have hsum2 : ∑ j ∈ Finset.Ico 4 k, lz j A B * z ^ (k - j) =
      z * ∑ j ∈ Finset.Ico 4 k, lz j A B * z ^ (k - 1 - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjk : k - j = (k - 1 - j) + 1 := by omega
    rw [hjk, pow_succ]
    ring
  rw [hsum2]
  ring

lemma Rz_base4 (A B z : ℝ) (hAB : A ≠ B) :
    z^4 - Pz 4 A B z = (z-A)^2 * (z-B)^2 := by
  unfold Pz
  have hδ : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  norm_num
  field_simp [hδ]
  ring

lemma Rz_factor (k : ℕ) (A B z : ℝ) (hk : 4 ≤ k) (hAB : A ≠ B) :
    z^k - Pz k A B z = (z-A)^2 * (z-B)^2 * Hpoly k A B z := by
  induction k, hk using Nat.le_induction with
  | base => simpa [Hpoly] using Rz_base4 A B z hAB
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    rw [Rz_succ k A B z hk1 hAB, ih, Hpoly_succ k A B z hk]
    ring

end M407W

namespace M407W

lemma sum_pair_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, A^i * B^(n-1-i)) ≤
      (n : ℝ) * (A^(n-1) + B^(n-1)) := by
  set S := ∑ i ∈ Finset.range n, A^i * B^(n-1-i) with hSdef
  have hrefl : ∑ i ∈ Finset.range n, A^(n-1-i) * B^i = S := by
    have h := Finset.sum_range_reflect (fun i => A^i * B^(n-1-i)) n
    rw [hSdef]
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - 1 - (n - 1 - j) = j := by omega
    rw [hsub]
  have hpair : ∑ i ∈ Finset.range n, (A^i * B^(n-1-i) + A^(n-1-i) * B^i) =
      S + S := by
    rw [Finset.sum_add_distrib, hrefl]
  have hle : ∑ i ∈ Finset.range n, (A^i * B^(n-1-i) + A^(n-1-i) * B^i) ≤
      ∑ i ∈ Finset.range n, (A^(n-1) + B^(n-1)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    set j := n - 1 - i with hjdef
    have hij : i + j = n - 1 := by omega
    have hBi : A^i ≤ B^i := pow_le_pow_left₀ hA hAB i
    have hBj : A^j ≤ B^j := pow_le_pow_left₀ hA hAB j
    have hprod : 0 ≤ (B^i - A^i) * (B^j - A^j) :=
      mul_nonneg (sub_nonneg.mpr hBi) (sub_nonneg.mpr hBj)
    have hexp : (B^i - A^i) * (B^j - A^j) =
        B^(n-1) + A^(n-1) - A^j * B^i - A^i * B^j := by
      rw [← hij, pow_add, pow_add]
      ring
    have hswap : A^(n-1-i) = A^j := rfl
    have hswapB : B^(n-1-i) = B^j := rfl
    rw [hswap, hswapB]
    linarith
  have hsumconst : ∑ i ∈ Finset.range n, (A^(n-1) + B^(n-1)) =
      (n : ℝ) * (A^(n-1) + B^(n-1)) := by
    simp [mul_add]
  calc 2 * S = S + S := by ring
    _ = ∑ i ∈ Finset.range n, (A^i * B^(n-1-i) + A^(n-1-i) * B^i) := hpair.symm
    _ ≤ ∑ i ∈ Finset.range n, (A^(n-1) + B^(n-1)) := hle
    _ = (n : ℝ) * (A^(n-1) + B^(n-1)) := hsumconst

lemma lz_nonneg {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) {k : ℕ} (_hk : 4 ≤ k) :
    0 ≤ lz k A B := by
  unfold lz
  have hd : 0 < B - A := by linarith
  have hdne : B - A ≠ 0 := ne_of_gt hd
  have hgeom : (∑ i ∈ Finset.range k, A^i * B^(k-1-i)) * (B - A) = B^k - A^k := by
    have h := geom_sum₂_mul A B k
    -- h : (∑ i, A^i * B^(k-1-i))*(A-B)=A^k-B^k
    have : (∑ i ∈ Finset.range k, A^i * B ^ (k - 1 - i)) * (B - A) =
        -((∑ i ∈ Finset.range k, A^i * B ^ (k - 1 - i)) * (A - B)) := by ring
    rw [this, h]; ring
  have hineq := sum_pair_le hA (le_of_lt hAB) k
  have hnum : 0 ≤ (k : ℝ) * (A^(k-1) + B^(k-1)) * (B-A) - 2*(B^k - A^k) := by
    rw [← hgeom]
    have hpos : 0 ≤ (k : ℝ) * (A^(k-1) + B^(k-1)) - 2 * (∑ i ∈ Finset.range k, A^i * B^(k-1-i)) := by linarith
    calc 0 ≤ (B-A) * ((k : ℝ) * (A^(k-1) + B^(k-1)) - 2 * (∑ i ∈ Finset.range k, A^i * B^(k-1-i))) := mul_nonneg (le_of_lt hd) hpos
      _ = (k : ℝ) * (A^(k-1) + B^(k-1)) * (B-A) - 2*((∑ i ∈ Finset.range k, A^i * B^(k-1-i)) * (B-A)) := by ring
  have hrewrite :
      ((k : ℝ) * (A ^ (k - 1) + B ^ (k - 1)) * (B - A) - 2 * (B ^ k - A ^ k)) / (B - A) ^ 3
        = ((k : ℝ) * (A ^ (k - 1) + B ^ (k - 1)) * (B - A) - 2 * (B ^ k - A ^ k)) / (B - A) ^ 3 := rfl
  exact div_nonneg hnum (pow_nonneg (le_of_lt hd) 3)

end M407W

namespace M407W

lemma remPower_factor (k : ℕ) (s a b t : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (hab : a < b) :
    remPower k s a b t =
      ((s*(1+t) - s*(1+a))^2 * (s*(1+t) - s*(1+b))^2) *
        Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+t)) := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hAB : s*(1+a) ≠ s*(1+b) := by
    intro h
    have : s*(b-a) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hsne h1
    · linarith
  have hABlt : s*(1+a) < s*(1+b) := by
    have : (0:ℝ) < s*(b-a) := mul_pos hs (by linarith)
    nlinarith
  simp only [remPower]
  rw [cubicAt_eq_Pz k s a b t hsne hab]
  rw [Rz_factor k (s*(1+a)) (s*(1+b)) (s*(1+t)) hk hAB]

lemma Hpoly_nonneg (k : ℕ) (A B z : ℝ) (_hk : 4 ≤ k) (hA : 0 ≤ A) (hAB : A < B) (hz : 0 ≤ z) :
    0 ≤ Hpoly k A B z := by
  unfold Hpoly
  apply add_nonneg
  · exact pow_nonneg hz _
  · apply Finset.sum_nonneg
    intro j hj
    rw [Finset.mem_Ico] at hj
    apply mul_nonneg (lz_nonneg hA hAB (by omega))
    exact pow_nonneg hz _

lemma remPower_nonneg (k : ℕ) (s a b t : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b)
    (ht : -1 ≤ t) :
    0 ≤ remPower k s a b t := by
  rw [remPower_factor k s a b t hk hs hab]
  have hA : 0 ≤ s*(1+a) := mul_nonneg (le_of_lt hs) (by linarith)
  have hAB : s*(1+a) < s*(1+b) := by
    have : (0:ℝ) < s*(b-a) := mul_pos hs (by linarith)
    nlinarith
  have hz : 0 ≤ s*(1+t) := mul_nonneg (le_of_lt hs) (by linarith)
  have hsq : 0 ≤ (s*(1+t) - s*(1+a))^2 * (s*(1+t) - s*(1+b))^2 := by positivity
  exact mul_nonneg hsq (Hpoly_nonneg k (s*(1+a)) (s*(1+b)) (s*(1+t)) hk hA hAB hz)

end M407W

namespace M407W

lemma monotoneOn_pow_affine {B s : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (m : ℕ) :
    MonotoneOn (fun w : ℝ => (B + s * w)^m) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  apply pow_le_pow_left₀
  · nlinarith
  · nlinarith

lemma convexOn_pow_affine {B s : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (m : ℕ) :
    ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (B + s * w)^m) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [Set.mem_Ici] at hx hy
  have hX : 0 ≤ B + s * x := by nlinarith
  have hY : 0 ≤ B + s * y := by nlinarith
  simp only [smul_eq_mul]
  change (B + s * (a * x + b * y))^m ≤ a * (B + s * x)^m + b * (B + s * y)^m
  have hlin : B + s * (a * x + b * y) = a * (B + s * x) + b * (B + s * y) := by
    linear_combination (-B) * hab
  rw [hlin]
  exact (convexOn_pow (𝕜 := ℝ) m).2 hX hY ha hb hab

lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ (Set.Ici 0) (f i)) :
    ConvexOn ℝ (Set.Ici 0) (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  | insert a s ha ih =>
      have hfa : ConvexOn ℝ (Set.Ici 0) (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : ConvexOn ℝ (Set.Ici 0) (fun w => ∑ i ∈ s, f i w) := by
        apply ih
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hsum := hfa.add hfs
      have heq : (fun w => f a w + ∑ i ∈ s, f i w) =
          (fun w => ∑ i ∈ insert a s, f i w) := by
        ext w; rw [Finset.sum_insert ha]
      rw [← heq]
      exact hsum

lemma monotoneOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MonotoneOn (f i) (Set.Ici 0)) :
    MonotoneOn (fun w => ∑ i ∈ s, f i w) (Set.Ici 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x hx y hy hxy; simp
  | insert a s ha ih =>
      have hfa : MonotoneOn (f a) (Set.Ici 0) := hf a (Finset.mem_insert_self a s)
      have hfs : MonotoneOn (fun w => ∑ i ∈ s, f i w) (Set.Ici 0) := by
        apply ih
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hsum := hfa.add hfs
      have heq : (fun w => f a w + ∑ i ∈ s, f i w) =
          (fun w => ∑ i ∈ insert a s, f i w) := by
        ext w; rw [Finset.sum_insert ha]
      rw [← heq]
      exact hsum

lemma convexOn_const_mul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ConvexOn ℝ s f) : ConvexOn ℝ s (fun x => c * f x) := by
  simpa only [smul_eq_mul] using hf.smul hc

lemma monotoneOn_const_mul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : MonotoneOn f s) : MonotoneOn (fun x => c * f x) s := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (hf hx hy hxy) hc

lemma convexOn_mul_monotone {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x)
    (hfm : MonotoneOn f s) (hgm : MonotoneOn g s) :
    ConvexOn ℝ s (fun x => f x * g x) :=
  hf.mul hg hf0 hg0 (hfm.monovaryOn hgm)

lemma monotoneOn_mul_monotone {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : MonotoneOn f s) (hg : MonotoneOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    MonotoneOn (fun x => f x * g x) s :=
  hf.mul hg hf0 hg0

end M407W

namespace M407W

lemma Hvar_monotone (k : ℕ) (s a b : ℝ) (_hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    MonotoneOn (fun w : ℝ => Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w)) (Set.Ici 0) := by
  set A := s*(1+a)
  set B := s*(1+b)
  have hA : 0 ≤ A := by
    dsimp [A]; exact mul_nonneg (le_of_lt hs) (by linarith)
  have hAB : A < B := by
    dsimp [A, B]
    have : (0:ℝ) < s*(b-a) := mul_pos hs (by linarith)
    nlinarith
  have hB : 0 ≤ B := by linarith
  have hs0 : 0 ≤ s := le_of_lt hs
  unfold Hpoly
  have hterm1 : MonotoneOn (fun w : ℝ => (B + s*w)^(k-4)) (Set.Ici 0) :=
    monotoneOn_pow_affine hB hs0 (k-4)
  have hsum : MonotoneOn (fun w : ℝ => ∑ j ∈ Finset.Ico 4 k,
      lz j A B * (B + s*w)^(k-1-j)) (Set.Ici 0) := by
    apply monotoneOn_finset_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact monotoneOn_const_mul (lz_nonneg hA hAB (by omega))
      (monotoneOn_pow_affine hB hs0 (k-1-j))
  have htot := hterm1.add hsum
  convert htot using 1

lemma Hvar_convex (k : ℕ) (s a b : ℝ) (_hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w)) := by
  set A := s*(1+a)
  set B := s*(1+b)
  have hA : 0 ≤ A := by
    dsimp [A]; exact mul_nonneg (le_of_lt hs) (by linarith)
  have hAB : A < B := by
    dsimp [A, B]
    have : (0:ℝ) < s*(b-a) := mul_pos hs (by linarith)
    nlinarith
  have hB : 0 ≤ B := by linarith
  have hs0 : 0 ≤ s := le_of_lt hs
  unfold Hpoly
  have hterm1 : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (B + s*w)^(k-4)) :=
    convexOn_pow_affine hB hs0 (k-4)
  have hsum : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => ∑ j ∈ Finset.Ico 4 k,
      lz j A B * (B + s*w)^(k-1-j)) := by
    apply convexOn_finset_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact convexOn_const_mul (lz_nonneg hA hAB (by omega))
      (convexOn_pow_affine hB hs0 (k-1-j))
  have htot := hterm1.add hsum
  convert htot using 1

end M407W

namespace M407W

lemma Gv_monotone (s a b : ℝ) (hs : 0 < s) (hab : a < b) :
    MonotoneOn (fun w : ℝ => ((s*(b-a) + s*w)^2) * ((s*w)^2)) (Set.Ici 0) := by
  have hδ : 0 ≤ s*(b-a) := mul_nonneg (le_of_lt hs) (by linarith)
  have hs0 : 0 ≤ s := le_of_lt hs
  have hf1 : MonotoneOn (fun w : ℝ => (s*(b-a) + s*w)^2) (Set.Ici 0) :=
    monotoneOn_pow_affine hδ hs0 2
  have hf2 : MonotoneOn (fun w : ℝ => (s*w)^2) (Set.Ici 0) := by
    simpa using monotoneOn_pow_affine (B := (0:ℝ)) (s := s) (by norm_num) hs0 2
  have hf1n : ∀ w ∈ Set.Ici (0:ℝ), 0 ≤ (s*(b-a) + s*w)^2 := fun w hw => by positivity
  have hf2n : ∀ w ∈ Set.Ici (0:ℝ), 0 ≤ (s*w)^2 := fun w hw => by positivity
  exact monotoneOn_mul_monotone hf1 hf2 hf1n hf2n

lemma Gv_convex (s a b : ℝ) (hs : 0 < s) (hab : a < b) :
    ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => ((s*(b-a) + s*w)^2) * ((s*w)^2)) := by
  have hδ : 0 ≤ s*(b-a) := mul_nonneg (le_of_lt hs) (by linarith)
  have hs0 : 0 ≤ s := le_of_lt hs
  have hf1 : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (s*(b-a) + s*w)^2) :=
    convexOn_pow_affine hδ hs0 2
  have hf2 : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (s*w)^2) := by
    simpa using convexOn_pow_affine (B := (0:ℝ)) (s := s) (by norm_num) hs0 2
  have hf1n : ∀ w ∈ Set.Ici (0:ℝ), 0 ≤ (s*(b-a) + s*w)^2 := fun w hw => by positivity
  have hf2n : ∀ w ∈ Set.Ici (0:ℝ), 0 ≤ (s*w)^2 := fun w hw => by positivity
  have hf1m : MonotoneOn (fun w : ℝ => (s*(b-a) + s*w)^2) (Set.Ici 0) :=
    monotoneOn_pow_affine hδ hs0 2
  have hf2m : MonotoneOn (fun w : ℝ => (s*w)^2) (Set.Ici 0) := by
    simpa using monotoneOn_pow_affine (B := (0:ℝ)) (s := s) (by norm_num) hs0 2
  exact convexOn_mul_monotone hf1 hf2 hf1n hf2n hf1m hf2m

end M407W

namespace M407W

lemma remPower_shift (k : ℕ) (s a b w : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (hab : a < b) :
    remPower k s a b (b+w) =
      (((s*(b-a) + s*w)^2) * ((s*w)^2)) *
        Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w) := by
  rw [remPower_factor k s a b (b+w) hk hs hab]
  have h1 : s*(1+(b+w)) - s*(1+a) = s*(b-a) + s*w := by ring
  have h2 : s*(1+(b+w)) - s*(1+b) = s*w := by ring
  have h3 : s*(1+(b+w)) = s*(1+b) + s*w := by ring
  rw [h1, h2, h3]

lemma R_b_monotone (k : ℕ) (s a b : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    MonotoneOn (fun w : ℝ => remPower k s a b (b+w)) (Set.Ici 0) := by
  have hG : MonotoneOn (fun w : ℝ => ((s*(b-a) + s*w)^2) * ((s*w)^2)) (Set.Ici 0) :=
    Gv_monotone s a b hs hab
  have hH : MonotoneOn (fun w : ℝ => Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w)) (Set.Ici 0) :=
    Hvar_monotone k s a b hk hs ha hab
  have hGn : ∀ w ∈ Set.Ici (0:ℝ), 0 ≤ ((s*(b-a) + s*w)^2) * ((s*w)^2) := fun w hw => by positivity
  have hHn : ∀ w ∈ Set.Ici (0:ℝ),
      0 ≤ Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w) := by
    intro w hw
    apply Hpoly_nonneg k (s*(1+a)) (s*(1+b)) (s*(1+b)+s*w) hk
    · exact mul_nonneg (le_of_lt hs) (by linarith)
    · have : (0:ℝ) < s*(b-a) := mul_pos hs (by linarith)
      nlinarith
    · rw [Set.mem_Ici] at hw
      have : (0:ℝ) ≤ s*(1+b) := mul_nonneg (le_of_lt hs) (by linarith)
      have : (0:ℝ) ≤ s*w := mul_nonneg (le_of_lt hs) hw
      linarith
  have hprod := monotoneOn_mul_monotone hG hH hGn hHn
  convert hprod using 1
  ext w
  rw [remPower_shift k s a b w hk hs hab]

lemma R_b_convex (k : ℕ) (s a b : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => remPower k s a b (b+w)) := by
  have hG : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => ((s*(b-a) + s*w)^2) * ((s*w)^2)) :=
    Gv_convex s a b hs hab
  have hH : ConvexOn ℝ (Set.Ici 0)
      (fun w : ℝ => Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w)) :=
    Hvar_convex k s a b hk hs ha hab
  have hGm : MonotoneOn (fun w : ℝ => ((s*(b-a) + s*w)^2) * ((s*w)^2)) (Set.Ici 0) :=
    Gv_monotone s a b hs hab
  have hHm : MonotoneOn (fun w : ℝ => Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w)) (Set.Ici 0) :=
    Hvar_monotone k s a b hk hs ha hab
  have hGn : ∀ w ∈ Set.Ici (0:ℝ), 0 ≤ ((s*(b-a) + s*w)^2) * ((s*w)^2) := fun w hw => by positivity
  have hHn : ∀ w ∈ Set.Ici (0:ℝ),
      0 ≤ Hpoly k (s*(1+a)) (s*(1+b)) (s*(1+b) + s*w) := by
    intro w hw
    apply Hpoly_nonneg k (s*(1+a)) (s*(1+b)) (s*(1+b)+s*w) hk
    · exact mul_nonneg (le_of_lt hs) (by linarith)
    · have : (0:ℝ) < s*(b-a) := mul_pos hs (by linarith)
      nlinarith
    · rw [Set.mem_Ici] at hw
      have : (0:ℝ) ≤ s*(1+b) := mul_nonneg (le_of_lt hs) (by linarith)
      have : (0:ℝ) ≤ s*w := mul_nonneg (le_of_lt hs) hw
      linarith
  have hprod := convexOn_mul_monotone hG hH hGn hHn hGm hHm
  convert hprod using 1
  ext w
  rw [remPower_shift k s a b w hk hs hab]

end M407W

namespace M407W

lemma R_monotone_Ici (k : ℕ) (s a b : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    MonotoneOn (fun u : ℝ => remPower k s a b u) (Set.Ici b) := by
  intro u hu v hv huv
  rw [Set.mem_Ici] at hu hv
  have hu0 : u - b ∈ Set.Ici (0:ℝ) := by rw [Set.mem_Ici]; linarith
  have hv0 : v - b ∈ Set.Ici (0:ℝ) := by rw [Set.mem_Ici]; linarith
  have h := R_b_monotone k s a b hk hs ha hab hu0 hv0 (by linarith)
  have h1 : b + (u - b) = u := by ring
  have h2 : b + (v - b) = v := by ring
  simpa [h1, h2] using h

lemma R_convex_Ici (k : ℕ) (s a b : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    ConvexOn ℝ (Set.Ici b) (fun u : ℝ => remPower k s a b u) := by
  refine ⟨convex_Ici b, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  rw [Set.mem_Ici] at hx hy
  have hx0 : x - b ∈ Set.Ici (0:ℝ) := by rw [Set.mem_Ici]; linarith
  have hy0 : y - b ∈ Set.Ici (0:ℝ) := by rw [Set.mem_Ici]; linarith
  have h := (R_b_convex k s a b hk hs ha hab).2 hx0 hy0 hα hβ hαβ
  simp only [smul_eq_mul] at h
  have harg : b + (α * (x - b) + β * (y - b)) = α * x + β * y := by
    linear_combination (-b) * hαβ
  have h1 : b + (x - b) = x := by ring
  have h2 : b + (y - b) = y := by ring
  simpa [harg, h1, h2] using h

lemma monotone_comp_max {F : ℝ → ℝ} {b : ℝ}
    (hm : MonotoneOn F (Set.Ici b)) :
    Monotone (fun t : ℝ => F (max t b)) := by
  intro x y hxy
  apply hm
  · exact le_max_right x b
  · exact le_max_right y b
  · exact max_le_max hxy le_rfl

lemma convexOn_comp_max {F : ℝ → ℝ} {b : ℝ}
    (hm : MonotoneOn F (Set.Ici b)) (hc : ConvexOn ℝ (Set.Ici b) F) :
    ConvexOn ℝ Set.univ (fun t : ℝ => F (max t b)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  simp only [smul_eq_mul]
  have hxmax : max x b ∈ Set.Ici b := Set.mem_Ici.mpr (le_max_right x b)
  have hymax : max y b ∈ Set.Ici b := Set.mem_Ici.mpr (le_max_right y b)
  have hx' : x ≤ max x b := le_max_left x b
  have hy' : y ≤ max y b := le_max_left y b
  have hxb : b ≤ max x b := le_max_right x b
  have hyb : b ≤ max y b := le_max_right y b
  have hbb : α * b + β * b = b := by rw [← add_mul, hαβ, one_mul]
  have hmaxle : max (α * x + β * y) b ≤ α * max x b + β * max y b := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left hx' hα, mul_le_mul_of_nonneg_left hy' hβ]
    · have h1 : α * b ≤ α * max x b := mul_le_mul_of_nonneg_left hxb hα
      have h2 : β * b ≤ β * max y b := mul_le_mul_of_nonneg_left hyb hβ
      linarith
  have hmem_ineq : b ≤ α * max x b + β * max y b := by
    have h1 : α * b ≤ α * max x b := mul_le_mul_of_nonneg_left hxb hα
    have h2 : β * b ≤ β * max y b := mul_le_mul_of_nonneg_left hyb hβ
    linarith
  have hmem : α * max x b + β * max y b ∈ Set.Ici b := Set.mem_Ici.mpr hmem_ineq
  have hmono : F (max (α * x + β * y) b) ≤ F (α * max x b + β * max y b) := by
    apply hm
    · exact Set.mem_Ici.mpr (le_max_right _ _)
    · exact hmem
    · exact hmaxle
  have hconv := hc.2 hxmax hymax hα hβ hαβ
  simp only [smul_eq_mul] at hconv
  exact hmono.trans hconv

end M407W

namespace M407W

private lemma convexOn_add' {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => f x + g x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith

private lemma monotoneOn_add' {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
    MonotoneOn (fun x => f x + g x) s := by
  intro x hx y hy hxy
  exact add_le_add (hf hx hy hxy) (hg hx hy hxy)

-- shifted truncated variable and its image
private lemma w_convex (b : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => max 0 (t - b)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  apply max_le
  · have h1 : 0 ≤ u * max 0 (x - b) := mul_nonneg hu (le_max_left _ _)
    have h2 : 0 ≤ v * max 0 (y - b) := mul_nonneg hv (le_max_left _ _)
    linarith
  · have hxle : x - b ≤ max 0 (x - b) := le_max_right _ _
    have hyle : y - b ≤ max 0 (y - b) := le_max_right _ _
    have hmulx := mul_le_mul_of_nonneg_left hxle hu
    have hmuly := mul_le_mul_of_nonneg_left hyle hv
    have hlin : u * x + v * y - b = u * (x - b) + v * (y - b) := by
      linear_combination b * huv
    linarith

private lemma w_monotone (b : ℝ) : Monotone (fun t : ℝ => max 0 (t - b)) := by
  intro x y hxy
  exact max_le_max (le_refl 0) (sub_le_sub_right hxy b)

private lemma w_image_univ (b : ℝ) :
    (fun t : ℝ => max 0 (t - b)) '' Set.univ = Set.Ici (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact le_max_left (0 : ℝ) (t - b)
  · intro hy
    refine ⟨b + y, trivial, ?_⟩
    change max 0 (b + y - b) = y
    have : b + y - b = y := by ring
    rw [this, max_eq_right hy]

private lemma convexOn_Hpoly_affine (k : ℕ) {A B s : ℝ}
    (_hk : 4 ≤ k) (hA : 0 ≤ A) (hAB : A < B) (hB : 0 ≤ B) (hs : 0 ≤ s) :
    ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => Hpoly k A B (B + s * w)) := by
  unfold Hpoly
  have hmain : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (B + s * w) ^ (k - 4)) :=
    convexOn_pow_affine hB hs (k - 4)
  have hsum : ConvexOn ℝ (Set.Ici 0)
      (fun w : ℝ => ∑ j ∈ Finset.Ico 4 k, lz j A B * (B + s * w) ^ (k - 1 - j)) := by
    apply convexOn_finset_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact convexOn_const_mul (lz_nonneg hA hAB (by omega))
      (convexOn_pow_affine hB hs (k - 1 - j))
  simpa using convexOn_add' hmain hsum

private lemma monotoneOn_Hpoly_affine (k : ℕ) {A B s : ℝ}
    (_hk : 4 ≤ k) (hA : 0 ≤ A) (hAB : A < B) (hB : 0 ≤ B) (hs : 0 ≤ s) :
    MonotoneOn (fun w : ℝ => Hpoly k A B (B + s * w)) (Set.Ici 0) := by
  unfold Hpoly
  have hmain : MonotoneOn (fun w : ℝ => (B + s * w) ^ (k - 4)) (Set.Ici 0) :=
    monotoneOn_pow_affine hB hs (k - 4)
  have hsum : MonotoneOn
      (fun w : ℝ => ∑ j ∈ Finset.Ico 4 k, lz j A B * (B + s * w) ^ (k - 1 - j))
      (Set.Ici 0) := by
    apply monotoneOn_finset_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact monotoneOn_const_mul (lz_nonneg hA hAB (by omega))
      (monotoneOn_pow_affine hB hs (k - 1 - j))
  exact monotoneOn_add' hmain hsum

private noncomputable def Pfun (k : ℕ) (s a b w : ℝ) : ℝ :=
  let A := s * (1 + a)
  let B := s * (1 + b)
  (B - A + s * w)^2 * (s * w)^2 * Hpoly k A B (B + s * w)

private lemma convexOn_Pfun (k : ℕ) {s a b : ℝ}
    (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => Pfun k s a b w) := by
  let A := s * (1 + a)
  let B := s * (1 + b)
  have hA : 0 ≤ A := mul_nonneg (le_of_lt hs) (by linarith)
  have hAB : A < B := by
    have : 0 < s * (b - a) := mul_pos hs (by linarith)
    dsimp [A, B]
    nlinarith
  have hB : 0 ≤ B := le_of_lt (lt_of_le_of_lt hA hAB)
  have hD : 0 ≤ B - A := le_of_lt (sub_pos.mpr hAB)
  have hs0 : 0 ≤ s := le_of_lt hs
  have hf1 : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (B - A + s * w)^2) :=
    convexOn_pow_affine hD hs0 2
  have hf1m : MonotoneOn (fun w : ℝ => (B - A + s * w)^2) (Set.Ici 0) :=
    monotoneOn_pow_affine hD hs0 2
  have hf1_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ (B - A + s * w)^2 := by
    intro w hw; exact sq_nonneg _
  have hf2 : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (s * w)^2) := by
    have h := convexOn_pow_affine (B := 0) (s := s) (by norm_num) hs0 2
    simpa using h
  have hf2m : MonotoneOn (fun w : ℝ => (s * w)^2) (Set.Ici 0) := by
    have h := monotoneOn_pow_affine (B := 0) (s := s) (by norm_num) hs0 2
    simpa using h
  have hf2_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ (s * w)^2 := by
    intro w hw; exact sq_nonneg _
  have hf3 : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => Hpoly k A B (B + s * w)) :=
    convexOn_Hpoly_affine k hk hA hAB hB hs0
  have hf3m : MonotoneOn (fun w : ℝ => Hpoly k A B (B + s * w)) (Set.Ici 0) :=
    monotoneOn_Hpoly_affine k hk hA hAB hB hs0
  have hf3_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ Hpoly k A B (B + s * w) := by
    intro w hw
    apply Hpoly_nonneg k A B (B + s * w) hk hA hAB
    have hw0 : 0 ≤ w := hw
    nlinarith [mul_nonneg hs0 hw0]
  have hf12 : ConvexOn ℝ (Set.Ici 0)
      (fun w : ℝ => (B - A + s * w)^2 * (s * w)^2) :=
    convexOn_mul_monotone hf1 hf2 hf1_0 hf2_0 hf1m hf2m
  have hf12m : MonotoneOn (fun w : ℝ => (B - A + s * w)^2 * (s * w)^2) (Set.Ici 0) :=
    monotoneOn_mul_monotone hf1m hf2m hf1_0 hf2_0
  have hf12_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ (B - A + s * w)^2 * (s * w)^2 := by
    intro w hw; exact mul_nonneg (hf1_0 w hw) (hf2_0 w hw)
  have h123 : ConvexOn ℝ (Set.Ici 0)
      (fun w : ℝ => (B - A + s * w)^2 * (s * w)^2 * Hpoly k A B (B + s * w)) :=
    convexOn_mul_monotone hf12 hf3 hf12_0 hf3_0 hf12m hf3m
  simpa [Pfun, A, B] using h123

private lemma monotoneOn_Pfun (k : ℕ) {s a b : ℝ}
    (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    MonotoneOn (fun w : ℝ => Pfun k s a b w) (Set.Ici 0) := by
  let A := s * (1 + a)
  let B := s * (1 + b)
  have hA : 0 ≤ A := mul_nonneg (le_of_lt hs) (by linarith)
  have hAB : A < B := by
    have : 0 < s * (b - a) := mul_pos hs (by linarith)
    dsimp [A, B]
    nlinarith
  have hB : 0 ≤ B := le_of_lt (lt_of_le_of_lt hA hAB)
  have hD : 0 ≤ B - A := le_of_lt (sub_pos.mpr hAB)
  have hs0 : 0 ≤ s := le_of_lt hs
  have hf1m : MonotoneOn (fun w : ℝ => (B - A + s * w)^2) (Set.Ici 0) :=
    monotoneOn_pow_affine hD hs0 2
  have hf1_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ (B - A + s * w)^2 := by
    intro w hw; exact sq_nonneg _
  have hf2m : MonotoneOn (fun w : ℝ => (s * w)^2) (Set.Ici 0) := by
    have h := monotoneOn_pow_affine (B := 0) (s := s) (by norm_num) hs0 2
    simpa using h
  have hf2_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ (s * w)^2 := by
    intro w hw; exact sq_nonneg _
  have hf3m : MonotoneOn (fun w : ℝ => Hpoly k A B (B + s * w)) (Set.Ici 0) :=
    monotoneOn_Hpoly_affine k hk hA hAB hB hs0
  have hf12m : MonotoneOn (fun w : ℝ => (B - A + s * w)^2 * (s * w)^2) (Set.Ici 0) :=
    monotoneOn_mul_monotone hf1m hf2m hf1_0 hf2_0
  have hf12_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ (B - A + s * w)^2 * (s * w)^2 := by
    intro w hw; exact mul_nonneg (hf1_0 w hw) (hf2_0 w hw)
  have hf3_0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ Hpoly k A B (B + s * w) := by
    intro w hw
    apply Hpoly_nonneg k A B (B + s * w) hk hA hAB
    have hw0 : 0 ≤ w := hw
    nlinarith [mul_nonneg hs0 hw0]
  have h123m : MonotoneOn
      (fun w : ℝ => (B - A + s * w)^2 * (s * w)^2 * Hpoly k A B (B + s * w))
      (Set.Ici 0) :=
    monotoneOn_mul_monotone hf12m hf3m hf12_0 hf3_0
  simpa [Pfun, A, B] using h123m

private lemma remPower_trunc_eq (k : ℕ) (s a b t : ℝ) (hk : 4 ≤ k) (hs : 0 < s) (hab : a < b) :
    remPower k s a b (max t b) =
      Pfun k s a b (max 0 (t - b)) := by
  let w := max 0 (t - b)
  have hmax : max t b = b + w := by
    dsimp [w]
    rcases le_total t b with htb | hbt
    · rw [max_eq_right htb, max_eq_left (sub_nonpos.mpr htb)]; ring
    · rw [max_eq_left hbt, max_eq_right (sub_nonneg.mpr hbt)]; ring
  let A := s * (1 + a)
  let B := s * (1 + b)
  rw [hmax, remPower_factor k s a b (b + w) hk hs hab]
  have hz1 : s * (1 + (b + w)) - s * (1 + a) = B - A + s * w := by
    dsimp [A, B]; ring
  have hz2 : s * (1 + (b + w)) - s * (1 + b) = s * w := by ring
  have hz3 : s * (1 + (b + w)) = B + s * w := by
    dsimp [B]; ring
  rw [hz1, hz2, hz3]
  simp [Pfun, w, A, B]

private lemma remPower_trunc_monotone (k : ℕ) {s a b : ℝ}
    (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    Monotone (fun t : ℝ => remPower k s a b (max t b)) := by
  have hPeq : (fun t : ℝ => remPower k s a b (max t b)) =
      Pfun k s a b ∘ (fun t : ℝ => max 0 (t - b)) := by
    funext t
    rw [remPower_trunc_eq k s a b t hk hs hab]
    rfl
  rw [hPeq]
  intro x y hxy
  exact monotoneOn_Pfun k hk hs ha hab
    (show 0 ≤ max 0 (x - b) from le_max_left _ _)
    (show 0 ≤ max 0 (y - b) from le_max_left _ _)
    (w_monotone b hxy)

private lemma remPower_trunc_convex (k : ℕ) {s a b : ℝ}
    (hk : 4 ≤ k) (hs : 0 < s) (ha : -1 ≤ a) (hab : a < b) :
    ConvexOn ℝ Set.univ (fun t : ℝ => remPower k s a b (max t b)) := by
  let w : ℝ → ℝ := fun t => max 0 (t - b)
  let P : ℝ → ℝ := fun u => Pfun k s a b u
  have hw : ConvexOn ℝ Set.univ w := w_convex b
  have hP : ConvexOn ℝ (Set.Ici 0) P := convexOn_Pfun k hk hs ha hab
  have hPm : MonotoneOn P (Set.Ici 0) := monotoneOn_Pfun k hk hs ha hab
  have himg : w '' Set.univ = Set.Ici (0 : ℝ) := w_image_univ b
  have hP' : ConvexOn ℝ (w '' Set.univ) P := by
    rw [himg]; exact hP
  have hPm' : MonotoneOn P (w '' Set.univ) := by
    rw [himg]; exact hPm
  have hcomp : ConvexOn ℝ Set.univ (P ∘ w) := hP'.comp hw hPm'
  have hfun : (P ∘ w) = fun t : ℝ => remPower k s a b (max t b) := by
    funext t
    simpa [Function.comp_apply, P, w] using (remPower_trunc_eq k s a b t hk hs hab).symm
  simpa [hfun] using hcomp

end M407W

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs
open Sphere.Tasks

private lemma expPot_deriv (s x : ℝ) : deriv (expPot s) x = s * Real.exp (s * x) := by
  unfold expPot
  have h1 : HasDerivAt (fun y : ℝ => s * y) s x := by
    simpa using (hasDerivAt_id x).const_mul s
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (s * y)) (Real.exp (s * x) * s) x :=
    (Real.hasDerivAt_exp (s * x)).comp x h1
  simpa [mul_comm] using h2.deriv

private lemma expPot_iteratedDeriv (n : ℕ) (s x : ℝ) :
    iteratedDeriv n (expPot s) x = s ^ n * Real.exp (s * x) := by
  unfold expPot
  exact congrFun (iteratedDeriv_exp_const_mul n s) x

private lemma cubicAt_coeff (f : ℝ → ℝ) (a b x : ℝ) :
    let d := b - a
    let c := (f b - f a - d * deriv f a) / d ^ 2
    let e := (deriv f b - deriv f a - 2 * d * c) / d ^ 2
    cubicAt f a b x =
      (f a - deriv f a * a + c * a ^ 2 - e * (a ^ 2 * b)) +
      (deriv f a - 2 * c * a + e * (a ^ 2 + 2 * (a * b))) * x +
      (c - e * (2 * a + b)) * x ^ 2 + e * x ^ 3 := by
  intro d c e
  unfold cubicAt
  dsimp only
  ring


private lemma hasDerivAt_expPot (s x : ℝ) :
    HasDerivAt (expPot s) (s * Real.exp (s * x)) x := by
  unfold expPot
  have h1 : HasDerivAt (fun y : ℝ => s * y) s x := by
    simpa using (hasDerivAt_id x).const_mul s
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (s * y)) (Real.exp (s * x) * s) x :=
    (Real.hasDerivAt_exp (s * x)).comp x h1
  simpa [mul_comm] using h2

private lemma cubicAt_hasDerivAt_formula (f : ℝ → ℝ) (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => cubicAt f a b y)
      (deriv f a + 2 * (x - a) *
        (((f b - f a - (b-a)*deriv f a)/(b-a)^2) +
          (((deriv f b - deriv f a - 2*(b-a)*((f b - f a - (b-a)*deriv f a)/(b-a)^2))/(b-a)^2) * (x-b))) +
       (x-a)^2 *
        (((deriv f b - deriv f a - 2*(b-a)*((f b - f a - (b-a)*deriv f a)/(b-a)^2))/(b-a)^2))) x := by
  unfold cubicAt
  dsimp only
  set d : ℝ := b - a with hd
  set c : ℝ := (f b - f a - d * deriv f a) / d ^ 2 with hc
  set e : ℝ := (deriv f b - deriv f a - 2 * d * c) / d ^ 2 with he
  have hx : HasDerivAt (fun y : ℝ => y - a) 1 x := by simpa using (hasDerivAt_id x).sub_const a
  have hxb : HasDerivAt (fun y : ℝ => y - b) 1 x := by simpa using (hasDerivAt_id x).sub_const b
  have hlin : HasDerivAt (fun y : ℝ => c + e * (y - b)) e x := by
    simpa using (hxb.const_mul e).const_add c
  have hsq : HasDerivAt (fun y : ℝ => (y - a)^2) (2 * (x - a)) x := by
    have hm := hx.pow 2
    convert hm using 1
    ring
  have hpoly : HasDerivAt (fun y : ℝ => (y - a)^2 * (c + e * (y - b)))
      (2 * (x - a) * (c + e * (x - b)) + (x - a)^2 * e) x :=
    hsq.mul hlin
  have hfirst : HasDerivAt (fun y : ℝ => f a + (y - a) * deriv f a)
      (deriv f a) x := by
    have hm := (hx.mul_const (deriv f a)).const_add (f a)
    simpa using hm
  have hsum := hfirst.add hpoly
  convert hsum using 1
  ring

private lemma cubicAt_value_left (f : ℝ → ℝ) (a b : ℝ) :
    cubicAt f a b a = f a := by
  unfold cubicAt
  ring

private lemma cubicAt_value_right (f : ℝ → ℝ) (a b : ℝ) (hab : a ≠ b) :
    cubicAt f a b b = f b := by
  unfold cubicAt
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hd]
  ring

private lemma cubicAt_deriv_left (f : ℝ → ℝ) (a b : ℝ) :
    deriv (fun y : ℝ => cubicAt f a b y) a = deriv f a := by
  rw [(cubicAt_hasDerivAt_formula f a b a).deriv]
  ring

private lemma cubicAt_deriv_right (f : ℝ → ℝ) (a b : ℝ) (hab : a ≠ b) :
    deriv (fun y : ℝ => cubicAt f a b y) b = deriv f b := by
  rw [(cubicAt_hasDerivAt_formula f a b b).deriv]
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hd]
  ring

private lemma quartic_hasDerivAt (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => (y - a)^2 * (y - b)^2)
      (2*(x-a)*(x-b)^2 + 2*(x-a)^2*(x-b)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - a)^2) (2 * (x - a)) x := by
    have hx : HasDerivAt (fun y : ℝ => y - a) 1 x := by simpa using (hasDerivAt_id x).sub_const a
    have hm := hx.pow 2
    convert hm using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => (y - b)^2) (2 * (x - b)) x := by
    have hx : HasDerivAt (fun y : ℝ => y - b) 1 x := by simpa using (hasDerivAt_id x).sub_const b
    have hm := hx.pow 2
    convert hm using 1
    ring
  have hm := h1.mul h2
  convert hm using 1
  ring

private lemma iteratedDeriv_four_poly4 (a0 a1 a2 a3 a4 x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ => a0 + a1*y + a2*y^2 + a3*y^3 + a4*y^4) x = 24*a4 := by
  have hfun : (fun y : ℝ => a0 + a1*y + a2*y^2 + a3*y^3 + a4*y^4) =
      fun y => ∑ i : Fin 5, (![a0, a1, a2, a3, a4] : Fin 5 → ℝ) i * y ^ (i : ℕ) := by
    funext y
    simp [Fin.sum_univ_five]
  rw [hfun, iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp [Fin.sum_univ_five]
    norm_num
    ring
  · intro i hi
    fun_prop

private lemma iteratedDeriv_four_exp_plus_poly4 (s den a0 a1 a2 a3 a4 x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ => den * expPot s y +
      (a0 + a1*y + a2*y^2 + a3*y^3 + a4*y^4)) x
      = den * (s^4 * Real.exp (s*x)) + 24*a4 := by
  have hfun : (fun y : ℝ => den * expPot s y +
      (a0 + a1*y + a2*y^2 + a3*y^3 + a4*y^4)) =
      (fun y : ℝ => den * expPot s y) +
      (fun y : ℝ => a0 + a1*y + a2*y^2 + a3*y^3 + a4*y^4) := by
    funext y; rfl
  rw [hfun, iteratedDeriv_add]
  · rw [iteratedDeriv_const_mul_field, expPot_iteratedDeriv,
        iteratedDeriv_four_poly4]
  · exact (contDiff_const.mul (by unfold expPot; fun_prop)).contDiffAt
  · fun_prop


private lemma iteratedDeriv_four_G (s a b t x : ℝ) :
    let den := (t - a)^2 * (t - b)^2
    let Et := expPot s t - cubicAt (expPot s) a b t
    iteratedDeriv 4 (fun y : ℝ =>
      den * (expPot s y - cubicAt (expPot s) a b y) - Et * ((y - a)^2 * (y - b)^2)) x
      = den * (s^4 * Real.exp (s*x)) - 24 * Et := by
  intro den Et
  let d := b - a
  let c := (expPot s b - expPot s a - d * deriv (expPot s) a) / d^2
  let e := (deriv (expPot s) b - deriv (expPot s) a - 2 * d * c) / d^2
  have hG : (fun y : ℝ =>
      den * (expPot s y - cubicAt (expPot s) a b y) - Et * ((y - a)^2 * (y - b)^2)) =
      fun y : ℝ => den * expPot s y +
        ((-den * (expPot s a - deriv (expPot s) a * a + c * a^2 - e * (a^2 * b))
            - Et * (a^2 * b^2)) +
         (-den * (deriv (expPot s) a - 2 * c * a + e * (a^2 + 2 * (a * b)))
            - Et * (-(2*a^2*b + 2*a*b^2))) * y +
         (-den * (c - e * (2 * a + b)) - Et * (a^2 + 4*a*b + b^2)) * y^2 +
         (-den * e - Et * (-(2*a + 2*b))) * y^3 +
         (-Et) * y^4) := by
    funext y
    rw [cubicAt_coeff]
    ring
  rw [hG, iteratedDeriv_four_exp_plus_poly4]
  ring



private lemma hasDerivAt_cubicAt_left (f : ℝ → ℝ) (a b : ℝ) :
    HasDerivAt (fun y : ℝ => cubicAt f a b y) (deriv f a) a := by
  have h := cubicAt_hasDerivAt_formula f a b a
  convert h using 1
  ring

private lemma hasDerivAt_cubicAt_right (f : ℝ → ℝ) (a b : ℝ) (hab : a ≠ b) :
    HasDerivAt (fun y : ℝ => cubicAt f a b y) (deriv f b) b := by
  have h := cubicAt_hasDerivAt_formula f a b b
  convert h using 1
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hd]
  ring

private noncomputable def herr (s a b t : ℝ) : ℝ → ℝ :=
  fun x => ((t - a)^2 * (t - b)^2) * (expPot s x - cubicAt (expPot s) a b x) -
    (expPot s t - cubicAt (expPot s) a b t) * ((x - a)^2 * (x - b)^2)

private lemma herr_at_a (s a b t : ℝ) : herr s a b t a = 0 := by
  unfold herr
  rw [cubicAt_value_left]
  ring

private lemma herr_at_b (s a b t : ℝ) (hab : a ≠ b) : herr s a b t b = 0 := by
  unfold herr
  rw [cubicAt_value_right (expPot s) a b hab]
  ring

private lemma herr_at_t (s a b t : ℝ) : herr s a b t t = 0 := by
  unfold herr
  ring

private lemma herr_hasDerivAt_at_a (s a b t : ℝ) :
    HasDerivAt (herr s a b t) 0 a := by
  unfold herr
  have hE : HasDerivAt (fun y : ℝ => expPot s y - cubicAt (expPot s) a b y) 0 a := by
    have h := (hasDerivAt_expPot s a).sub (hasDerivAt_cubicAt_left (expPot s) a b)
    convert h using 1
    rw [expPot_deriv]; ring
  have hQ : HasDerivAt (fun y : ℝ => (y - a)^2 * (y - b)^2) 0 a := by
    have h := quartic_hasDerivAt a b a
    convert h using 1
    ring
  have h1 := hE.const_mul ((t - a)^2 * (t - b)^2)
  have h2 := hQ.const_mul (expPot s t - cubicAt (expPot s) a b t)
  have h3 := h1.sub h2
  convert h3 using 1
  ring

private lemma herr_hasDerivAt_at_b (s a b t : ℝ) (hab : a ≠ b) :
    HasDerivAt (herr s a b t) 0 b := by
  unfold herr
  have hE : HasDerivAt (fun y : ℝ => expPot s y - cubicAt (expPot s) a b y) 0 b := by
    have h := (hasDerivAt_expPot s b).sub (hasDerivAt_cubicAt_right (expPot s) a b hab)
    convert h using 1
    rw [expPot_deriv]; ring
  have hQ : HasDerivAt (fun y : ℝ => (y - a)^2 * (y - b)^2) 0 b := by
    have h := quartic_hasDerivAt a b b
    convert h using 1
    ring
  have h1 := hE.const_mul ((t - a)^2 * (t - b)^2)
  have h2 := hQ.const_mul (expPot s t - cubicAt (expPot s) a b t)
  have h3 := h1.sub h2
  convert h3 using 1
  ring

private lemma herr_contDiff (s a b t : ℝ) : ContDiff ℝ ⊤ (herr s a b t) := by
  unfold herr cubicAt expPot
  fun_prop

private lemma herr_iteratedDeriv_four (s a b t x : ℝ) :
    iteratedDeriv 4 (herr s a b t) x =
      ((t - a)^2 * (t - b)^2) * (s^4 * Real.exp (s*x)) -
        24 * (expPot s t - cubicAt (expPot s) a b t) := by
  unfold herr
  exact iteratedDeriv_four_G s a b t x


private lemma herr_contDiff4 (s a b t : ℝ) : ContDiff ℝ 4 (herr s a b t) := by
  unfold herr cubicAt expPot
  fun_prop

private lemma exists_iteratedDeriv_three_zero_of_four_zeros
    {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h)
    {p q r s : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hp : h p = 0) (hq : h q = 0) (hr : h r = 0) (hs : h s = 0) :
    ∃ ξ, iteratedDeriv 3 h ξ = 0 := by
  have hcont : Continuous h := hh.continuous
  obtain ⟨aa, ⟨hpaa, haaq⟩, haa⟩ := exists_deriv_eq_zero hpq hcont.continuousOn (by rw [hp, hq])
  obtain ⟨bb, ⟨hqbb, hbbr⟩, hbb⟩ := exists_deriv_eq_zero hqr hcont.continuousOn (by rw [hq, hr])
  obtain ⟨cc, ⟨hrcc, hccs⟩, hcc⟩ := exists_deriv_eq_zero hrs hcont.continuousOn (by rw [hr, hs])
  have hd1 : ContDiff ℝ 2 (deriv h) := hh.deriv'
  have hcont1 : Continuous (deriv h) := hd1.continuous
  have hd2 : ContDiff ℝ 1 (deriv (deriv h)) := hd1.deriv'
  have hcont2 : Continuous (deriv^[2] h) := by
    have : (deriv^[2] h) = deriv (deriv h) := by
      simp [Function.iterate_succ, Function.comp_apply]
    rw [this]
    exact hd2.continuous
  have hab : aa < bb := lt_trans haaq hqbb
  obtain ⟨u, ⟨haau, hubb⟩, hu⟩ := exists_deriv_eq_zero hab hcont1.continuousOn
    (by rw [haa, hbb])
  have hbc : bb < cc := lt_trans hbbr hrcc
  obtain ⟨v, ⟨hbbv, hvcc⟩, hv⟩ := exists_deriv_eq_zero hbc hcont1.continuousOn
    (by rw [hbb, hcc])
  have huv : u < v := lt_trans hubb hbbv
  have hu2 : (deriv^[2] h) u = 0 := by
    simpa [Function.iterate_succ, Function.comp_apply] using hu
  have hv2 : (deriv^[2] h) v = 0 := by
    simpa [Function.iterate_succ, Function.comp_apply] using hv
  obtain ⟨ξ, hξmem, hξ⟩ := exists_deriv_eq_zero huv hcont2.continuousOn
    (by rw [hu2, hv2])
  refine ⟨ξ, ?_⟩
  rw [iteratedDeriv_eq_iterate]
  simpa [Function.iterate_succ, Function.comp_apply] using hξ

private lemma exists_iteratedDeriv_four_zero_of_deriv_zeros
    {G : ℝ → ℝ} (hG : ContDiff ℝ 4 G)
    {p q r s : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hp : deriv G p = 0) (hq : deriv G q = 0) (hr : deriv G r = 0) (hs : deriv G s = 0) :
    ∃ ξ, iteratedDeriv 4 G ξ = 0 := by
  have hG' : ContDiff ℝ 3 (deriv G) := hG.deriv'
  obtain ⟨ξ, hξ⟩ := exists_iteratedDeriv_three_zero_of_four_zeros hG' hpq hqr hrs hp hq hr hs
  refine ⟨ξ, ?_⟩
  rw [iteratedDeriv_succ']
  exact hξ

private theorem cubicAt_expPot_lt (s a b t : ℝ) (hs : 0 < s) (hab : a < b)
    (hta : t ≠ a) (htb : t ≠ b) :
    cubicAt (expPot s) a b t < expPot s t := by
  have hab' : a ≠ b := ne_of_lt hab
  let G := herr s a b t
  have hGcont : ContDiff ℝ 4 G := herr_contDiff4 s a b t
  have hGa : G a = 0 := herr_at_a s a b t
  have hGb : G b = 0 := herr_at_b s a b t hab'
  have hGt : G t = 0 := herr_at_t s a b t
  have hGda : deriv G a = 0 := (herr_hasDerivAt_at_a s a b t).deriv
  have hGdb : deriv G b = 0 := (herr_hasDerivAt_at_b s a b t hab').deriv
  have rolle : ∀ {x y : ℝ}, x < y → G x = 0 → G y = 0 →
      ∃ z, x < z ∧ z < y ∧ deriv G z = 0 := by
    intro x y hxy hx hy
    obtain ⟨z, hz, hzd⟩ := exists_deriv_eq_zero hxy hGcont.continuous.continuousOn
      (by rw [hx, hy])
    exact ⟨z, hz.1, hz.2, hzd⟩
  have hzero : ∃ ξ, iteratedDeriv 4 G ξ = 0 := by
    by_cases hta_lt : t < a
    · obtain ⟨u, htu, hua, hdu⟩ := rolle hta_lt hGt hGa
      obtain ⟨v, hav, hvb, hdv⟩ := rolle hab hGa hGb
      exact exists_iteratedDeriv_four_zero_of_deriv_zeros hGcont
        hua hav hvb hdu hGda hdv hGdb
    · have hat : a < t := lt_of_le_of_ne (le_of_not_gt hta_lt) (Ne.symm hta)
      by_cases htb_lt : t < b
      · obtain ⟨u, hau, hut, hdu⟩ := rolle hat hGa hGt
        obtain ⟨v, htv, hvb, hdv⟩ := rolle htb_lt hGt hGb
        exact exists_iteratedDeriv_four_zero_of_deriv_zeros hGcont
          hau (lt_trans hut htv) hvb hGda hdu hdv hGdb
      · have hbt : b < t := lt_of_le_of_ne (le_of_not_gt htb_lt) (Ne.symm htb)
        obtain ⟨u, hau, hub, hdu⟩ := rolle hab hGa hGb
        obtain ⟨v, hbv, hvt, hdv⟩ := rolle hbt hGb hGt
        exact exists_iteratedDeriv_four_zero_of_deriv_zeros hGcont
          hau hub hbv hGda hdu hGdb hdv
  obtain ⟨ξ, hξ⟩ := hzero
  have hform := herr_iteratedDeriv_four s a b t ξ
  have hξ' : iteratedDeriv 4 (herr s a b t) ξ = 0 := by simpa [G] using hξ
  rw [hform] at hξ'
  have hden_pos : 0 < (t - a)^2 * (t - b)^2 := by
    have h1 : 0 < (t - a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hta)
    have h2 : 0 < (t - b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htb)
    exact mul_pos h1 h2
  have hexp_pos : 0 < s^4 * Real.exp (s * ξ) := by
    have hs4 : 0 < s^4 := pow_pos hs 4
    exact mul_pos hs4 (Real.exp_pos _)
  have hprod_pos : 0 < ((t - a)^2 * (t - b)^2) * (s^4 * Real.exp (s * ξ)) :=
    mul_pos hden_pos hexp_pos
  have hEt : 0 < expPot s t - cubicAt (expPot s) a b t := by
    nlinarith
  linarith

end Sphere.Proofs

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM407 : M407 := by
  intro k s a b hk hs ha hab
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact M407W.remPower_nonneg k s a b t hk hs ha hab ht
  · exact M407W.remPower_trunc_monotone k hk hs ha hab
  · exact M407W.remPower_trunc_convex k hk hs ha hab
  · intro t hta htb
    exact cubicAt_expPot_lt s a b t hs hab hta htb

end Sphere.Proofs
