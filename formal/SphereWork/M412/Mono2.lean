import SphereWork.M412.Mono

noncomputable section
open scoped BigOperators
open Finset

namespace Sphere.Work.M412

def K (n i j : ℕ) : ℕ := Nat.choose i j * (Lbin n / Nat.choose n j)

lemma bern_bracket (n a : ℕ) (hn4 : 4 ≤ n) (hn16 : n ≤ 16) (ha : a < n+1) (u : ℝ) :
    (∑ c ∈ Finset.range (n+1),
      (K n c a : ℝ) * (Nat.choose n c : ℝ) * u^c * (1-u)^(n-c)) =
      (Lbin n : ℝ) * u^a := by
  have hsplit := Finset.sum_range_add
    (fun c => (K n c a : ℝ) * (Nat.choose n c : ℝ) * u^c * (1-u)^(n-c))
    a (n+1-a)
  rw [show a + (n+1-a) = n+1 by omega] at hsplit
  rw [hsplit]
  have hzero : (∑ c ∈ Finset.range a,
      (K n c a : ℝ) * (Nat.choose n c : ℝ) * u^c * (1-u)^(n-c)) = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hlt : c < a := Finset.mem_range.mp hc
    unfold K
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hzero, zero_add]
  have hterm : ∀ k ∈ Finset.range (n+1-a),
      (K n (a+k) a : ℝ) * (Nat.choose n (a+k) : ℝ) * u^(a+k) * (1-u)^(n-(a+k)) =
      (Lbin n : ℝ) * ((Nat.choose (n-a) k : ℝ) * u^(a+k) * (1-u)^((n-a)-k)) := by
    intro k hk
    have hk' : k < n+1-a := Finset.mem_range.mp hk
    have hjk : a + k ≤ n := by omega
    have hc := bern_coeff_identity n a k hn4 hn16 hjk
    have hK : (K n (a+k) a : ℝ) =
        ((Nat.choose (a+k) a * (Lbin n / Nat.choose n a) : ℕ) : ℝ) := rfl
    rw [hK]
    have hexp : n - (a+k) = (n-a) - k := by omega
    rw [hexp]
    -- hc has LHS with C(n,a+k)? our K uses q; same as hc lhs
    rw [hc]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  have hfactor : (∑ k ∈ Finset.range (n+1-a),
      (Nat.choose (n-a) k : ℝ) * u^(a+k) * (1-u)^((n-a)-k)) =
      u^a * ∑ k ∈ Finset.range (n+1-a),
        (Nat.choose (n-a) k : ℝ) * u^k * (1-u)^((n-a)-k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pow_add]
    ring
  rw [hfactor]
  have hadd := add_pow (u : ℝ) (1-u) (n-a)
  have hre : u + (1-u) = 1 := by ring
  rw [hre, one_pow] at hadd
  have hrange : n - a + 1 = n + 1 - a := by omega
  rw [hrange] at hadd
  have hsum : (∑ k ∈ Finset.range (n+1-a),
      (Nat.choose (n-a) k : ℝ) * u^k * (1-u)^((n-a)-k)) = 1 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hadd.symm
  rw [hsum, mul_one]

def evalMono2Z (n : ℕ) (C : List (List Int)) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
    ((C.getD i []).getD j 0 : ℝ) * u^i * v^j

def bern2Z (n : ℕ) (C : List (List Int)) : List (List Int) :=
  transposeZ ((transposeZ (C.map (bern1Z n))).map (bern1Z n))

lemma square_map_bern1Z {n : ℕ} {C : List (List Int)} (hC : Square n C) :
    Square n (C.map (bern1Z n)) := by
  constructor
  · simp [hC.1]
  · intro i hi
    have hiC : i < C.length := by rw [hC.1]; exact hi
    rw [getD_map_list C (bern1Z n) hiC]
    simp [bern1Z, hC.2 i hi]

lemma square_bern2Z {n : ℕ} {C : List (List Int)} (hC : Square n C) :
    Square n (bern2Z n C) := by
  unfold bern2Z
  exact square_transposeZ (square_map_bern1Z (square_transposeZ (square_map_bern1Z hC)))

lemma bern1Z_getD_K (n : ℕ) (c : List Int) {i : ℕ} (hi : i < n+1) :
    (bern1Z n c).getD i 0 =
      ∑ j ∈ Finset.range (i+1), c.getD j 0 * ((K n i j : ℕ) : Int) := by
  rw [bern1Z_getD n c hi]
  rfl

lemma bern2Z_getD (n : ℕ) {C : List (List Int)} (hC : Square n C) {c b : ℕ}
    (hc : c < n+1) (hb : b < n+1) :
    ((bern2Z n C).getD c []).getD b 0 =
      ∑ a ∈ Finset.range (c+1), ∑ j ∈ Finset.range (b+1),
        (C.getD a []).getD j 0 *
          ((K n c a : ℕ) : Int) * ((K n b j : ℕ) : Int) := by
  let B1 : List (List Int) := C.map (bern1Z n)
  let B2 : List (List Int) := (transposeZ B1).map (bern1Z n)
  have hB1sq : Square n B1 := square_map_bern1Z hC
  have hB1Tsq : Square n (transposeZ B1) := square_transposeZ hB1sq
  have hB2sq : Square n B2 := square_map_bern1Z hB1Tsq
  have hdef : bern2Z n C = transposeZ B2 := rfl
  rw [hdef]
  have htr := transposeZ_getD B2 hB2sq.1 hB2sq.2 (by omega : 0 < n+1) hb hc
  -- htr: ((transposeZ B2).getD c []).getD b 0 = (B2.getD b []).getD c 0
  rw [htr]
  have hbB2 : b < B2.length := by rw [hB2sq.1]; exact hb
  have hrowB2 : B2.getD b [] = bern1Z n ((transposeZ B1).getD b []) := by
    simp only [B2]
    rw [getD_map_list (transposeZ B1) (bern1Z n) (by rw [hB1Tsq.1]; exact hb)]
  rw [hrowB2, bern1Z_getD_K n _ hc]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a < n+1 := by
    have := Finset.mem_range.mp ha; omega
  have hrowB1 : ((transposeZ B1).getD b []).getD a 0 = (B1.getD a []).getD b 0 := by
    exact transposeZ_getD B1 hB1sq.1 hB1sq.2 (by omega : 0 < n+1) ha' hb
  rw [hrowB1]
  have haB1 : a < B1.length := by rw [hB1sq.1]; exact ha'
  have hrowC : B1.getD a [] = bern1Z n (C.getD a []) := by
    simp only [B1]
    rw [getD_map_list C (bern1Z n) (by rw [hC.1]; exact ha')]
  rw [hrowC, bern1Z_getD_K n _ hb]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  ring

lemma K_eq_zero_of_lt (n : ℕ) {c a : ℕ} (hca : c < a) : K n c a = 0 := by
  unfold K
  rw [Nat.choose_eq_zero_of_lt hca]
  simp

lemma sum4_comm (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ c ∈ s, ∑ b ∈ s, ∑ a ∈ s, ∑ j ∈ s, f c b a j) =
      ∑ a ∈ s, ∑ j ∈ s, ∑ c ∈ s, ∑ b ∈ s, f c b a j := by
  calc
    (∑ c ∈ s, ∑ b ∈ s, ∑ a ∈ s, ∑ j ∈ s, f c b a j)
      = ∑ c ∈ s, ∑ a ∈ s, ∑ b ∈ s, ∑ j ∈ s, f c b a j := by
          refine Finset.sum_congr rfl fun c hc => ?_
          exact Finset.sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ s, ∑ b ∈ s, ∑ j ∈ s, f c b a j := Finset.sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ s, ∑ j ∈ s, ∑ b ∈ s, f c b a j := by
          refine Finset.sum_congr rfl fun a ha => ?_
          refine Finset.sum_congr rfl fun c hc => ?_
          exact Finset.sum_comm
    _ = ∑ a ∈ s, ∑ j ∈ s, ∑ c ∈ s, ∑ b ∈ s, f c b a j := by
          refine Finset.sum_congr rfl fun a ha => ?_
          exact Finset.sum_comm

lemma bernEval2_bern2Z (n : ℕ) (hn4 : 4 ≤ n) (hn16 : n ≤ 16)
    {C : List (List Int)} (hC : Square n C) (u v : ℝ) :
    bernEval2 n (castMat (bern2Z n C)) u v =
      (Lbin n : ℝ) * (Lbin n : ℝ) * evalMono2Z n C u v := by
  have hBsq : Square n (bern2Z n C) := square_bern2Z hC
  rw [bernEval2_castMat_eq n hBsq]
  unfold evalMono2Z
  let s : Finset ℕ := Finset.range (n+1)
  have hL : (∑ c ∈ s, ∑ b ∈ s,
      (((bern2Z n C).getD c []).getD b 0 : ℝ) *
        (Nat.choose n c : ℝ) * (Nat.choose n b : ℝ) *
        u^c * (1-u)^(n-c) * v^b * (1-v)^(n-b)) =
      ∑ a ∈ s, ∑ j ∈ s,
        (C.getD a []).getD j 0 *
        (Lbin n : ℝ) * u^a * (Lbin n : ℝ) * v^j := by
    have hstep1 : (∑ c ∈ s, ∑ b ∈ s,
        (((bern2Z n C).getD c []).getD b 0 : ℝ) *
          (Nat.choose n c : ℝ) * (Nat.choose n b : ℝ) *
          u^c * (1-u)^(n-c) * v^b * (1-v)^(n-b)) =
        ∑ c ∈ s, ∑ b ∈ s, ∑ a ∈ s, ∑ j ∈ s,
          ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ) *
            (Nat.choose n c : ℝ) * (Nat.choose n b : ℝ) *
            u^c * (1-u)^(n-c) * v^b * (1-v)^(n-b) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      refine Finset.sum_congr rfl fun b hb => ?_
      have hc' := Finset.mem_range.mp hc
      have hb' := Finset.mem_range.mp hb
      rw [show (((bern2Z n C).getD c []).getD b 0 : ℝ) =
          ∑ a ∈ Finset.range (c+1), ∑ j ∈ Finset.range (b+1),
            ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ) by
        rw [bern2Z_getD n hC hc' hb']; push_cast; rfl]
      -- extend sums from c+1 / b+1 to n+1
      have hext_a : (∑ a ∈ Finset.range (c+1), ∑ j ∈ Finset.range (b+1),
          ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ)) =
          ∑ a ∈ s, ∑ j ∈ Finset.range (b+1),
          ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ) := by
        refine Finset.sum_subset ?_ ?_
        · intro x hx; simp only [s, Finset.mem_range] at hx ⊢; omega
        · intro x hx hxnot
          have hxgt : c < x := by
            simp only [s, Finset.mem_range] at hx
            simp only [Finset.mem_range] at hxnot
            omega
          rw [K_eq_zero_of_lt n hxgt]
          simp
      rw [hext_a]
      have hext_b : (∑ a ∈ s, ∑ j ∈ Finset.range (b+1),
          ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ)) =
          ∑ a ∈ s, ∑ j ∈ s,
          ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        refine Finset.sum_subset ?_ ?_
        · intro x hx; simp only [s, Finset.mem_range] at hx ⊢; omega
        · intro x hx hxnot
          have hxgt : b < x := by
            simp only [s, Finset.mem_range] at hx
            simp only [Finset.mem_range] at hxnot
            omega
          rw [K_eq_zero_of_lt n hxgt]
          simp
      rw [hext_b]
      simp only [Finset.sum_mul]
    rw [hstep1, sum4_comm s]
    refine Finset.sum_congr rfl fun a ha => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    -- factor the inner double sum
    have hfac : (∑ c ∈ s, ∑ b ∈ s,
        ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ) *
          (Nat.choose n c : ℝ) * (Nat.choose n b : ℝ) *
          u^c * (1-u)^(n-c) * v^b * (1-v)^(n-b)) =
        ((C.getD a []).getD j 0 : ℝ) *
          (∑ c ∈ s, (K n c a : ℝ) * (Nat.choose n c : ℝ) * u^c * (1-u)^(n-c)) *
          (∑ b ∈ s, (K n b j : ℝ) * (Nat.choose n b : ℝ) * v^b * (1-v)^(n-b)) := by
      have hR1 : ((C.getD a []).getD j 0 : ℝ) *
          (∑ c ∈ s, (K n c a : ℝ) * (Nat.choose n c : ℝ) * u^c * (1-u)^(n-c)) *
          (∑ b ∈ s, (K n b j : ℝ) * (Nat.choose n b : ℝ) * v^b * (1-v)^(n-b)) =
          ∑ b ∈ s, ∑ c ∈ s,
            ((C.getD a []).getD j 0 : ℝ) * (K n c a : ℝ) * (K n b j : ℝ) *
              (Nat.choose n c : ℝ) * (Nat.choose n b : ℝ) *
              u^c * (1-u)^(n-c) * v^b * (1-v)^(n-b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        refine Finset.sum_congr rfl fun c hc => ?_
        ring
      rw [hR1]
      exact Finset.sum_comm
    rw [hfac, bern_bracket n a hn4 hn16 (Finset.mem_range.mp ha) u,
        bern_bracket n j hn4 hn16 (Finset.mem_range.mp hj) v]
    ring
  rw [hL]
  simp only [evalMono2Z, s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  ring

end Sphere.Work.M412