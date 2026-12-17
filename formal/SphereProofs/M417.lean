import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace M417Work

-- ===== basic 3x3 matrix vocabulary =====
def del3 (i j : Fin 3) : ℝ := if i = j then (1 : ℝ) else 0

def matIp3 (B C : Form3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, B i j * C j j * 0 + ∑ i : Fin 3, ∑ j : Fin 3, B i j * C i j

def matIp (B C : Form3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, B i j * C i j

def matTr (B : Form3) : ℝ := ∑ i : Fin 3, B i i

def matMul3 (B C : Form3) : Form3 := fun i j => ∑ k : Fin 3, B i k * C k j

def matSq3 (B : Form3) : Form3 := matMul3 B B

def M2 (X : Points 8) : Form3 := fun a b => ∑ i : Fin 8, X i a * X i b

def Smat (X : Points 8) : Form3 := fun a b => M2 X a b - (8/3 : ℝ) * del3 a b

def Sc (X : Points 8) (a : Fin 3) : ℝ := ∑ i : Fin 8, X i a

def SX (X : Points 8) : E := ∑ i : Fin 8, X i

lemma inner_coords (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_sq_coords (x : E) : ‖x‖^2 = ∑ a : Fin 3, (x a)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma matIp_comm (B C : Form3) : matIp B C = matIp C B := by
  unfold matIp
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma matIp_add_left (B C D : Form3) :
    matIp (fun i j => B i j + C i j) D = matIp B D + matIp C D := by
  unfold matIp
  simp only [add_mul, Finset.sum_add_distrib]

lemma matIp_smul_left (r : ℝ) (B D : Form3) :
    matIp (fun i j => r * B i j) D = r * matIp B D := by
  unfold matIp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma matIp_sub_left (B C D : Form3) :
    matIp (fun i j => B i j - C i j) D = matIp B D - matIp C D := by
  unfold matIp
  simp only [sub_mul, Finset.sum_sub_distrib]

lemma matIp_add_right (B C D : Form3) :
    matIp D (fun i j => B i j + C i j) = matIp D B + matIp D C := by
  rw [matIp_comm, matIp_add_left, matIp_comm D B, matIp_comm D C]

lemma matIp_smul_right (r : ℝ) (B D : Form3) :
    matIp D (fun i j => r * B i j) = r * matIp D B := by
  rw [matIp_comm, matIp_smul_left, matIp_comm B D]

lemma matIp_sub_right (B C D : Form3) :
    matIp D (fun i j => B i j - C i j) = matIp D B - matIp D C := by
  rw [matIp_comm, matIp_sub_left, matIp_comm B D, matIp_comm C D]

lemma del3_symm (i j : Fin 3) : del3 i j = del3 j i := by
  unfold del3; by_cases h : i = j <;> simp [h, eq_comm]

lemma matIp_del_del : matIp del3 del3 = 3 := by
  unfold matIp del3; simp only [Fin.sum_univ_three]; norm_num

lemma matTr_del : matTr del3 = 3 := by
  unfold matTr del3; simp only [Fin.sum_univ_three]; norm_num

lemma matIp_del (B : Form3) : matIp del3 B = matTr B := by
  unfold matIp matTr del3
  simp only [Fin.sum_univ_three]
  norm_num

lemma matTr_matIp (B : Form3) : matIp del3 B = matTr B := matIp_del B

-- spectral SOS for traceless symmetric 3x3 matrices
lemma traceless_op_norm_sq_le (S : Form3) (hS : tracelessSym S) (z : E) :
    3 * ‖qact S z‖^2 ≤ 2 * matIp S S * ‖z‖^2 := by
  obtain ⟨hsym, htr⟩ := hS
  have h00 : S 1 0 = S 0 1 := hsym 1 0
  have h20 : S 2 0 = S 0 2 := hsym 2 0
  have h21 : S 2 1 = S 1 2 := hsym 2 1
  have htr' : S 0 0 + S 1 1 + S 2 2 = 0 := by
    simpa [matTr, Fin.sum_univ_three] using htr
  have h22 : S 2 2 = -S 0 0 - S 1 1 := by linarith
  -- expand all sums
  rw [norm_sq_coords, norm_sq_coords]
  unfold qact matIp
  simp only [Fin.sum_univ_three]
  -- The goal now involves ofLp applications; simplify
  -- use a,b,d,e,f,x,y,w abbreviations via set
  set a := S 0 0
  set b := S 1 1
  set d := S 0 1
  set e := S 0 2
  set f := S 1 2
  set x := z.ofLp 0
  set y := z.ofLp 1
  set w := z.ofLp 2
  -- rewrite all occurrences
  have hS10 : S 1 0 = d := by rw [h00]
  have hS20 : S 2 0 = e := by rw [h20]
  have hS21 : S 2 1 = f := by rw [h21]
  have hS22 : S 2 2 = -a - b := by rw [h22]
  simp only [hS10, hS20, hS21, hS22]
  -- now prove polynomial SOS identity
  let p1 : ℝ := a*x + 2*b*x - d*y + e*w
  let p2 : ℝ := 2*a*y + b*y - d*x + f*w
  let p3 : ℝ := a*w - b*w - e*x + f*y
  let p4 : ℝ := 2*d*w - e*y - f*x
  let p5 : ℝ := e*y - f*x
  have hid : 2 * (a^2 + b^2 + (-a-b)^2 + (d^2 + d^2) + (e^2 + e^2) + (f^2 + f^2)) *
        (x^2 + y^2 + w^2) -
      3 * ((a*x + d*y + e*w)^2 + (d*x + b*y + f*w)^2 + (e*x + f*y + (-a-b)*w)^2)
      = p1^2 + p2^2 + p3^2 + p4^2 + 3 * p5^2 := by
    unfold p1 p2 p3 p4 p5
    ring
  have hnonneg : 0 ≤ p1^2 + p2^2 + p3^2 + p4^2 + 3 * p5^2 := by
    positivity
  nlinarith [hid, hnonneg]

lemma unit_norm_sq (x : E) : ∑ i : Fin 3, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma sum_unit_norm_sq (X : Points 8) (hU : UnitPoints X) :
    ∑ i : Fin 8, ‖X i‖^2 = 8 := by
  have h : ∀ i : Fin 8, ‖X i‖^2 = (1:ℝ) := by
    intro i; rw [hU i]; norm_num
  simp [h]

lemma M2_symm (X : Points 8) : ∀ a b, M2 X a b = M2 X b a := by
  intro a b
  unfold M2
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma M2_trace (X : Points 8) (hU : UnitPoints X) : matTr (M2 X) = 8 := by
  unfold matTr M2
  rw [Finset.sum_comm]
  calc ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a
      = ∑ i : Fin 8, ∑ a : Fin 3, (X i a)^2 := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ i : Fin 8, ‖X i‖^2 := by
        apply Finset.sum_congr rfl; intro i _; rw [unit_norm_sq]
    _ = 8 := sum_unit_norm_sq X hU

lemma Smat_symm (X : Points 8) : ∀ a b, Smat X a b = Smat X b a := by
  intro a b
  unfold Smat
  rw [M2_symm X a b, del3_symm a b]

lemma Smat_trace (X : Points 8) (hU : UnitPoints X) : matTr (Smat X) = 0 := by
  unfold matTr Smat
  have h : ∑ i : Fin 3, (M2 X i i - (8/3) * del3 i i) =
      (∑ i : Fin 3, M2 X i i) - (8/3) * (∑ i : Fin 3, del3 i i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [h]
  have hm : (∑ i : Fin 3, M2 X i i) = 8 := M2_trace X hU
  have hd : (∑ i : Fin 3, del3 i i) = 3 := by
    unfold del3; simp only [Fin.sum_univ_three]; norm_num
  rw [hm, hd]; norm_num

lemma frameError_eq_matIp_S (X : Points 8) :
    frameError X = matIp (Smat X) (Smat X) := by
  unfold frameError matIp Smat M2
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold del3
  by_cases h : a = b <;> simp [h] <;> ring

lemma SX_coord (X : Points 8) (a : Fin 3) : SX X a = Sc X a := by
  unfold SX Sc
  simp [WithLp.ofLp_sum, Finset.sum_apply]

lemma norm_SX_sq (X : Points 8) : ‖SX X‖^2 = ∑ a : Fin 3, (Sc X a)^2 := by
  rw [norm_sq_coords]
  apply Finset.sum_congr rfl; intro a _
  rw [SX_coord]

lemma inner_SX (X : Points 8) (b : E) : ⟪SX X, b⟫ = ∑ a : Fin 3, Sc X a * b a := by
  rw [inner_coords]
  apply Finset.sum_congr rfl; intro a _
  rw [SX_coord]

-- scalar inner product of X i and b
lemma inner_X_eq_sum (X : Points 8) (i : Fin 8) (b : E) :
    ⟪X i, b⟫ = ∑ a : Fin 3, X i a * b a := inner_coords (X i) b

lemma sum_inner_X (X : Points 8) (b : E) :
    ∑ i : Fin 8, ⟪X i, b⟫ = ⟪SX X, b⟫ := by
  rw [← sum_inner]
  rfl

-- quadratic form inner product expansion
lemma inner_qact_coords (A : Form3) (x : E) :
    ⟪x, qact A x⟫ = ∑ i : Fin 3, ∑ j : Fin 3, A i j * x i * x j := by
  unfold qact
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma qact_coord (A : Form3) (x : E) (i : Fin 3) :
    (qact A x) i = ∑ j : Fin 3, A i j * x j := rfl

lemma abs_inner_qact_le (S : Form3) (hS : tracelessSym S) (b : E) :
    |⟪b, qact S b⟫| ≤ Real.sqrt (2/3) * Real.sqrt (matIp S S) * ‖b‖^2 := by
  have h3 := traceless_op_norm_sq_le S hS b
  have hF : 0 ≤ matIp S S := by
    unfold matIp
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  set c : ℝ := Real.sqrt (2/3) * Real.sqrt (matIp S S) * ‖b‖^2
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hsq : (‖b‖ * ‖qact S b‖)^2 ≤ c^2 := by
    dsimp [c]
    rw [mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3),
        Real.sq_sqrt hF]
    nlinarith [h3]
  have hleft : 0 ≤ ‖b‖ * ‖qact S b‖ := by positivity
  have hle := (sq_le_sq.mp hsq)
  rw [abs_of_nonneg hleft, abs_of_nonneg hc] at hle
  exact (abs_real_inner_le_norm b (qact S b)).trans hle

lemma center_gram_lower_bound (X : Points 8) (hU : UnitPoints X) (b : E) :
    lambdaLow X * ‖b‖^2 ≤
      ∑ i : Fin 8, (⟪X i, b⟫ - ⟪SX X, b⟫ / 8)^2 := by
  have hSsym : tracelessSym (Smat X) := ⟨Smat_symm X, by
    rw [show (∑ i, Smat X i i) = matTr (Smat X) from rfl]
    exact Smat_trace X hU⟩
  have hSmat : matIp (Smat X) (Smat X) = frameError X :=
    (frameError_eq_matIp_S X).symm
  -- identity for the sum
  have hsum : ∑ i : Fin 8, (⟪X i, b⟫ - ⟪SX X, b⟫ / 8)^2 =
      ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * M2 X a d - (1/8) * (⟪SX X, b⟫)^2 := by
    have hexp : ∀ i : Fin 8, (⟪X i, b⟫ - ⟪SX X, b⟫ / 8)^2 =
        (∑ a : Fin 3, X i a * b a)^2 - (1/4) * ⟪SX X, b⟫ * (∑ a : Fin 3, X i a * b a)
          + (⟪SX X, b⟫)^2 / 64 := by
      intro i
      rw [inner_X_eq_sum]
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ i : Fin 8, (∑ a : Fin 3, X i a * b a)^2 =
        ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * M2 X a d := by
      have hterm : ∀ i : Fin 8, (∑ a : Fin 3, X i a * b a)^2 =
          ∑ a : Fin 3, ∑ d : Fin 3, X i a * b a * (X i d * b d) := by
        intro i
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
      simp_rw [hterm]
      calc ∑ i : Fin 8, ∑ a : Fin 3, ∑ d : Fin 3, X i a * b a * (X i d * b d)
          = ∑ a : Fin 3, ∑ i : Fin 8, ∑ d : Fin 3, X i a * b a * (X i d * b d) := by
            rw [Finset.sum_comm]
        _ = ∑ a : Fin 3, ∑ d : Fin 3, ∑ i : Fin 8, X i a * b a * (X i d * b d) := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]
        _ = ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * M2 X a d := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro d _
            unfold M2
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            ring
    have hsum2 : ∑ i : Fin 8, (1/4) * ⟪SX X, b⟫ * (∑ a : Fin 3, X i a * b a) =
        (1/4) * (⟪SX X, b⟫)^2 := by
      have hinner : (∑ i : Fin 8, (∑ a : Fin 3, X i a * b a)) = ⟪SX X, b⟫ := by
        have h1 : (∑ i : Fin 8, (∑ a : Fin 3, X i a * b a)) = ∑ i : Fin 8, ⟪X i, b⟫ := by
          apply Finset.sum_congr rfl; intro i _
          exact (inner_X_eq_sum X i b).symm
        rw [h1, sum_inner_X]
      rw [← Finset.mul_sum, hinner]
      ring
    have hsum3 : ∑ i : Fin 8, (⟪SX X, b⟫)^2 / 64 = (1/8) * (⟪SX X, b⟫)^2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    rw [hsum1, hsum2, hsum3]
    ring
  have hdel : ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * ((8/3 : ℝ) * del3 a d) =
      (8/3) * ‖b‖^2 := by
    rw [norm_sq_coords]
    have : ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * ((8/3 : ℝ) * del3 a d)
        = (8/3) * ∑ a : Fin 3, b a * b a := by
      simp only [Fin.sum_univ_three, del3]
      norm_num
      ring
    rw [this]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    ring
  have hq : ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * M2 X a d =
      ⟪b, qact (Smat X) b⟫ + (8/3) * ‖b‖^2 := by
    have hM : ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * M2 X a d =
        ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * Smat X a d +
          ∑ a : Fin 3, ∑ d : Fin 3, b a * b d * ((8/3 : ℝ) * del3 a d) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _
      unfold Smat
      ring
    rw [hM, hdel]
    congr 1
    rw [inner_qact_coords]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    ring
  rw [hsum, hq]
  -- now use bounds
  have hSbound := abs_inner_qact_le (Smat X) hSsym b
  rw [hSmat] at hSbound
  have hq_ge : -(Real.sqrt (2/3) * Real.sqrt (frameError X) * ‖b‖^2) ≤
      ⟪b, qact (Smat X) b⟫ := by
    have := neg_abs_le ⟪b, qact (Smat X) b⟫
    linarith [hSbound]
  have hcau : (⟪SX X, b⟫)^2 ≤ ‖SX X‖^2 * ‖b‖^2 := by
    have h := abs_real_inner_le_norm (SX X) b
    have h2 : (⟪SX X, b⟫)^2 ≤ (‖SX X‖ * ‖b‖)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [h2]
  have hmain : (8/3 - Real.sqrt (2/3) * Real.sqrt (frameError X) - ‖SX X‖^2/8) * ‖b‖^2 ≤
      ⟪b, qact (Smat X) b⟫ + (8/3) * ‖b‖^2 - (1/8) * (⟪SX X, b⟫)^2 := by
    nlinarith [hq_ge, hcau]
  simpa [lambdaLow, SX, sub_eq_add_neg, mul_add, Finset.sum_sub_distrib] using hmain

-- ===== third order moment tensor =====
def T3 (X : Points 8) (a b c : Fin 3) : ℝ :=
  ∑ i : Fin 8, X i a * X i b * X i c

def P3 (X : Points 8) (a b c : Fin 3) : ℝ :=
  (1/5 : ℝ) * (del3 a b * Sc X c + del3 a c * Sc X b + del3 b c * Sc X a)

def T0 (X : Points 8) (a b c : Fin 3) : ℝ := T3 X a b c - P3 X a b c

lemma cubeNorm_eq_sum_T3 (X : Points 8) :
    cubeNorm X = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2 := by
  unfold cubeNorm dGram T3
  have hcube : ∀ i j : Fin 8, ⟪X i, X j⟫ ^ 3 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (X i a * X i b * X i c) * (X j a * X j b * X j c) := by
    intro i j
    rw [inner_coords]
    simp only [pow_three, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [hcube]
  trans ∑ a : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8, ∑ b : Fin 3, ∑ c : Fin 3,
      (X i a * X i b * X i c) * (X j a * X j b * X j c)
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ b : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8, ∑ c : Fin 3,
      (X i a * X i b * X i c) * (X j a * X j b * X j c)
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  refine Finset.sum_congr rfl fun b _ => ?_
  trans ∑ c : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8,
      (X i a * X i b * X i c) * (X j a * X j b * X j c)
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]

-- trace identities for T3
lemma T3_trace_first (X : Points 8) (hU : UnitPoints X) (c : Fin 3) :
    ∑ a : Fin 3, T3 X a a c = Sc X c := by
  unfold T3 Sc
  calc ∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a * X i c
      = ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a * X i c := by rw [Finset.sum_comm]
    _ = ∑ i : Fin 8, X i c := by
        apply Finset.sum_congr rfl; intro i _
        have hsq : ∑ a : Fin 3, X i a * X i a = 1 := by
          have h := unit_norm_sq (X i)
          rw [hU i] at h
          simpa [sq] using h
        calc ∑ a : Fin 3, X i a * X i a * X i c
            = (∑ a : Fin 3, X i a * X i a) * X i c := by
              rw [Finset.sum_mul]
            _ = X i c := by rw [hsq, one_mul]
    _ = ∑ i : Fin 8, X i c := rfl

lemma T3_symm12 (X : Points 8) (a b c : Fin 3) : T3 X a b c = T3 X b a c := by
  unfold T3; apply Finset.sum_congr rfl; intro i _; ring

lemma T3_symm23 (X : Points 8) (a b c : Fin 3) : T3 X a b c = T3 X a c b := by
  unfold T3; apply Finset.sum_congr rfl; intro i _; ring

lemma sum_P3_sq (X : Points 8) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (P3 X a b c)^2 =
      (3/5 : ℝ) * ∑ a : Fin 3, (Sc X a)^2 := by
  unfold P3 del3
  simp only [Fin.sum_univ_three]
  norm_num
  ring

lemma sum_del3_ab_inner (X : Points 8) (a c : Fin 3) :
    ∑ b : Fin 3, del3 a b * Sc X c * T3 X a b c = Sc X c * T3 X a a c := by
  calc ∑ b : Fin 3, del3 a b * Sc X c * T3 X a b c
      = ∑ b : Fin 3, (if a = b then Sc X c * T3 X a b c else 0) := by
        apply Finset.sum_congr rfl; intro b _
        unfold del3
        by_cases h : a = b <;> simp [h]
    _ = Sc X c * T3 X a a c := by simp

lemma sum_del3_ac_inner (X : Points 8) (a b : Fin 3) :
    ∑ c : Fin 3, del3 a c * Sc X b * T3 X a b c = Sc X b * T3 X a b a := by
  calc ∑ c : Fin 3, del3 a c * Sc X b * T3 X a b c
      = ∑ c : Fin 3, (if a = c then Sc X b * T3 X a b c else 0) := by
        apply Finset.sum_congr rfl; intro c _
        unfold del3
        by_cases h : a = c <;> simp [h]
    _ = Sc X b * T3 X a b a := by simp

lemma sum_del3_bc_inner (X : Points 8) (a b : Fin 3) :
    ∑ c : Fin 3, del3 b c * Sc X a * T3 X a b c = Sc X a * T3 X a b b := by
  calc ∑ c : Fin 3, del3 b c * Sc X a * T3 X a b c
      = ∑ c : Fin 3, (if b = c then Sc X a * T3 X a b c else 0) := by
        apply Finset.sum_congr rfl; intro c _
        unfold del3
        by_cases h : b = c <;> simp [h]
    _ = Sc X a * T3 X a b b := by simp

lemma sum_T3_P3 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T3 X a b c * P3 X a b c =
      (3/5 : ℝ) * ∑ a : Fin 3, (Sc X a)^2 := by
  unfold P3
  have hone : ∀ a b c : Fin 3, T3 X a b c *
      ((1/5 : ℝ) * (del3 a b * Sc X c + del3 a c * Sc X b + del3 b c * Sc X a)) =
      (1/5) * (del3 a b * Sc X c * T3 X a b c +
        del3 a c * Sc X b * T3 X a b c + del3 b c * Sc X a * T3 X a b c) := by
    intro a b c; ring
  simp_rw [hone]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x b * Sc X c * T3 X x b c =
      ∑ c : Fin 3, (Sc X c)^2 := by
    calc ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x b * Sc X c * T3 X x b c
        = ∑ x : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3, del3 x b * Sc X c * T3 X x b c := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_comm]
      _ = ∑ x : Fin 3, ∑ c : Fin 3, Sc X c * T3 X x x c := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro c _
          exact sum_del3_ab_inner X x c
      _ = ∑ c : Fin 3, (Sc X c)^2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [← Finset.mul_sum, T3_trace_first X hU c]
          ring
  have hB : ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x c * Sc X b * T3 X x b c =
      ∑ b : Fin 3, (Sc X b)^2 := by
    calc ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x c * Sc X b * T3 X x b c
        = ∑ b : Fin 3, ∑ x : Fin 3, ∑ c : Fin 3, del3 x c * Sc X b * T3 X x b c := by
          rw [Finset.sum_comm]
      _ = ∑ b : Fin 3, ∑ x : Fin 3, Sc X b * T3 X x b x := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro x _
          exact sum_del3_ac_inner X x b
      _ = ∑ b : Fin 3, ∑ x : Fin 3, Sc X b * T3 X x x b := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro x _
          rw [T3_symm23]
      _ = ∑ b : Fin 3, (Sc X b)^2 := by
          apply Finset.sum_congr rfl; intro b _
          rw [← Finset.mul_sum, T3_trace_first X hU b]
          ring
  have hC : ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 b c * Sc X x * T3 X x b c =
      ∑ a : Fin 3, (Sc X a)^2 := by
    calc ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 b c * Sc X x * T3 X x b c
        = ∑ x : Fin 3, ∑ b : Fin 3, Sc X x * T3 X x b b := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro b _
          exact sum_del3_bc_inner X x b
      _ = ∑ x : Fin 3, ∑ b : Fin 3, Sc X x * T3 X b b x := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro b _
          rw [T3_symm12, T3_symm23]
      _ = ∑ x : Fin 3, (Sc X x)^2 := by
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.mul_sum, T3_trace_first X hU x]
          ring
  rw [hA, hB, hC]
  ring

lemma traceFree3Sq_eq_sum_T0_sq (X : Points 8) (hU : UnitPoints X) :
    traceFree3Sq X = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T0 X a b c)^2 := by
  unfold traceFree3Sq
  rw [cubeNorm_eq_sum_T3]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2) -
      3 * ‖SX X‖^2 / 5 = _
  rw [norm_SX_sq]
  have hP := sum_P3_sq X
  have hTP := sum_T3_P3 X hU
  have hT0 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T0 X a b c)^2 =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2) -
        2 * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T3 X a b c * P3 X a b c) +
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (P3 X a b c)^2) := by
    unfold T0
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ x : Fin 3, ∑ x_1 : Fin 3, ∑ x_2 : Fin 3,
        2 * T3 X x x_1 x_2 * P3 X x x_1 x_2 =
        2 * ∑ x : Fin 3, ∑ x_1 : Fin 3, ∑ x_2 : Fin 3,
          T3 X x x_1 x_2 * P3 X x x_1 x_2 := by
      simp_rw [mul_assoc]
      simp_rw [← Finset.mul_sum]
    rw [h2]
  rw [hT0, hP, hTP]
  ring

-- ===== generic trace projection Pvec =====
def Pvec (v : Fin 3 → ℝ) (a b c : Fin 3) : ℝ :=
  (1/5 : ℝ) * (del3 a b * v c + del3 a c * v b + del3 b c * v a)

lemma P3_eq_Pvec (X : Points 8) (a b c : Fin 3) : P3 X a b c = Pvec (Sc X) a b c := rfl

lemma sum_Pvec_sq (v : Fin 3 → ℝ) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Pvec v a b c)^2 =
      (3/5 : ℝ) * ∑ a : Fin 3, (v a)^2 := by
  unfold Pvec del3
  simp only [Fin.sum_univ_three]
  norm_num
  ring

lemma Pvec_trace_first (v : Fin 3 → ℝ) (c : Fin 3) :
    ∑ a : Fin 3, Pvec v a a c = v c := by
  unfold Pvec del3
  simp only [Fin.sum_univ_three]
  fin_cases c <;> norm_num <;> ring

lemma P3_symm12 (X : Points 8) (a b c : Fin 3) : P3 X a b c = P3 X b a c := by
  unfold P3
  rw [del3_symm b a]
  ring

lemma P3_symm23 (X : Points 8) (a b c : Fin 3) : P3 X a b c = P3 X a c b := by
  unfold P3
  rw [del3_symm c b]
  ring

lemma T0_symm12 (X : Points 8) (a b c : Fin 3) : T0 X a b c = T0 X b a c := by
  unfold T0
  rw [T3_symm12, P3_symm12]

lemma T0_symm23 (X : Points 8) (a b c : Fin 3) : T0 X a b c = T0 X a c b := by
  unfold T0
  rw [T3_symm23, P3_symm23]

lemma T0_trace_first (X : Points 8) (hU : UnitPoints X) (c : Fin 3) :
    ∑ a : Fin 3, T0 X a a c = 0 := by
  unfold T0
  rw [Finset.sum_sub_distrib]
  have hT := T3_trace_first X hU c
  have hP : ∑ a : Fin 3, P3 X a a c = Sc X c := by
    simp_rw [P3_eq_Pvec]
    exact Pvec_trace_first (Sc X) c
  rw [hT, hP, sub_self]

lemma T0_trace_second (X : Points 8) (hU : UnitPoints X) (c : Fin 3) :
    ∑ a : Fin 3, T0 X a c a = 0 := by
  have h : (∑ a : Fin 3, T0 X a c a) = ∑ a : Fin 3, T0 X a a c :=
    Finset.sum_congr rfl fun a _ => T0_symm23 X a c a
  rw [h]
  exact T0_trace_first X hU c

lemma T0_trace_third (X : Points 8) (hU : UnitPoints X) (c : Fin 3) :
    ∑ a : Fin 3, T0 X c a a = 0 := by
  have h : (∑ a : Fin 3, T0 X c a a) = ∑ a : Fin 3, T0 X a a c :=
    Finset.sum_congr rfl fun a _ => by rw [T0_symm12 X, T0_symm23 X]
  rw [h]
  exact T0_trace_first X hU c

lemma sum_del3_T0_ab_inner (X : Points 8) (a c : Fin 3) :
    ∑ b : Fin 3, del3 a b * T0 X a b c = T0 X a a c := by
  calc ∑ b : Fin 3, del3 a b * T0 X a b c
      = ∑ b : Fin 3, (if a = b then T0 X a b c else 0) := by
        apply Finset.sum_congr rfl; intro b _
        unfold del3
        by_cases h : a = b <;> simp [h]
    _ = T0 X a a c := by simp

lemma sum_del3_T0_ac_inner (X : Points 8) (a b : Fin 3) :
    ∑ c : Fin 3, del3 a c * T0 X a b c = T0 X a b a := by
  calc ∑ c : Fin 3, del3 a c * T0 X a b c
      = ∑ c : Fin 3, (if a = c then T0 X a b c else 0) := by
        apply Finset.sum_congr rfl; intro c _
        unfold del3
        by_cases h : a = c <;> simp [h]
    _ = T0 X a b a := by simp

lemma sum_del3_T0_bc_inner (X : Points 8) (a b : Fin 3) :
    ∑ c : Fin 3, del3 b c * T0 X a b c = T0 X a b b := by
  calc ∑ c : Fin 3, del3 b c * T0 X a b c
      = ∑ c : Fin 3, (if b = c then T0 X a b c else 0) := by
        apply Finset.sum_congr rfl; intro c _
        unfold del3
        by_cases h : b = c <;> simp [h]
    _ = T0 X a b b := by simp

lemma sum_del3_T0_ab_factor (X : Points 8) (v : Fin 3 → ℝ) (a c : Fin 3) :
    ∑ b : Fin 3, del3 a b * v c * T0 X a b c = v c * T0 X a a c := by
  have h : (∑ b : Fin 3, del3 a b * v c * T0 X a b c) =
      v c * (∑ b : Fin 3, del3 a b * T0 X a b c) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [h, sum_del3_T0_ab_inner]

lemma sum_del3_T0_ac_factor (X : Points 8) (v : Fin 3 → ℝ) (a b : Fin 3) :
    ∑ c : Fin 3, del3 a c * v b * T0 X a b c = v b * T0 X a b a := by
  have h : (∑ c : Fin 3, del3 a c * v b * T0 X a b c) =
      v b * (∑ c : Fin 3, del3 a c * T0 X a b c) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _; ring
  rw [h, sum_del3_T0_ac_inner]

lemma sum_del3_T0_bc_factor (X : Points 8) (v : Fin 3 → ℝ) (a b : Fin 3) :
    ∑ c : Fin 3, del3 b c * v a * T0 X a b c = v a * T0 X a b b := by
  have h : (∑ c : Fin 3, del3 b c * v a * T0 X a b c) =
      v a * (∑ c : Fin 3, del3 b c * T0 X a b c) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _; ring
  rw [h, sum_del3_T0_bc_inner]

lemma sum_T0_Pvec_zero (X : Points 8) (hU : UnitPoints X) (v : Fin 3 → ℝ) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * Pvec v a b c = 0 := by
  unfold Pvec
  have hone : ∀ a b c : Fin 3, T0 X a b c *
      ((1/5 : ℝ) * (del3 a b * v c + del3 a c * v b + del3 b c * v a)) =
      (1/5) * (del3 a b * v c * T0 X a b c +
        del3 a c * v b * T0 X a b c + del3 b c * v a * T0 X a b c) := by
    intro a b c; ring
  simp_rw [hone]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x b * v c * T0 X x b c = 0 := by
    calc ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x b * v c * T0 X x b c
        = ∑ x : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3, del3 x b * v c * T0 X x b c := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_comm]
      _ = ∑ x : Fin 3, ∑ c : Fin 3, v c * T0 X x x c := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro c _
          exact sum_del3_T0_ab_factor X v x c
      _ = ∑ c : Fin 3, ∑ x : Fin 3, v c * T0 X x x c := by rw [Finset.sum_comm]
      _ = 0 := by
          apply Finset.sum_eq_zero; intro c _
          rw [← Finset.mul_sum, T0_trace_first X hU c, mul_zero]
  have hB : ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x c * v b * T0 X x b c = 0 := by
    calc ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 x c * v b * T0 X x b c
        = ∑ b : Fin 3, ∑ x : Fin 3, ∑ c : Fin 3, del3 x c * v b * T0 X x b c := by
          rw [Finset.sum_comm]
      _ = ∑ b : Fin 3, ∑ x : Fin 3, v b * T0 X x b x := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro x _
          exact sum_del3_T0_ac_factor X v x b
      _ = ∑ b : Fin 3, ∑ x : Fin 3, v b * T0 X x x b := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro x _
          rw [T0_symm23 X]
      _ = 0 := by
          apply Finset.sum_eq_zero; intro b _
          rw [← Finset.mul_sum, T0_trace_first X hU b, mul_zero]
  have hC : ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 b c * v x * T0 X x b c = 0 := by
    calc ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, del3 b c * v x * T0 X x b c
        = ∑ x : Fin 3, ∑ b : Fin 3, v x * T0 X x b b := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro b _
          exact sum_del3_T0_bc_factor X v x b
      _ = ∑ x : Fin 3, ∑ b : Fin 3, v x * T0 X b b x := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro b _
          rw [T0_symm12 X, T0_symm23 X]
      _ = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [← Finset.mul_sum, T0_trace_first X hU x, mul_zero]
  rw [hA, hB, hC]
  ring

-- ===== symmetrized A ⊗ z and its traceless part =====
def symAz (A : Form3) (z : E) (a b c : Fin 3) : ℝ :=
  (1/3 : ℝ) * (A a b * z c + A a c * z b + A b c * z a)

def symAz0 (A : Form3) (z : E) (a b c : Fin 3) : ℝ :=
  symAz A z a b c - Pvec (fun c => (2/3 : ℝ) * (qact A z) c) a b c

lemma symAz0_symm12 (A : Form3) (z : E) (hA : ∀ i j, A i j = A j i) (a b c : Fin 3) :
    symAz0 A z a b c = symAz0 A z b a c := by
  unfold symAz0 symAz Pvec
  rw [del3_symm b a, ← hA a b]
  ring

lemma symAz0_symm23 (A : Form3) (z : E) (hA : ∀ i j, A i j = A j i) (a b c : Fin 3) :
    symAz0 A z a b c = symAz0 A z a c b := by
  unfold symAz0 symAz Pvec
  rw [del3_symm c b, ← hA b c]
  ring

lemma symAz0_trace_first (A : Form3) (hA : tracelessSym A) (z : E) (c : Fin 3) :
    ∑ a : Fin 3, symAz0 A z a a c = 0 := by
  obtain ⟨hsym, htr⟩ := hA
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using htr
  unfold symAz0 symAz Pvec del3
  simp only [Fin.sum_univ_three, qact_coord]
  have h10 := hsym 1 0
  have h20 := hsym 2 0
  have h21 := hsym 2 1
  have hA22 : A 2 2 = -A 0 0 - A 1 1 := by linarith
  fin_cases c <;> simp [hA22, h10, h20, h21] <;> ring

lemma sum_symAz0_sq (A : Form3) (hA : tracelessSym A) (z : E) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (symAz0 A z a b c)^2 =
      (1/3 : ℝ) * matIp A A * ‖z‖^2 + (2/5 : ℝ) * ‖qact A z‖^2 := by
  obtain ⟨hsym, htr⟩ := hA
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using htr
  have h10 := hsym 1 0
  have h20 := hsym 2 0
  have h21 := hsym 2 1
  have hA22 : A 2 2 = -A 0 0 - A 1 1 := by linarith
  rw [norm_sq_coords (qact A z), norm_sq_coords z]
  unfold symAz0 symAz Pvec del3 matIp
  simp_rw [qact_coord]
  simp only [Fin.sum_univ_three]
  norm_num only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  simp only [h10, h20, h21, hA22]
  ring

lemma sum_symAz0_sq_le (A : Form3) (hA : tracelessSym A) (z : E) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (symAz0 A z a b c)^2 ≤
      (3/5 : ℝ) * matIp A A * ‖z‖^2 := by
  rw [sum_symAz0_sq A hA z]
  have h3 := traceless_op_norm_sq_le A hA z
  have hF : 0 ≤ matIp A A := by
    unfold matIp
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hz2 : 0 ≤ ‖z‖^2 := sq_nonneg _
  nlinarith [h3, hF, hz2]

-- ===== triple-sum permutations and Cauchy =====
lemma sum3_swap12 (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f b a c := by
  rw [Finset.sum_comm]

lemma sum3_swap23 (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a c b := by
  apply Finset.sum_congr rfl; intro a _
  exact Finset.sum_comm

lemma sum3_swap13 (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f c b a := by
  calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c)
      = ∑ b : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, f a b c := Finset.sum_comm
    _ = ∑ b : Fin 3, ∑ c : Fin 3, ∑ a : Fin 3, f a b c := by
        apply Finset.sum_congr rfl; intro b _
        exact Finset.sum_comm
    _ = ∑ c : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3, f a b c := Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f c b a := rfl

lemma sum3_cauchy (f g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c * g a b c)^2 ≤
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (f a b c)^2) *
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (g a b c)^2) := by
  let F : Fin 3 × Fin 3 × Fin 3 → ℝ := fun p => f p.1 p.2.1 p.2.2
  let G : Fin 3 × Fin 3 × Fin 3 → ℝ := fun p => g p.1 p.2.1 p.2.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)) F G
  have hsum : (∑ p : Fin 3 × Fin 3 × Fin 3, F p * G p) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c * g a b c := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
  have hf : (∑ p : Fin 3 × Fin 3 × Fin 3, F p ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (f a b c)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
  have hg : (∑ p : Fin 3 × Fin 3 × Fin 3, G p ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (g a b c)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
  simpa only [hsum, hf, hg] using h

lemma sum_T0_Pvec_zero' (X : Points 8) (hU : UnitPoints X) (v : Fin 3 → ℝ) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * Pvec v a b c = 0 :=
  sum_T0_Pvec_zero X hU v

lemma sum_T0_symAz0_eq (X : Points 8) (hU : UnitPoints X) (A : Form3) (z : E) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz0 A z a b c =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz A z a b c := by
  have hzero := sum_T0_Pvec_zero X hU (fun c => (2/3 : ℝ) * (qact A z) c)
  have hsub : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz0 A z a b c =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz A z a b c) -
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          T0 X a b c * Pvec (fun c => (2/3 : ℝ) * (qact A z) c) a b c) := by
    have hterm : ∀ a b c : Fin 3, T0 X a b c * symAz0 A z a b c =
        T0 X a b c * symAz A z a b c -
          T0 X a b c * Pvec (fun c => (2/3 : ℝ) * (qact A z) c) a b c := by
      intro a b c; unfold symAz0; ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib]
  rw [hsub, hzero, sub_zero]

lemma sum_T0_symAz_eq_contraction (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (z : E) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz A z a b c =
      ∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b) * z c := by
  have hdist : ∀ a b c : Fin 3, T0 X a b c * symAz A z a b c =
      (1/3 : ℝ) * (T0 X a b c * A a b * z c +
        T0 X a b c * A a c * z b + T0 X a b c * A b c * z a) := by
    intro a b c; unfold symAz; ring
  simp_rw [hdist]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * A a c * z b) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * A a b * z c) := by
    conv_lhs => rw [sum3_swap23]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [T0_symm23 X a c b]
  have hS3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * A b c * z a) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * A a b * z c) := by
    conv_lhs => rw [sum3_swap13]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    have hT : T0 X c b a = T0 X a b c := by
      rw [T0_symm12 X c b a, T0_symm23 X b c a, T0_symm12 X b a c]
    have hAt : A b a = A a b := hA b a
    rw [hT, hAt]
  rw [hS2, hS3]
  have h3 : (∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b) * z c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * A a b * z c := by
    calc (∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b) * z c)
        = ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b * z c := by
          apply Finset.sum_congr rfl; intro c _
          simp_rw [Finset.sum_mul]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * A a b * z c := by
          conv_lhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          conv_lhs => rw [Finset.sum_comm]
  rw [h3]
  ring

-- ===== contraction vector w = T0 : A =====
def wvec (X : Points 8) (A : Form3) : E :=
  WithLp.toLp 2 (fun c : Fin 3 => ∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b)

lemma wvec_coord (X : Points 8) (A : Form3) (c : Fin 3) :
    (wvec X A) c = ∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b := rfl

lemma traceFree3Sq_nonneg (X : Points 8) (hU : UnitPoints X) : 0 ≤ traceFree3Sq X := by
  rw [traceFree3Sq_eq_sum_T0_sq X hU]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => sq_nonneg _

lemma abs_inner_wvec_le (X : Points 8) (hU : UnitPoints X) (A : Form3)
    (hA : tracelessSym A) (hnorm : matIp A A = 1) (z : E) :
    |⟪wvec X A, z⟫| ≤
      Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) * ‖z‖ := by
  obtain ⟨hAsym, hAtr⟩ := hA
  have hinner1 : ⟪wvec X A, z⟫ =
      ∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b) * z c := by
    rw [inner_coords]
    apply Finset.sum_congr rfl; intro c _
    rw [wvec_coord]
  have hinner2 : (∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b) * z c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz A z a b c := by
    rw [sum_T0_symAz_eq_contraction X A hAsym z]
  have hinner3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz A z a b c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz0 A z a b c :=
    (sum_T0_symAz0_eq X hU A z).symm
  set S := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T0 X a b c * symAz0 A z a b c
  have hS : ⟪wvec X A, z⟫ = S := by rw [hinner1, hinner2, hinner3]
  have hcs := sum3_cauchy (T0 X) (fun a b c => symAz0 A z a b c)
  have hT0sq : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T0 X a b c)^2) =
      traceFree3Sq X := (traceFree3Sq_eq_sum_T0_sq X hU).symm
  have hGsq : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (symAz0 A z a b c)^2) ≤
      (3/5 : ℝ) * ‖z‖^2 := by
    have h := sum_symAz0_sq_le A ⟨hAsym, hAtr⟩ z
    rw [hnorm] at h
    nlinarith [h]
  have hFnn : 0 ≤ traceFree3Sq X := traceFree3Sq_nonneg X hU
  have hGnn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (symAz0 A z a b c)^2 := by
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _
  have hz2 : 0 ≤ ‖z‖^2 := sq_nonneg _
  have hSsq : S^2 ≤ (3/5) * traceFree3Sq X * ‖z‖^2 := by
    have h1 : S^2 ≤ (traceFree3Sq X) *
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (symAz0 A z a b c)^2) := by
      simpa [hT0sq] using hcs
    nlinarith [h1, hGsq, hFnn, hz2]
  have hrhsnn : 0 ≤ Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) * ‖z‖ := by
    positivity
  have hsqeq : (Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) * ‖z‖)^2 =
      (3/5) * traceFree3Sq X * ‖z‖^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/5),
      Real.sq_sqrt hFnn]
  rw [hS]
  have hSsq' : S^2 ≤
      (Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) * ‖z‖)^2 := by
    rw [hsqeq]
    exact hSsq
  have hle := (sq_le_sq.mp hSsq')
  rwa [abs_of_nonneg hrhsnn] at hle

lemma norm_wvec_le (X : Points 8) (hU : UnitPoints X) (A : Form3)
    (hA : tracelessSym A) (hnorm : matIp A A = 1) :
    ‖wvec X A‖ ≤ Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) := by
  set C := Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X)
  have hC : 0 ≤ C := by
    dsimp [C]; positivity
  have h := abs_inner_wvec_le X hU A hA hnorm (wvec X A)
  simp only [C] at h ⊢
  rw [real_inner_self_eq_norm_sq] at h
  -- h : |‖wvec X A‖^2| ≤ sqrt... * ‖wvec X A‖
  have hsquare : ‖wvec X A‖^2 ≤ Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) * ‖wvec X A‖ := by
    rw [abs_of_nonneg (sq_nonneg _)] at h
    exact h
  by_cases hzero : ‖wvec X A‖ = 0
  · rw [hzero]; exact hC
  · have hpos : 0 < ‖wvec X A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith [hsquare, hpos]

-- ===== contraction of Pvec with a symmetric traceless matrix =====
lemma contract_Pvec_A (A : Form3) (hA : ∀ i j, A i j = A j i)
    (htr : ∑ i, A i i = 0) (v : Fin 3 → ℝ) (c : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, Pvec v a b c * A a b =
      (2/5 : ℝ) * ∑ b : Fin 3, A c b * v b := by
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using htr
  have h10 : A 1 0 = A 0 1 := hA 1 0
  have h20 : A 2 0 = A 0 2 := hA 2 0
  have h21 : A 2 1 = A 1 2 := hA 2 1
  have hA22 : A 2 2 = -A 0 0 - A 1 1 := by linarith
  unfold Pvec del3
  simp only [Fin.sum_univ_three]
  norm_num only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  simp only [h10, h20, h21, hA22]
  fin_cases c <;> simp [h10, h20, h21, hA22] <;> ring

lemma sum_quad_vals_eq_matIp (X : Points 8) (A : Form3) :
    ∑ i : Fin 8, ⟪X i, qact A (X i)⟫ = matIp A (M2 X) := by
  simp_rw [inner_qact_coords]
  unfold matIp M2
  calc ∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3, A a b * X i a * X i b
      = ∑ a : Fin 3, ∑ i : Fin 8, ∑ b : Fin 3, A a b * X i a * X i b := by
        rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 8, A a b * X i a * X i b := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b * ∑ i : Fin 8, X i a * X i b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        ring

lemma matIp_A_del (A : Form3) (hA : ∀ i j, A i j = A j i) :
    matIp A del3 = ∑ i : Fin 3, A i i := by
  rw [matIp_comm, matIp_del]
  rfl

lemma sum_quad_vals_eq_matIp_S (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (htr : ∑ i : Fin 3, A i i = 0) :
    ∑ i : Fin 8, ⟪X i, qact A (X i)⟫ = matIp A (Smat X) := by
  rw [sum_quad_vals_eq_matIp]
  have hM : M2 X = fun a b => Smat X a b + (8/3 : ℝ) * del3 a b := by
    funext a b; unfold Smat; ring
  rw [hM]
  have hlin : matIp A (fun a b => Smat X a b + (8/3 : ℝ) * del3 a b) =
      matIp A (Smat X) + (8/3) * matIp A del3 := by
    rw [matIp_add_right, matIp_smul_right]
  rw [hlin, matIp_A_del A hA, htr]
  ring

-- ===== matrix Cauchy-Schwarz for matIp =====
lemma matIp_sq_le (B C : Form3) :
    (matIp B C)^2 ≤ matIp B B * matIp C C := by
  let F : Fin 3 × Fin 3 → ℝ := fun p => B p.1 p.2
  let G : Fin 3 × Fin 3 → ℝ := fun p => C p.1 p.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) F G
  have hsum : (∑ p : Fin 3 × Fin 3, F p * G p) = matIp B C := by
    rw [Fintype.sum_prod_type]
    rfl
  have hf : (∑ p : Fin 3 × Fin 3, F p ^ 2) = matIp B B := by
    rw [Fintype.sum_prod_type]
    unfold matIp
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    dsimp [F]; ring
  have hg : (∑ p : Fin 3 × Fin 3, G p ^ 2) = matIp C C := by
    rw [Fintype.sum_prod_type]
    unfold matIp
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    dsimp [G]; ring
  simpa only [hsum, hf, hg] using h

lemma matIp_nonneg (B : Form3) : 0 ≤ matIp B B := by
  unfold matIp
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma abs_matIp_le (B C : Form3) :
    |matIp B C| ≤ Real.sqrt (matIp B B) * Real.sqrt (matIp C C) := by
  have h1 : 0 ≤ matIp B B := matIp_nonneg B
  have h2 : 0 ≤ matIp C C := matIp_nonneg C
  have hrhs : 0 ≤ Real.sqrt (matIp B B) * Real.sqrt (matIp C C) := by positivity
  have hsq : (matIp B C)^2 ≤
      (Real.sqrt (matIp B B) * Real.sqrt (matIp C C))^2 := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    exact matIp_sq_le B C
  have hle := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hrhs] at hle

-- ===== operator norm consequence =====
lemma qact_norm_le_sqrt (A : Form3) (hA : tracelessSym A) (hnorm : matIp A A = 1)
    (z : E) :
    ‖qact A z‖ ≤ Real.sqrt (2/3) * ‖z‖ := by
  have h3 := traceless_op_norm_sq_le A hA z
  rw [hnorm] at h3
  have hsq : ‖qact A z‖^2 ≤ (Real.sqrt (2/3) * ‖z‖)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)]
    nlinarith [h3]
  have hnonneg : 0 ≤ Real.sqrt (2/3) * ‖z‖ := by positivity
  have hle := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] at hle

-- ===== coordinate identity for vvec =====
lemma sum_quad_mul_X_coord (X : Points 8) (A : Form3) (c : Fin 3) :
    ∑ i : Fin 8, ⟪X i, qact A (X i)⟫ * X i c =
      ∑ a : Fin 3, ∑ b : Fin 3, T3 X a b c * A a b := by
  simp_rw [inner_qact_coords]
  unfold T3
  calc ∑ i : Fin 8, (∑ a : Fin 3, ∑ b : Fin 3, A a b * X i a * X i b) * X i c
      = ∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3,
          (A a b * X i a * X i b) * X i c := by
        apply Finset.sum_congr rfl; intro i _
        simp_rw [Finset.sum_mul]
    _ = ∑ a : Fin 3, ∑ i : Fin 8, ∑ b : Fin 3,
          (A a b * X i a * X i b) * X i c := by
        rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 8,
          (A a b * X i a * X i b) * X i c := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (∑ i : Fin 8, X i a * X i b * X i c) * A a b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        ring

lemma sum_P3_A (X : Points 8) (A : Form3) (hA : ∀ i j, A i j = A j i)
    (htr : ∑ i : Fin 3, A i i = 0) (c : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, P3 X a b c * A a b =
      (2/5 : ℝ) * ∑ b : Fin 3, A c b * Sc X b := by
  have h := contract_Pvec_A A hA htr (Sc X) c
  simpa [P3_eq_Pvec] using h

lemma vvec_decomp (X : Points 8) (A : Form3) (hA : tracelessSym A)
    (u : Fin 8 → ℝ) (hu : ∀ i, u i = ⟪X i, qact A (X i)⟫) :
    let α : ℝ := ∑ i : Fin 8, u i
    let μ : ℝ := α / 8
    let uc : Fin 8 → ℝ := fun i => u i - μ
    (∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)) =
      wvec X A + (2/5 : ℝ) • qact A (SX X) - ((∑ i : Fin 8, u i)/8 : ℝ) • SX X := by
  intro α μ uc
  obtain ⟨hAsym, hAtr⟩ := hA
  ext c
  have hL : (∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)) c =
      ∑ i : Fin 8, uc i * (X i c - (1/8 : ℝ) * Sc X c) := by
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [SX_coord]
  have hR : (wvec X A + (2/5 : ℝ) • qact A (SX X) - (α / 8 : ℝ) • SX X) c =
      (wvec X A) c + (2/5 : ℝ) * ∑ b : Fin 3, A c b * Sc X b -
        (α / 8 : ℝ) * Sc X c := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, qact_coord, SX_coord]
  rw [hL, hR]
  have huc : ∀ i : Fin 8, uc i = u i - α / 8 := by intro i; simp [uc, μ]
  have hsum_u : ∑ i : Fin 8, u i = α := rfl
  have hsplit : ∑ i : Fin 8, uc i * (X i c - (1/8 : ℝ) * Sc X c) =
      (∑ i : Fin 8, u i * X i c) - (α / 8) * Sc X c := by
    simp_rw [huc]
    have hterm : ∀ i : Fin 8, (u i - α / 8) * (X i c - (1/8 : ℝ) * Sc X c) =
        u i * X i c - (1/8) * Sc X c * u i - (α / 8) * X i c +
          (α / 8) * ((1/8) * Sc X c) := by
      intro i; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumX : ∑ i : Fin 8, X i c = Sc X c := rfl
    rw [hsumX, hsum_u]
    ring
  rw [hsplit]
  have hu_eq : ∑ i : Fin 8, u i * X i c = ∑ i : Fin 8, ⟪X i, qact A (X i)⟫ * X i c := by
    apply Finset.sum_congr rfl; intro i _
    rw [hu i]
  rw [hu_eq, sum_quad_mul_X_coord]
  have hT3split : ∑ a : Fin 3, ∑ b : Fin 3, T3 X a b c * A a b =
      (∑ a : Fin 3, ∑ b : Fin 3, T0 X a b c * A a b) +
        ∑ a : Fin 3, ∑ b : Fin 3, P3 X a b c * A a b := by
    have hterm : ∀ a b : Fin 3, T3 X a b c * A a b =
        T0 X a b c * A a b + P3 X a b c * A a b := by
      intro a b; unfold T0; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib]
  rw [hT3split, sum_P3_A X A hAsym hAtr c]
  rw [wvec_coord]

-- ===== norm of vvec bounded by mixedBound =====
lemma norm_vvec_le_mixedBound (X : Points 8) (hU : UnitPoints X) (A : Form3)
    (hA : tracelessSym A) (hnorm : matIp A A = 1) (u : Fin 8 → ℝ)
    (hu : ∀ i, u i = ⟪X i, qact A (X i)⟫) :
    ‖∑ i : Fin 8, (u i - (∑ j : Fin 8, u j)/8) • (X i - (1/8 : ℝ) • SX X)‖ ≤
      mixedBound X := by
  obtain ⟨hAsym, hAtr⟩ := hA
  let α : ℝ := ∑ i : Fin 8, u i
  let μ : ℝ := α / 8
  let uc : Fin 8 → ℝ := fun i => u i - μ
  have hdecomp := vvec_decomp X A ⟨hAsym, hAtr⟩ u hu
  have hαeq : α = matIp A (Smat X) := by
    dsimp [α]
    calc ∑ i : Fin 8, u i = ∑ i : Fin 8, ⟪X i, qact A (X i)⟫ := by
          apply Finset.sum_congr rfl; intro i _
          exact hu i
      _ = matIp A (Smat X) := sum_quad_vals_eq_matIp_S X A hAsym hAtr
  have habsα : |α| ≤ Real.sqrt (frameError X) := by
    rw [hαeq, frameError_eq_matIp_S X]
    have h := abs_matIp_le A (Smat X)
    rw [hnorm] at h
    simpa using h
  have htri : ‖∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)‖ ≤
      ‖wvec X A‖ + ‖(2/5 : ℝ) • qact A (SX X)‖ + ‖(α / 8 : ℝ) • SX X‖ := by
    rw [show (∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)) =
        wvec X A + (2/5 : ℝ) • qact A (SX X) - (α / 8 : ℝ) • SX X from by
      simpa [α, μ, uc] using hdecomp]
    have h1 := norm_sub_le (wvec X A + (2/5 : ℝ) • qact A (SX X))
      ((α / 8 : ℝ) • SX X)
    have h2 := norm_add_le (wvec X A) ((2/5 : ℝ) • qact A (SX X))
    linarith
  have hw := norm_wvec_le X hU A ⟨hAsym, hAtr⟩ hnorm
  have hq := qact_norm_le_sqrt A ⟨hAsym, hAtr⟩ hnorm (SX X)
  have hq_bound : ‖(2/5 : ℝ) • qact A (SX X)‖ ≤
      (2/5 : ℝ) * Real.sqrt (2/3) * ‖SX X‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 2/5)]
    nlinarith [hq, norm_nonneg (qact A (SX X)), norm_nonneg (SX X),
      Real.sqrt_nonneg (2/3)]
  have hS_bound : ‖(α / 8 : ℝ) • SX X‖ ≤
      Real.sqrt (frameError X) / 8 * ‖SX X‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    have hdiv : |α| / 8 ≤ Real.sqrt (frameError X) / 8 := by
      exact div_le_div_of_nonneg_right habsα (by norm_num)
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg (SX X))
  have hsum : ‖∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)‖ ≤
      Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) +
        (2/5 : ℝ) * Real.sqrt (2/3) * ‖SX X‖ +
        Real.sqrt (frameError X) / 8 * ‖SX X‖ := by
    linarith [htri, hw, hq_bound, hS_bound]
  have hcombine : Real.sqrt (3/5) * Real.sqrt (traceFree3Sq X) +
        (2/5 : ℝ) * Real.sqrt (2/3) * ‖SX X‖ +
        Real.sqrt (frameError X) / 8 * ‖SX X‖ = mixedBound X := by
    unfold mixedBound SX
    ring
  have hgoal : ‖∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)‖ ≤ mixedBound X :=
    hsum.trans_eq hcombine
  simpa [α, μ, uc] using hgoal

-- ===== mean square split =====
lemma sum_sq_center_split (u : Fin 8 → ℝ) :
    ∑ i : Fin 8, (u i)^2 =
      8 * ((∑ i : Fin 8, u i)/8)^2 + ∑ i : Fin 8, (u i - (∑ j : Fin 8, u j)/8)^2 := by
  let μ : ℝ := (∑ i : Fin 8, u i) / 8
  have hterm : ∀ i : Fin 8, (u i - μ)^2 = (u i)^2 - 2*μ*u i + μ^2 := by
    intro i; ring
  have hsum : ∑ i : Fin 8, (u i - μ)^2 =
      (∑ i : Fin 8, (u i)^2) - 2 * μ * (∑ i : Fin 8, u i) + 8 * μ^2 := by
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum]
  dsimp [μ]
  ring

-- ===== elementary residual estimate =====
lemma residual_bound_of_gram {lam s d v : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hB : lam * d^2 ≤ s) (hcs : s ≤ v * d) :
    s ≤ v^2 / lam := by
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · rw [← hs0]
    exact div_nonneg (sq_nonneg v) (le_of_lt hlam)
  · have hsquare : s^2 ≤ (v*d)^2 := by
      exact pow_le_pow_left₀ hs hcs 2
    have hd2 : d^2 ≤ s / lam := by
      rw [le_div_iff₀ hlam]
      nlinarith [hB]
    have h1 : s^2 ≤ v^2 * (s / lam) := by
      calc s^2 ≤ (v*d)^2 := hsquare
        _ = v^2 * d^2 := by ring
        _ ≤ v^2 * (s / lam) := mul_le_mul_of_nonneg_left hd2 (sq_nonneg v)
    have h2 : lam * s^2 ≤ v^2 * s := by
      have h := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam)
      calc lam * s^2 ≤ lam * (v^2 * (s / lam)) := h
        _ = v^2 * s := by field_simp [ne_of_gt hlam]
    have h3 : lam * s ≤ v^2 := by
      by_contra hlt
      push_neg at hlt
      have hlt2 := mul_lt_mul_of_pos_right hlt hspos
      nlinarith [h2, hlt2]
    rw [le_div_iff₀ hlam]
    nlinarith [h3]

lemma frameError_nonneg (X : Points 8) : 0 ≤ frameError X := by
  rw [frameError_eq_matIp_S X]
  exact matIp_nonneg (Smat X)

-- ===== main quantitative bound for an affine normalized form =====
lemma quadEnergy_bound_of_affineForm8 (X : Points 8) (hU : UnitPoints X)
    (hlam : 0 < lambdaLow X) (A : Form3) (hAff : affineForm8 X A) :
    quadEnergy X A ≤ frameError X/8 + (mixedBound X)^2 / lambdaLow X := by
  obtain ⟨hA, hnorm_sum, b, c0, hvals⟩ := hAff
  obtain ⟨hAsym, hAtr⟩ := hA
  have hnorm : matIp A A = 1 := by
    rw [← hnorm_sum]
    unfold matIp
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  let u : Fin 8 → ℝ := fun i => ⟪X i, qact A (X i)⟫
  let α : ℝ := ∑ i : Fin 8, u i
  let μ : ℝ := α / 8
  let uc : Fin 8 → ℝ := fun i => u i - μ
  let vvec : E := ∑ i : Fin 8, uc i • (X i - (1/8 : ℝ) • SX X)
  have hu : ∀ i : Fin 8, u i = ⟪X i, qact A (X i)⟫ := fun i => rfl
  have hquad : quadEnergy X A = ∑ i : Fin 8, (u i)^2 := by
    unfold quadEnergy
    rfl
  have hsplit := sum_sq_center_split u
  change ∑ i : Fin 8, (u i)^2 = 8 * μ^2 + ∑ i : Fin 8, (uc i)^2 at hsplit
  -- constant term bound
  have hαeq : α = matIp A (Smat X) := by
    dsimp [α]
    have hu' : ∀ i : Fin 8, u i = ⟪X i, qact A (X i)⟫ := fun i => rfl
    calc ∑ i : Fin 8, u i = ∑ i : Fin 8, ⟪X i, qact A (X i)⟫ := by
          apply Finset.sum_congr rfl; intro i _
          exact hu i
      _ = matIp A (Smat X) := sum_quad_vals_eq_matIp_S X A hAsym hAtr
  have hconst : 8 * μ^2 ≤ frameError X / 8 := by
    have habsα : |α| ≤ Real.sqrt (frameError X) := by
      rw [hαeq, frameError_eq_matIp_S X]
      have h := abs_matIp_le A (Smat X)
      rw [hnorm] at h
      simpa using h
    have hFnn : 0 ≤ frameError X := frameError_nonneg X
    have hαsq : α^2 ≤ frameError X := by
      have h2 : |α|^2 ≤ (Real.sqrt (frameError X))^2 :=
        pow_le_pow_left₀ (abs_nonneg α) habsα 2
      rw [sq_abs, Real.sq_sqrt hFnn] at h2
      exact h2
    dsimp [μ]
    nlinarith [hαsq]
  -- residual bound
  have hαsum : α = 8 * c0 + ⟪SX X, b⟫ := by
    dsimp [α]
    simp_rw [hu, hvals]
    rw [Finset.sum_add_distrib]
    have hsin : (∑ i : Fin 8, ⟪X i, b⟫) = ⟪SX X, b⟫ := sum_inner_X X b
    rw [hsin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have huc_inner : ∀ i : Fin 8, uc i = ⟪X i, b⟫ - ⟪SX X, b⟫ / 8 := by
    intro i
    dsimp [uc, u, μ]
    rw [hvals i, hαsum]
    ring
  have huc_sq : (∑ i : Fin 8, (uc i)^2) =
      ∑ i : Fin 8, (⟪X i, b⟫ - ⟪SX X, b⟫ / 8)^2 := by
    apply Finset.sum_congr rfl; intro i _
    rw [huc_inner i]
  have hgram : lambdaLow X * ‖b‖^2 ≤ ∑ i : Fin 8, (uc i)^2 := by
    rw [huc_sq]
    exact center_gram_lower_bound X hU b
  have hv_inner : (∑ i : Fin 8, (uc i)^2) = ⟪vvec, b⟫ := by
    have h1 : ⟪vvec, b⟫ = ∑ i : Fin 8, uc i * ⟪X i - (1/8 : ℝ) • SX X, b⟫ := by
      dsimp [vvec]
      rw [sum_inner]
      apply Finset.sum_congr rfl; intro i _
      rw [real_inner_smul_left]
    have h2 : ∀ i : Fin 8, ⟪X i - (1/8 : ℝ) • SX X, b⟫ = uc i := by
      intro i
      rw [huc_inner i]
      rw [inner_sub_left, real_inner_smul_left]
      ring
    rw [h1]
    apply Finset.sum_congr rfl; intro i _
    rw [h2 i]
    ring
  have hcs : (∑ i : Fin 8, (uc i)^2) ≤ ‖vvec‖ * ‖b‖ := by
    rw [hv_inner]
    exact (le_abs_self _).trans (abs_real_inner_le_norm vvec b)
  have hsnn : 0 ≤ ∑ i : Fin 8, (uc i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hres0 : (∑ i : Fin 8, (uc i)^2) ≤ ‖vvec‖^2 / lambdaLow X :=
    residual_bound_of_gram hlam hsnn hgram hcs
  have hv_bound : ‖vvec‖ ≤ mixedBound X := by
    dsimp [vvec, α, μ, uc]
    exact norm_vvec_le_mixedBound X hU A ⟨hAsym, hAtr⟩ hnorm u hu
  have hv2_bound : ‖vvec‖^2 ≤ (mixedBound X)^2 :=
    pow_le_pow_left₀ (norm_nonneg vvec) hv_bound 2
  have hres : (∑ i : Fin 8, (uc i)^2) ≤ (mixedBound X)^2 / lambdaLow X := by
    calc (∑ i : Fin 8, (uc i)^2) ≤ ‖vvec‖^2 / lambdaLow X := hres0
      _ ≤ (mixedBound X)^2 / lambdaLow X :=
        div_le_div_of_nonneg_right hv2_bound (le_of_lt hlam)
  rw [hquad, hsplit]
  linarith [hconst, hres]

-- ===== positivity of matIp and affineFull =====
lemma matIp_pos_of_ne_zero (A : Form3) (hA : A ≠ 0) : 0 < matIp A A := by
  have hnn : 0 ≤ matIp A A := matIp_nonneg A
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    apply hA
    funext i j
    unfold matIp at heq
    have hterm_nonneg : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ ∑ b : Fin 3, A a b * A a b := by
      intro a _
      exact Finset.sum_nonneg fun b _ => mul_self_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp heq.symm
    have hi := hall i (Finset.mem_univ i)
    have hb_nonneg : ∀ b ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ A i b * A i b :=
      fun b _ => mul_self_nonneg _
    have hbij := (Finset.sum_eq_zero_iff_of_nonneg hb_nonneg).mp hi j (Finset.mem_univ j)
    have hsq0 : A i j ^ 2 = 0 := by simpa [sq] using hbij
    exact sq_eq_zero_iff.mp hsq0

lemma affineFull_of_lambdaLow_pos (X : Points 8) (hU : UnitPoints X)
    (hlam : 0 < lambdaLow X) : affineFull X := by
  intro b c hbc
  have hsum : ⟪SX X, b⟫ = 8 * c := by
    rw [← sum_inner_X]
    simp only [hbc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hzero : (∑ i : Fin 8, (⟪X i, b⟫ - ⟪SX X, b⟫ / 8)^2) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rw [hbc i, hsum]
    ring
  have hbound := center_gram_lower_bound X hU b
  rw [hzero] at hbound
  have hbsq : ‖b‖^2 = 0 := by
    have hnonneg : 0 ≤ ‖b‖^2 := sq_nonneg _
    nlinarith [hlam, hbound, hnonneg]
  have hb : b = 0 := by
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp hbsq
  have hc : c = 0 := by
    have := hbc 0
    rw [hb] at this
    simpa using this.symm
  exact ⟨hb, hc⟩

-- scaling qact in its matrix argument
lemma inner_qact_smul_matrix (r : ℝ) (B : Form3) (x : E) :
    ⟪x, qact (fun i j => r * B i j) x⟫ = r * ⟪x, qact B x⟫ := by
  simp_rw [inner_qact_coords]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

end M417Work

open M417Work

theorem verifiedM417 (hM304 : M304) (hM121 : M121) : M417 := by
  intro X hX hlam
  have hU : UnitPoints X := hX.2
  have haff : affineFull X := affineFull_of_lambdaLow_pos X hU hlam
  obtain ⟨A1, hlin, hA1⟩ := hM304 8 (Or.inr rfl) X hU haff
  let A0 : Form3 := A1 0
  have hA0symtr : tracelessSym A0 := (hA1 0).1
  have hA0aff : ∃ (c : ℝ) (b : E), ∀ i, ⟪X i, qact A0 (X i)⟫ = c + ⟪X i, b⟫ :=
    (hA1 0).2.1
  have hA0ne : A0 ≠ 0 := by
    simpa [A0] using hlin.ne_zero (0 : Fin (9 - 8))
  have hm : 0 < matIp A0 A0 := matIp_pos_of_ne_zero A0 hA0ne
  let sfac : ℝ := Real.sqrt (matIp A0 A0)
  let cfac : ℝ := sfac⁻¹
  let A : Form3 := fun i j => cfac * A0 i j
  have hsfac_pos : 0 < sfac := Real.sqrt_pos.mpr hm
  have hsfac_ne : sfac ≠ 0 := ne_of_gt hsfac_pos
  obtain ⟨hA0asym, hA0atr⟩ := hA0symtr
  have hAsym : ∀ i j, A i j = A j i := by
    intro i j
    dsimp [A]
    rw [hA0asym i j]
  have hAtr : ∑ i : Fin 3, A i i = 0 := by
    dsimp [A]
    rw [← Finset.mul_sum, hA0atr, mul_zero]
  have hmatA : matIp A A = 1 := by
    have hscale : matIp A A = cfac^2 * matIp A0 A0 := by
      unfold matIp A
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hscale]
    dsimp [cfac, sfac]
    have hsq : (Real.sqrt (matIp A0 A0))^2 = matIp A0 A0 :=
      Real.sq_sqrt (le_of_lt hm)
    field_simp [hsfac_ne]
    nlinarith [hsq]
  have hnormA : (∑ i : Fin 3, ∑ j : Fin 3, (A i j)^2) = 1 := by
    have := hmatA
    unfold matIp at this
    simpa [sq] using this
  have haffA : ∃ (b : E) (c : ℝ), ∀ i : Fin 8,
      ⟪X i, qact A (X i)⟫ = c + ⟪X i, b⟫ := by
    obtain ⟨c0, b0, hv⟩ := hA0aff
    refine ⟨cfac • b0, cfac * c0, ?_⟩
    intro i
    have hq : qact A (X i) = cfac • qact A0 (X i) := by
      dsimp [A]
      ext a
      simp only [qact_coord, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hq]
    rw [real_inner_smul_right, hv i]
    rw [inner_smul_right]
    ring
  have hAffA : affineForm8 X A := ⟨⟨hAsym, hAtr⟩, hnormA, haffA⟩
  refine ⟨A, hAffA, ?_⟩
  exact quadEnergy_bound_of_affineForm8 X hU hlam A hAffA

end
end Sphere.Proofs
