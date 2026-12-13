import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M332Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private def horX (c s : ℝ) (k : Fin 8) : ℝ :=
  match k.1 with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | 4 => c
  | 5 => -s
  | 6 => -c
  | _ => s

private def horY (c s : ℝ) (k : Fin 8) : ℝ :=
  match k.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => s
  | 5 => c
  | 6 => -s
  | _ => -c

private def vertSign (k : Fin 8) : ℝ :=
  if k.1 < 4 then 1 else -1

private def canonSqGen (r z c s : ℝ) (k : Fin 8) : E :=
  xyz (r * horX c s k) (r * horY c s k) (vertSign k * z)

private noncomputable def canonSq (c s : ℝ) : Points 8 :=
  canonSqGen (Real.sqrt (2 / 3)) (1 / Real.sqrt 3) c s

private lemma horX_eq (c s : ℝ) :
    horX c s 0 = 1 ∧ horX c s 1 = 0 ∧ horX c s 2 = -1 ∧ horX c s 3 = 0 ∧
    horX c s 4 = c ∧ horX c s 5 = -s ∧ horX c s 6 = -c ∧ horX c s 7 = s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma horY_eq (c s : ℝ) :
    horY c s 0 = 0 ∧ horY c s 1 = 1 ∧ horY c s 2 = 0 ∧ horY c s 3 = -1 ∧
    horY c s 4 = s ∧ horY c s 5 = c ∧ horY c s 6 = -s ∧ horY c s 7 = -c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma vertSign_eq :
    vertSign 0 = 1 ∧ vertSign 1 = 1 ∧ vertSign 2 = 1 ∧ vertSign 3 = 1 ∧
    vertSign 4 = -1 ∧ vertSign 5 = -1 ∧ vertSign 6 = -1 ∧ vertSign 7 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [vertSign]

private lemma canonSq_eval_top (φ : ℝ) (j : Fin 4) :
    xyz (Real.sqrt (2 / 3) * Real.cos ((j.1 : ℝ) * (Real.pi / 2)))
        (Real.sqrt (2 / 3) * Real.sin ((j.1 : ℝ) * (Real.pi / 2)))
        ((1 : ℝ) / Real.sqrt 3) =
      canonSq (Real.cos φ) (Real.sin φ) ⟨j.1, by omega⟩ := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simp only [CharP.cast_eq_zero, zero_mul, Real.cos_zero, Real.sin_zero]
    change xyz (Real.sqrt (2 / 3) * 1) (Real.sqrt (2 / 3) * 0) (1 / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 0)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 0)
          (vertSign 0 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).1, (horY_eq _ _).1, vertSign_eq.1, one_mul]
  · simp only [Nat.cast_one, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]
    change xyz (Real.sqrt (2 / 3) * 0) (Real.sqrt (2 / 3) * 1) (1 / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 1)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 1)
          (vertSign 1 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.1, (horY_eq _ _).2.1, vertSign_eq.2.1, one_mul]
  · simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    change xyz (Real.sqrt (2 / 3) * -1) (Real.sqrt (2 / 3) * 0) (1 / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 2)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 2)
          (vertSign 2 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.2.1, (horY_eq _ _).2.2.1, vertSign_eq.2.2.1, one_mul]
  · simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_pi, neg_zero]
    change xyz (Real.sqrt (2 / 3) * 0) (Real.sqrt (2 / 3) * -1) (1 / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 3)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 3)
          (vertSign 3 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.2.2.1, (horY_eq _ _).2.2.2.1, vertSign_eq.2.2.2.1, one_mul]

private lemma canonSq_eval_bot (φ : ℝ) (j : Fin 4) :
    xyz (Real.sqrt (2 / 3) * Real.cos ((j.1 : ℝ) * (Real.pi / 2) + φ))
        (Real.sqrt (2 / 3) * Real.sin ((j.1 : ℝ) * (Real.pi / 2) + φ))
        ((-1 : ℝ) / Real.sqrt 3) =
      canonSq (Real.cos φ) (Real.sin φ) ⟨j.1 + 4, by omega⟩ := by
  have hdiv : (-1 : ℝ) / Real.sqrt 3 = -1 * (1 / Real.sqrt 3) := by ring
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simp only [CharP.cast_eq_zero, zero_mul, zero_add]
    change xyz (Real.sqrt (2 / 3) * Real.cos φ) (Real.sqrt (2 / 3) * Real.sin φ)
        ((-1 : ℝ) / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 4)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 4)
          (vertSign 4 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.2.2.2.1, (horY_eq _ _).2.2.2.2.1, vertSign_eq.2.2.2.2.1, hdiv]
  · simp only [Nat.cast_one, one_mul]
    rw [add_comm (Real.pi / 2) φ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    change xyz (Real.sqrt (2 / 3) * -Real.sin φ) (Real.sqrt (2 / 3) * Real.cos φ)
        ((-1 : ℝ) / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 5)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 5)
          (vertSign 5 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.2.2.2.2.1, (horY_eq _ _).2.2.2.2.2.1, vertSign_eq.2.2.2.2.2.1, hdiv]
  · simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (Real.pi / 2) + φ = φ + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
    change xyz (Real.sqrt (2 / 3) * -Real.cos φ) (Real.sqrt (2 / 3) * -Real.sin φ)
        ((-1 : ℝ) / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 6)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 6)
          (vertSign 6 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.2.2.2.2.2.1, (horY_eq _ _).2.2.2.2.2.2.1, vertSign_eq.2.2.2.2.2.2.1, hdiv]
  · simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) * (Real.pi / 2) + φ = (φ + Real.pi) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, neg_neg]
    change xyz (Real.sqrt (2 / 3) * Real.sin φ) (Real.sqrt (2 / 3) * -Real.cos φ)
        ((-1 : ℝ) / Real.sqrt 3) =
      xyz (Real.sqrt (2 / 3) * horX (Real.cos φ) (Real.sin φ) 7)
          (Real.sqrt (2 / 3) * horY (Real.cos φ) (Real.sin φ) 7)
          (vertSign 7 * (1 / Real.sqrt 3))
    rw [(horX_eq _ _).2.2.2.2.2.2.2, (horY_eq _ _).2.2.2.2.2.2.2, vertSign_eq.2.2.2.2.2.2.2, hdiv]

private lemma canonSq_mem_range (φ : ℝ) (k : Fin 8) :
    ∃ (j : Fin 4) (h : ℝ), Sign h ∧
      canonSq (Real.cos φ) (Real.sin φ) k =
        xyz (Real.sqrt (2 / 3) * Real.cos ((j.1 : ℝ) * (Real.pi / 2) + if h = 1 then 0 else φ))
            (Real.sqrt (2 / 3) * Real.sin ((j.1 : ℝ) * (Real.pi / 2) + if h = 1 then 0 else φ))
            (h / Real.sqrt 3) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases k with ⟨k, hk⟩
  interval_cases k
  · refine ⟨0, 1, Or.inl rfl, ?_⟩
    simp only [↓reduceIte, add_zero]
    exact (canonSq_eval_top φ 0).symm
  · refine ⟨1, 1, Or.inl rfl, ?_⟩
    simp only [↓reduceIte, add_zero]
    exact (canonSq_eval_top φ 1).symm
  · refine ⟨2, 1, Or.inl rfl, ?_⟩
    simp only [↓reduceIte, add_zero]
    exact (canonSq_eval_top φ 2).symm
  · refine ⟨3, 1, Or.inl rfl, ?_⟩
    simp only [↓reduceIte, add_zero]
    exact (canonSq_eval_top φ 3).symm
  · refine ⟨0, -1, Or.inr rfl, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (canonSq_eval_bot φ 0).symm
  · refine ⟨1, -1, Or.inr rfl, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (canonSq_eval_bot φ 1).symm
  · refine ⟨2, -1, Or.inr rfl, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (canonSq_eval_bot φ 2).symm
  · refine ⟨3, -1, Or.inr rfl, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (canonSq_eval_bot φ 3).symm

private lemma sum_canon_fun (c s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    ∑ i : Fin 8, f (horX c s i) (horY c s i) (vertSign i) =
      f 1 0 1 + f 0 1 1 + f (-1) 0 1 + f 0 (-1) 1 +
      f c s (-1) + f (-s) c (-1) + f (-c) (-s) (-1) + f s (-c) (-1) := by
  rw [Fin.sum_univ_eight]
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := horX_eq c s
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩ := horY_eq c s
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := vertSign_eq
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
      hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]

private def evalCoord (r z : ℝ) (a : Fin 3) (x y v : ℝ) : ℝ :=
  match a with
  | 0 => r * x
  | 1 => r * y
  | 2 => v * z

private lemma canonSqGen_coord (r z c s : ℝ) (k : Fin 8) (a : Fin 3) :
    (canonSqGen r z c s k).ofLp a =
      evalCoord r z a (horX c s k) (horY c s k) (vertSign k) := by
  fin_cases a <;> rfl

private lemma canonSqGen_design3 (r z c s : ℝ) (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3)
    (hcs : c ^ 2 + s ^ 2 = 1) : Design3 (canonSqGen r z c s) := by
  have hcent : Centered (canonSqGen r z c s) := by
    ext a
    change ∑ i : Fin 8, (canonSqGen r z c s i).ofLp a = 0
    simp_rw [canonSqGen_coord]
    rw [sum_canon_fun c s (fun x y v => evalCoord r z a x y v)]
    fin_cases a <;> dsimp only [evalCoord] <;> ring
  have hdiag (a : Fin 3) :
      ∑ i : Fin 8, (canonSqGen r z c s i).ofLp a * (canonSqGen r z c s i).ofLp a =
        (8 : ℝ) / 3 := by
    simp_rw [canonSqGen_coord]
    rw [sum_canon_fun c s (fun x y v => evalCoord r z a x y v * evalCoord r z a x y v)]
    fin_cases a <;> dsimp only [evalCoord]
    · calc (r * 1) * (r * 1) + (r * 0) * (r * 0) + (r * -1) * (r * -1) + (r * 0) * (r * 0) +
          (r * c) * (r * c) + (r * -s) * (r * -s) + (r * -c) * (r * -c) + (r * s) * (r * s)
          = 2 * r ^ 2 * (c ^ 2 + s ^ 2) + 2 * r ^ 2 := by ring
        _ = 2 * (2 / 3) * 1 + 2 * (2 / 3) := by rw [hr2, hcs]
        _ = 8 / 3 := by norm_num
    · calc (r * 0) * (r * 0) + (r * 1) * (r * 1) + (r * 0) * (r * 0) + (r * -1) * (r * -1) +
          (r * s) * (r * s) + (r * c) * (r * c) + (r * -s) * (r * -s) + (r * -c) * (r * -c)
          = 2 * r ^ 2 * (c ^ 2 + s ^ 2) + 2 * r ^ 2 := by ring
        _ = 2 * (2 / 3) * 1 + 2 * (2 / 3) := by rw [hr2, hcs]
        _ = 8 / 3 := by norm_num
    · calc (1 * z) * (1 * z) + (1 * z) * (1 * z) + (1 * z) * (1 * z) + (1 * z) * (1 * z) +
          (-1 * z) * (-1 * z) + (-1 * z) * (-1 * z) + (-1 * z) * (-1 * z) + (-1 * z) * (-1 * z)
          = 8 * z ^ 2 := by ring
        _ = 8 * (1 / 3) := by rw [hz2]
        _ = 8 / 3 := by norm_num
  have hoff (a b : Fin 3) (hab : a ≠ b) :
      ∑ i : Fin 8, (canonSqGen r z c s i).ofLp a * (canonSqGen r z c s i).ofLp b = 0 := by
    simp_rw [canonSqGen_coord]
    rw [sum_canon_fun c s (fun x y v => evalCoord r z a x y v * evalCoord r z b x y v)]
    fin_cases a <;> fin_cases b <;> dsimp only [evalCoord]
    all_goals first | exact absurd rfl hab | ring
  have hdes2 : ∀ a b : Fin 3,
      ∑ i : Fin 8, (canonSqGen r z c s i).ofLp a * (canonSqGen r z c s i).ofLp b =
        if a = b then (8 : ℝ) / 3 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact hdiag a
    · simp only [hab, ↓reduceIte]; exact hoff a b hab
  have hid : 2 * r ^ 2 * z - 2 * r ^ 2 * z * (c ^ 2 + s ^ 2) = 0 := by rw [hcs]; ring
  have h3 : ∀ a b c' : Fin 3,
      ∑ i : Fin 8, (canonSqGen r z c s i).ofLp a * (canonSqGen r z c s i).ofLp b *
        (canonSqGen r z c s i).ofLp c' = 0 := by
    intro a b c'
    simp_rw [canonSqGen_coord]
    rw [sum_canon_fun c s (fun x y v =>
      evalCoord r z a x y v * evalCoord r z b x y v * evalCoord r z c' x y v)]
    fin_cases a <;> fin_cases b <;> fin_cases c' <;> dsimp only [evalCoord]
    all_goals
      first
      | ring1
      | exact (by ring : _ = 2 * r ^ 2 * z - 2 * r ^ 2 * z * (c ^ 2 + s ^ 2)).trans hid
  exact ⟨⟨hcent, hdes2⟩, h3⟩

private lemma hor_norm_sq (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (k : Fin 8) :
    horX c s k ^ 2 + horY c s k ^ 2 = 1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> simp [horX, horY]
  all_goals linarith

private lemma canonSqGen_coords (r z c s : ℝ) (k : Fin 8) :
    (canonSqGen r z c s k).ofLp 0 = r * horX c s k ∧
    (canonSqGen r z c s k).ofLp 1 = r * horY c s k ∧
    (canonSqGen r z c s k).ofLp 2 = vertSign k * z :=
  ⟨rfl, rfl, rfl⟩

private lemma hor_dot_top_nonpos (c s : ℝ) (i j : Fin 8) (hi4 : i.1 < 4) (hj4 : j.1 < 4) (hij : i < j) :
    horX c s i * horX c s j + horY c s i * horY c s j ≤ 0 := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp only [Fin.lt_def] at hij <;> try omega
  all_goals
    simp only [horX, horY]
    norm_num

private lemma hor_dot_bot_nonpos (c s : ℝ) (i j : Fin 8) (hi4 : ¬i.1 < 4) (hj4 : ¬j.1 < 4) (hij : i < j) :
    horX c s i * horX c s j + horY c s i * horY c s j ≤ 0 := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp only [Fin.lt_def] at hij <;> try omega
  all_goals
    simp only [horX, horY]
    first | linarith | nlinarith [sq_nonneg c, sq_nonneg s]

private lemma canonSqGen_inner_lt (r z c s : ℝ) (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3)
    (hcs : c ^ 2 + s ^ 2 = 1) (i j : Fin 8) (hij : i < j) :
    ⟪canonSqGen r z c s i, canonSqGen r z c s j⟫ ≤ 1 / 3 := by
  have hi_c := canonSqGen_coords r z c s i
  have hj_c := canonSqGen_coords r z c s j
  rw [inner_eq_sum_fin3, Fin.sum_univ_three, hi_c.1, hi_c.2.1, hi_c.2.2,
    hj_c.1, hj_c.2.1, hj_c.2.2]
  have hrewrite :
      (r * horX c s i) * (r * horX c s j) + (r * horY c s i) * (r * horY c s j) +
          (vertSign i * z) * (vertSign j * z) =
        (2 / 3 : ℝ) * (horX c s i * horX c s j + horY c s i * horY c s j) +
          (vertSign i * vertSign j) * (1 / 3 : ℝ) := by
    calc (r * horX c s i) * (r * horX c s j) + (r * horY c s i) * (r * horY c s j) +
          (vertSign i * z) * (vertSign j * z)
        = r ^ 2 * (horX c s i * horX c s j + horY c s i * horY c s j) +
            (vertSign i * vertSign j) * z ^ 2 := by ring
      _ = (2 / 3 : ℝ) * (horX c s i * horX c s j + horY c s i * horY c s j) +
            (vertSign i * vertSign j) * (1 / 3 : ℝ) := by rw [hr2, hz2]
  rw [hrewrite]
  by_cases hi4 : i.1 < 4
  · by_cases hj4 : j.1 < 4
    · have hdot := hor_dot_top_nonpos c s i j hi4 hj4 hij
      have hvs : vertSign i * vertSign j = 1 := by simp [vertSign, hi4, hj4]
      rw [hvs]; linarith
    · have hdot : horX c s i * horX c s j + horY c s i * horY c s j ≤ 1 := by
        nlinarith [hor_norm_sq c s hcs i, hor_norm_sq c s hcs j,
          sq_nonneg (horX c s i - horX c s j), sq_nonneg (horY c s i - horY c s j)]
      have hvs : vertSign i * vertSign j = -1 := by simp [vertSign, hi4, hj4]
      rw [hvs]; linarith
  · have hj4 : ¬j.1 < 4 := fun h => hi4 (lt_trans (Fin.lt_def.mp hij) h)
    have hdot := hor_dot_bot_nonpos c s i j hi4 hj4 hij
    have hvs : vertSign i * vertSign j = 1 := by simp [vertSign, hi4, hj4]
    rw [hvs]; linarith

private lemma canonSqGen_maxEq (r z c s : ℝ) (hr2 : r ^ 2 = 2 / 3) (hz2 : z ^ 2 = 1 / 3)
    (hcs : c ^ 2 + s ^ 2 = 1) : MaxEq (canonSqGen r z c s) (1 / 3) := by
  refine ⟨canonSqGen_inner_lt r z c s hr2 hz2 hcs, ?_⟩
  refine ⟨0, 1, by decide, ?_⟩
  have h0 := canonSqGen_coords r z c s 0
  have h1 := canonSqGen_coords r z c s 1
  rw [inner_eq_sum_fin3, Fin.sum_univ_three, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2]
  rw [(horX_eq _ _).1, (horX_eq _ _).2.1, (horY_eq _ _).1, (horY_eq _ _).2.1,
    vertSign_eq.1, vertSign_eq.2.1]
  have hval : (r * 1) * (r * 0) + (r * 0) * (r * 1) + (1 * z) * (1 * z) = 1 / 3 := by
    calc (r * 1) * (r * 0) + (r * 0) * (r * 1) + (1 * z) * (1 * z) = z ^ 2 := by ring
      _ = 1 / 3 := hz2
  rw [hval]

private lemma design3_of_orth_perm (X Y : Points 8) (Q : O) (σ : Equiv.Perm (Fin 8))
    (hmap : ∀ i : Fin 8, Q (X i) = Y (σ i)) (hY : Design3 Y) :
    Design3 X := by
  rcases hY with ⟨⟨hcentY, hdes2Y⟩, h3Y⟩
  let e : Fin 3 → E := fun a => WithLp.toLp 2 (Pi.single a (1 : ℝ))
  let v : Fin 3 → E := fun a => Q (e a)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [inner_eq_sum_fin3]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte, e]
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [hka]
      · simp
    · simp only [h, ↓reduceIte, e]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hka : k = a
      · subst hka; simp [Ne.symm h]
      · simp [hka]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    have hq : ⟪Q (e a), Q (e b)⟫ = ⟪e a, e b⟫ := Q.inner_map_map (e a) (e b)
    rw [hq]
    exact (orthonormal_iff_ite.mp he_ortho) a b
  have hcoord (i : Fin 8) (a : Fin 3) : (X i).ofLp a = ⟪Y (σ i), v a⟫ := by
    have hx : (X i).ofLp a = ⟪X i, e a⟫ := by
      rw [inner_eq_sum_fin3]
      rw [Finset.sum_eq_single a]
      · simp [e]
      · intro k _ hka; simp [e, hka]
      · simp
    rw [hx, ← Q.inner_map_map (X i) (e a), hmap i]
  have hcentX : Centered X := by
    have hQcent : Q (∑ i : Fin 8, X i) = 0 := by
      rw [map_sum]
      calc ∑ i : Fin 8, Q (X i) = ∑ i : Fin 8, Y (σ i) :=
            Finset.sum_congr rfl fun i _ => hmap i
        _ = ∑ j : Fin 8, Y j := Equiv.sum_comp σ Y
        _ = 0 := hcentY
    exact Q.injective (hQcent.trans (map_zero Q).symm)
  have hdes2X : ∀ a b : Fin 3,
      ∑ i : Fin 8, (X i).ofLp a * (X i).ofLp b = if a = b then (8 : ℝ) / 3 else 0 := by
    intro a b
    simp_rw [hcoord]
    rw [Equiv.sum_comp σ (fun j => ⟪Y j, v a⟫ * ⟪Y j, v b⟫)]
    have hexp : ∀ j : Fin 8, ⟪Y j, v a⟫ * ⟪Y j, v b⟫ =
        ∑ p : Fin 3, ∑ q : Fin 3, (v a).ofLp p * (v b).ofLp q * ((Y j).ofLp p * (Y j).ofLp q) := by
      intro j
      rw [inner_eq_sum_fin3, inner_eq_sum_fin3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have h1 : (∑ p : Fin 3, ∑ j : Fin 8, ∑ q : Fin 3,
        (v a).ofLp p * (v b).ofLp q * ((Y j).ofLp p * (Y j).ofLp q)) =
        ∑ p : Fin 3, ∑ q : Fin 3,
          (v a).ofLp p * (v b).ofLp q * (∑ j : Fin 8, (Y j).ofLp p * (Y j).ofLp q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]
    rw [h1]
    have h2 : (∑ p : Fin 3, ∑ q : Fin 3,
        (v a).ofLp p * (v b).ofLp q * (∑ j : Fin 8, (Y j).ofLp p * (Y j).ofLp q)) =
        ((8 : ℝ) / 3) * ⟪v a, v b⟫ := by
      rw [inner_eq_sum_fin3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · have hp := hdes2Y p p
        simp only [↓reduceIte] at hp
        rw [hp]
        ring
      · intro q _ hqp
        have hq := hdes2Y p q
        simp only [hqp.symm, ↓reduceIte] at hq
        rw [hq, mul_zero]
      · simp
    rw [h2]
    have hvab := (orthonormal_iff_ite.mp hv_ortho) a b
    by_cases h : a = b
    · simp only [h, ↓reduceIte] at hvab ⊢
      rw [hvab, mul_one]
    · simp only [h, ↓reduceIte] at hvab ⊢
      rw [hvab, mul_zero]
  have h3X : ∀ a b c : Fin 3,
      ∑ i : Fin 8, (X i).ofLp a * (X i).ofLp b * (X i).ofLp c = 0 := by
    intro a b c
    simp_rw [hcoord]
    rw [Equiv.sum_comp σ (fun j => ⟪Y j, v a⟫ * ⟪Y j, v b⟫ * ⟪Y j, v c⟫)]
    have hexp : ∀ j : Fin 8, ⟪Y j, v a⟫ * ⟪Y j, v b⟫ * ⟪Y j, v c⟫ =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          (v a).ofLp p * (v b).ofLp q * (v c).ofLp r *
            ((Y j).ofLp p * (Y j).ofLp q * (Y j).ofLp r) := by
      intro j
      have h2 : ⟪Y j, v a⟫ * ⟪Y j, v b⟫ =
          ∑ p : Fin 3, ∑ q : Fin 3, (v a).ofLp p * (v b).ofLp q * ((Y j).ofLp p * (Y j).ofLp q) := by
        rw [inner_eq_sum_fin3, inner_eq_sum_fin3, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [h2, inner_eq_sum_fin3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.mul_sum, h3Y p q r, mul_zero]
  exact ⟨⟨hcentX, hdes2X⟩, h3X⟩

end M332Work
open M332Work

theorem verifiedM332 : M332 := by
  intro X hconfig hsq
  rcases hsq with ⟨Q, φ, _, _, hrange⟩
  let r := Real.sqrt (2 / 3)
  let z := 1 / Real.sqrt 3
  let c := Real.cos φ
  let s := Real.sin φ
  have hr2 : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hz2 : z ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  let Y : Points 8 := canonSq c s
  have hY_def : Y = canonSqGen r z c s := rfl
  have hrangeY : Set.range Y = Set.range (fun i => Q (X i)) := by
    rw [hrange]
    ext p
    constructor
    · rintro ⟨k, rfl⟩
      exact canonSq_mem_range φ k
    · rintro ⟨j, h, hh, rfl⟩
      rcases hh with rfl | rfl
      · refine ⟨⟨j.1, by omega⟩, ?_⟩
        simpa only [↓reduceIte, add_zero] using (canonSq_eval_top φ j).symm
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        refine ⟨⟨j.1 + 4, by omega⟩, ?_⟩
        simpa only [hne, ↓reduceIte] using (canonSq_eval_bot φ j).symm
  have hmem (i : Fin 8) : ∃ k : Fin 8, Y k = Q (X i) := by
    have : Q (X i) ∈ Set.range Y := by rw [hrangeY]; exact ⟨i, rfl⟩
    exact this
  let f : Fin 8 → Fin 8 := fun i => Classical.choose (hmem i)
  have hf_spec (i : Fin 8) : Y (f i) = Q (X i) := Classical.choose_spec (hmem i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hq : Q (X i) = Q (X j) := by rw [← hf_spec i, ← hf_spec j, hij]
    exact hconfig.1 (Q.injective hq)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f hf_bij
  have hmap (i : Fin 8) : Q (X i) = Y (σ i) := (hf_spec i).symm
  have hdesY : Design3 Y := by rw [hY_def]; exact canonSqGen_design3 r z c s hr2 hz2 hcs
  have hmaxY : MaxEq Y (1 / 3) := by rw [hY_def]; exact canonSqGen_maxEq r z c s hr2 hz2 hcs
  refine ⟨design3_of_orth_perm X Y Q σ hmap hdesY, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hinner : ⟪X i, X j⟫ = ⟪Y (σ i), Y (σ j)⟫ := by
      rw [← Q.inner_map_map (X i) (X j), hmap i, hmap j]
    rw [hinner]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hlt
    · exact hmaxY.1 (σ i) (σ j) hlt
    · rw [real_inner_comm]
      exact hmaxY.1 (σ j) (σ i) hlt
  · obtain ⟨k0, k1, hk01, hy⟩ := hmaxY.2
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hk01.ne) with hlt | hlt
    · refine ⟨σ.symm k0, σ.symm k1, hlt, ?_⟩
      rw [← Q.inner_map_map (X (σ.symm k0)) (X (σ.symm k1)), hmap, hmap]
      simpa using hy
    · refine ⟨σ.symm k1, σ.symm k0, hlt, ?_⟩
      rw [← Q.inner_map_map (X (σ.symm k1)) (X (σ.symm k0)), hmap, hmap, real_inner_comm]
      simpa using hy

end Sphere.Proofs
