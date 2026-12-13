import SphereTasks.Part6

namespace Sphere.Work.M603
open Sphere.Tasks
open scoped BigOperators

def H_num : List ℤ := [9007165247442086, 9008189640473878, 8991327002498940, 9012013653216584, 9364826217321508, 9009556754782486, 6029807146928236, 6599073608361906, 16824134908684160, 20505166873647852, 8480895580225569]
def H_den : ℤ := 18014398509481984

noncomputable def poly1D (cs : List ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * t ^ k

noncomputable def H_val (t : ℝ) : ℝ := poly1D H_num t / (H_den : ℝ)

def p_num : List ℤ := [68014597812, -2048786063584, 33725275949876, -41373301435288, -705625128209848, 710538925078044, 5959499215708500, -1138532922867340, -20450122600644508, -7362063929927384, 24048542586844566, 16961791160451138]

def mulStep (a b : ℤ) (xs : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (xs.map (a * ·) ++ [0]) (0 :: xs.map (b * ·))

def repMulStep (a b : ℤ) : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | k + 1, xs => mulStep a b (repMulStep a b k xs)

def bernPolyAux (denI : ℕ) (la lb : ℤ) (deg : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => List.replicate (deg + 1) 0
  | i, c :: cs =>
    let cur := repMulStep (denI : ℤ) (denI : ℤ) (deg - i) (repMulStep la lb i [c])
    List.zipWith (· + ·) cur (bernPolyAux denI la lb deg (i + 1) cs)

def bernPoly (p : List ℤ) (denI la lb : ℤ) : List ℤ :=
  bernPolyAux denI.toNat la lb (p.length - 1) 0 p

def minorantIntervals : List (ℤ × ℤ) := [(-1152, -848), (-848, -544), (-544, 64), (64, 216), (216, 368), (368, 672), (672, 710), (710, 729), (729, 748), (748, 824), (824, 976), (976, 1280)]

def intervalOK (p : List ℤ) (denI la lb : ℤ) : Bool :=
  decide (la < lb) && (bernPoly p denI la lb).all (fun c => decide (0 ≤ c))

def allIntervalsOK (p : List ℤ) (denI : ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | (la, lb) :: rest => intervalOK p denI la lb && allIntervalsOK p denI rest

private theorem iv_ok_0 : intervalOK p_num 1280 (-1152) (-848) = true := by decide
private theorem iv_ok_1 : intervalOK p_num 1280 (-848) (-544) = true := by decide
private theorem iv_ok_2 : intervalOK p_num 1280 (-544) 64 = true := by decide
private theorem iv_ok_3 : intervalOK p_num 1280 64 216 = true := by decide
private theorem iv_ok_4 : intervalOK p_num 1280 216 368 = true := by decide
private theorem iv_ok_5 : intervalOK p_num 1280 368 672 = true := by decide
private theorem iv_ok_6 : intervalOK p_num 1280 672 710 = true := by decide
private theorem iv_ok_7 : intervalOK p_num 1280 710 729 = true := by decide
private theorem iv_ok_8 : intervalOK p_num 1280 729 748 = true := by decide
private theorem iv_ok_9 : intervalOK p_num 1280 748 824 = true := by decide
private theorem iv_ok_10 : intervalOK p_num 1280 824 976 = true := by decide
private theorem iv_ok_11 : intervalOK p_num 1280 976 1280 = true := by decide

private theorem minorant_check_ok :
    allIntervalsOK p_num 1280 minorantIntervals = true := by
  simp only [allIntervalsOK, minorantIntervals, iv_ok_0, iv_ok_1, iv_ok_2, iv_ok_3, iv_ok_4, iv_ok_5,
    iv_ok_6, iv_ok_7, iv_ok_8, iv_ok_9, iv_ok_10, iv_ok_11, Bool.and_self]

noncomputable def homEval (u v : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) * v ^ cs.length + u * homEval u v cs

lemma homEval_singleton (u v : ℝ) (c : ℤ) : homEval u v [c] = (c : ℝ) := by
  simp [homEval]

lemma homEval_zero_cons (u v : ℝ) (xs : List ℤ) :
    homEval u v (0 :: xs) = u * homEval u v xs := by
  simp [homEval]

lemma homEval_append_zero (u v : ℝ) : ∀ xs : List ℤ,
    homEval u v (xs ++ [0]) = v * homEval u v xs
  | [] => by simp [homEval]
  | x :: xs => by
    simp only [List.cons_append, homEval, List.length_append, List.length_cons, List.length_nil]
    rw [homEval_append_zero u v xs, pow_succ]
    ring

lemma homEval_map_mul (u v : ℝ) (k : ℤ) : ∀ xs : List ℤ,
    homEval u v (xs.map (k * ·)) = (k : ℝ) * homEval u v xs
  | [] => by simp [homEval]
  | x :: xs => by
    simp only [List.map_cons, homEval, List.length_map]
    rw [homEval_map_mul u v k xs]; push_cast; ring

lemma homEval_zipAdd (u v : ℝ) : ∀ xs ys : List ℤ, xs.length = ys.length →
    homEval u v (List.zipWith (· + ·) xs ys) = homEval u v xs + homEval u v ys
  | [], [], _ => by simp [homEval]
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    have hzl : (List.zipWith (· + ·) xs ys).length = xs.length := by simp [h]
    simp only [List.zipWith_cons_cons, homEval, hzl, h]
    rw [homEval_zipAdd u v xs ys h]; push_cast; ring

lemma mulStep_len (a b : ℤ) (xs : List ℤ) : (mulStep a b xs).length = xs.length + 1 := by
  simp [mulStep]

lemma repMulStep_len (a b : ℤ) : ∀ k xs, (repMulStep a b k xs).length = xs.length + k
  | 0, xs => rfl
  | k + 1, xs => by simp only [repMulStep, mulStep_len, repMulStep_len]; omega

lemma bernPolyAux_len (denI : ℕ) (la lb : ℤ) (deg : ℕ) : ∀ i cs,
    i + cs.length = deg + 1 →
    (bernPolyAux denI la lb deg i cs).length = deg + 1
  | _, [], _ => by simp [bernPolyAux]
  | i, c :: cs, h => by
    simp only [List.length_cons] at h
    have ih := bernPolyAux_len denI la lb deg (i + 1) cs (by omega)
    have hl : (repMulStep (denI : ℤ) (denI : ℤ) (deg - i) (repMulStep la lb i [c])).length = deg + 1 := by
      simp only [repMulStep_len, List.length_singleton]; omega
    simp only [bernPolyAux, List.length_zipWith, ih, hl, min_self]

lemma homEval_mulStep (u v : ℝ) (a b : ℤ) (xs : List ℤ) :
    homEval u v (mulStep a b xs) = ((a : ℝ) * v + (b : ℝ) * u) * homEval u v xs := by
  unfold mulStep
  have hl : (xs.map (a * ·) ++ [0]).length = (0 :: xs.map (b * ·)).length := by simp
  rw [homEval_zipAdd u v _ _ hl, homEval_append_zero, homEval_zero_cons, homEval_map_mul, homEval_map_mul]
  ring

lemma homEval_repMulStep (u v : ℝ) (a b : ℤ) : ∀ k xs,
    homEval u v (repMulStep a b k xs) = ((a : ℝ) * v + (b : ℝ) * u) ^ k * homEval u v xs
  | 0, xs => by simp [repMulStep]
  | k + 1, xs => by
    simp only [repMulStep, homEval_mulStep, homEval_repMulStep u v a b k xs, pow_succ]
    ring

lemma homEval_rep_replicate (u v : ℝ) : ∀ n, homEval u v (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, homEval, homEval_rep_replicate u v n]

lemma homEval_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : ∀ xs : List ℤ,
    xs.all (fun c => decide (0 ≤ c)) = true → 0 ≤ homEval u v xs
  | [], _ => by simp [homEval]
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [homEval]
    have hx : (0 : ℝ) ≤ x := by exact_mod_cast h.1
    exact add_nonneg (mul_nonneg hx (pow_nonneg hv _)) (mul_nonneg hu (homEval_nonneg hu hv xs h.2))

lemma homEval_bernPolyAux (u v : ℝ) (denI : ℕ) (la lb : ℤ) (deg : ℕ) : ∀ i (cs : List ℤ),
    i + cs.length = deg + 1 →
    homEval u v (bernPolyAux denI la lb deg i cs) =
      ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) *
        ((la : ℝ) * v + (lb : ℝ) * u) ^ (i + k) *
        ((denI : ℝ) * (v + u)) ^ (deg - (i + k))
  | i, [], _ => by simp [bernPolyAux, homEval_rep_replicate]
  | i, c :: cs, h => by
    simp only [List.length_cons] at h
    have ih := homEval_bernPolyAux u v denI la lb deg (i + 1) cs (by omega)
    have hl1 : (repMulStep (denI : ℤ) (denI : ℤ) (deg - i) (repMulStep la lb i [c])).length = deg + 1 := by
      simp only [repMulStep_len, List.length_singleton]; omega
    have hl2 := bernPolyAux_len denI la lb deg (i + 1) cs (by omega)
    simp only [bernPolyAux]
    rw [homEval_zipAdd u v _ _ (hl1.trans hl2.symm), ih]
    rw [homEval_repMulStep, homEval_repMulStep, homEval_singleton]
    rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hi1 : i + 1 + k = i + (k + 1) := by omega
      rw [hi1]; rfl
    · rw [Nat.add_zero]; push_cast; ring

lemma poly1D_nonneg_of_intervalOK {p : List ℤ} (hp : p ≠ []) {denI la lb : ℤ}
    (hden : 0 < denI) (hok : intervalOK p denI la lb = true) {t : ℝ}
    (ht_lo : (la : ℝ) ≤ (denI : ℝ) * t) (ht_hi : (denI : ℝ) * t ≤ (lb : ℝ)) :
    0 ≤ poly1D p t := by
  simp only [intervalOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  set v : ℝ := (lb : ℝ) - (denI : ℝ) * t
  set u : ℝ := (denI : ℝ) * t - (la : ℝ)
  have hv0 : 0 ≤ v := sub_nonneg.mpr ht_hi
  have hu0 : 0 ≤ u := sub_nonneg.mpr ht_lo
  have hnonneg : 0 ≤ homEval u v (bernPoly p denI la lb) := homEval_nonneg hu0 hv0 _ hok.2
  have hdeg : 0 + p.length = (p.length - 1) + 1 := by
    have : 1 ≤ p.length := List.length_pos_of_ne_nil hp; omega
  have heq := homEval_bernPolyAux u v denI.toNat la lb (p.length - 1) 0 p hdeg
  unfold bernPoly at hnonneg
  have hnatN : (denI.toNat : ℝ) = (denI : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
  have h_lin1 : (la : ℝ) * v + (lb : ℝ) * u = ((lb : ℝ) - la) * (denI : ℝ) * t := by
    simp only [u, v]; ring
  have h_lin2 : (denI.toNat : ℝ) * (v + u) = ((lb : ℝ) - la) * (denI : ℝ) := by
    rw [hnatN]; simp only [u, v]; ring
  rw [heq, h_lin1, h_lin2] at hnonneg
  have h_sum_eq : ∑ k ∈ Finset.range p.length, (p.getD k 0 : ℝ) *
        ((((lb : ℝ) - la) * (denI : ℝ) * t)) ^ (0 + k) *
        (((lb : ℝ) - la) * (denI : ℝ)) ^ ((p.length - 1) - (0 + k)) =
      (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1) * poly1D p t := by
    unfold poly1D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ p.length - 1 := by omega
    rw [Nat.zero_add]
    calc _
        = (p.getD k 0 : ℝ) * t ^ k * ((((lb : ℝ) - la) * (denI : ℝ)) ^ k *
          (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1 - k)) := by rw [mul_pow]; ring
      _ = (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1) * ((p.getD k 0 : ℝ) * t ^ k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]; ring
  rw [h_sum_eq] at hnonneg
  have hpos_den : 0 < (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1) := by
    have h1 : (0 : ℝ) < (lb : ℝ) - la := by exact_mod_cast (by omega : 0 < lb - la)
    have h2 : (0 : ℝ) < denI := by exact_mod_cast hden
    positivity
  exact (mul_nonneg_iff_of_pos_left hpos_den).mp hnonneg

lemma poly1D_nonneg_of_intervals {p : List ℤ} (hp : p ≠ []) {denI : ℤ} (hden : 0 < denI) :
    ∀ ivs : List (ℤ × ℤ), allIntervalsOK p denI ivs = true →
      ∀ {t : ℝ}, (∃ ab ∈ ivs, (ab.1 : ℝ) ≤ (denI : ℝ) * t ∧ (denI : ℝ) * t ≤ ab.2) →
      0 ≤ poly1D p t
  | [], _, _, ⟨_, hmem, _⟩ => by simp at hmem
  | (la, lb) :: rest, hok, t, ⟨ab, hmem, ht⟩ => by
    simp only [allIntervalsOK, Bool.and_eq_true] at hok
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact poly1D_nonneg_of_intervalOK hp hden hok.1 ht.1 ht.2
    · exact poly1D_nonneg_of_intervals hp hden rest hok.2 ⟨ab, hmem', ht⟩

lemma p_num_nonneg {t : ℝ} (ht_lo : -(9 : ℝ) / 10 ≤ t) (ht_hi : t ≤ 1) :
    0 ≤ poly1D p_num t := by
  have hcov : ∃ ab ∈ minorantIntervals, (ab.1 : ℝ) ≤ (1280 : ℝ) * t ∧ (1280 : ℝ) * t ≤ ab.2 := by
    have h1 : (-1152 : ℝ) ≤ 1280 * t := by linarith
    have h2 : (1280 : ℝ) * t ≤ 1280 := by linarith
    rcases le_or_gt ((1280 : ℝ) * t) (-848) with h | h; · exact ⟨(-1152, -848), by decide, h1, h⟩
    rcases le_or_gt ((1280 : ℝ) * t) (-544) with h' | h'; · exact ⟨(-848, -544), by decide, h.le, h'⟩
    rcases le_or_gt ((1280 : ℝ) * t) 64 with h2' | h2'; · exact ⟨(-544, 64), by decide, h'.le, h2'⟩
    rcases le_or_gt ((1280 : ℝ) * t) 216 with h3 | h3; · exact ⟨(64, 216), by decide, h2'.le, h3⟩
    rcases le_or_gt ((1280 : ℝ) * t) 368 with h4 | h4; · exact ⟨(216, 368), by decide, h3.le, h4⟩
    rcases le_or_gt ((1280 : ℝ) * t) 672 with h5 | h5; · exact ⟨(368, 672), by decide, h4.le, h5⟩
    rcases le_or_gt ((1280 : ℝ) * t) 710 with h6 | h6; · exact ⟨(672, 710), by decide, h5.le, h6⟩
    rcases le_or_gt ((1280 : ℝ) * t) 729 with h7 | h7; · exact ⟨(710, 729), by decide, h6.le, h7⟩
    rcases le_or_gt ((1280 : ℝ) * t) 748 with h8 | h8; · exact ⟨(729, 748), by decide, h7.le, h8⟩
    rcases le_or_gt ((1280 : ℝ) * t) 824 with h9 | h9; · exact ⟨(748, 824), by decide, h8.le, h9⟩
    rcases le_or_gt ((1280 : ℝ) * t) 976 with h10 | h10; · exact ⟨(824, 976), by decide, h9.le, h10⟩
    exact ⟨(976, 1280), by decide, h10.le, h2⟩
  exact poly1D_nonneg_of_intervals (by decide) (by decide : (0 : ℤ) < 1280) minorantIntervals minorant_check_ok hcov

lemma p_num_eq (t : ℝ) : poly1D p_num t = (H_den : ℝ) - 2 * (1 - t) * poly1D H_num t := by
  have hp_len : p_num.length = 12 := by decide
  have hH_len : H_num.length = 11 := by decide
  unfold poly1D
  rw [hp_len, hH_len]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp : ∀ k : ℕ, k < 12 → (p_num.getD k 0 : ℝ) =
      if k = 0 then (H_den : ℝ) - 2 * (H_num.getD 0 0 : ℝ)
      else if k < 11 then -2 * (H_num.getD k 0 : ℝ) + 2 * (H_num.getD (k - 1) 0 : ℝ)
      else 2 * (H_num.getD 10 0 : ℝ) := by
    intro k hk
    have hz : p_num.getD k 0 =
        if k = 0 then H_den - 2 * H_num.getD 0 0
        else if k < 11 then -2 * H_num.getD k 0 + 2 * H_num.getD (k - 1) 0
        else 2 * H_num.getD 10 0 := by
      interval_cases k <;> decide
    have hR := congrArg (Int.cast : ℤ → ℝ) hz
    push_cast at hR
    split_ifs at hR ⊢ <;> simpa using hR
  have h0 := hp 0 (by decide); have h1 := hp 1 (by decide); have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide); have h4 := hp 4 (by decide); have h5 := hp 5 (by decide)
  have h6 := hp 6 (by decide); have h7 := hp 7 (by decide); have h8 := hp 8 (by decide)
  have h9 := hp 9 (by decide); have h10 := hp 10 (by decide); have h11 := hp 11 (by decide)
  simp only [List.getD_eq_getElem?_getD] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

theorem H_val_le_rieszTwo {t : ℝ} (ht_lo : -(9 : ℝ) / 10 ≤ t) (ht_hi : t < 1) :
    H_val t ≤ rieszTwo t := by
  have hp := p_num_nonneg ht_lo ht_hi.le
  rw [p_num_eq] at hp
  have hH : (0 : ℝ) < H_den := by unfold H_den; positivity
  have h2t : 0 < 2 - 2 * t := by linarith
  unfold H_val rieszTwo
  rw [le_div_iff₀ h2t, div_mul_eq_mul_div, div_le_one hH]
  linarith

end Sphere.Work.M603
