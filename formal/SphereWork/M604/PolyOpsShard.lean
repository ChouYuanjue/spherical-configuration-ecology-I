import SphereWork.M604.PolyOps

namespace Sphere.Work.M604

open scoped BigOperators
open Sphere.Tasks

private lemma getD_take_drop {α : Type*} (l : List α) (d : α) (r0 k len : ℕ) (hk : k < len) :
    ((l.drop r0).take len).getD k d = l.getD (r0 + k) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]

lemma rowBatchSlice_sound {W : ℤ} {dk : List ℤ} {BsAll Ms Bs : List (List ℤ)} {r0 len : ℕ}
    (hm : r0 + len ≤ Ms.length) (hb : Ms.length = Bs.length)
    (hok : rowBatchOK W BsAll dk r0 ((Ms.drop r0).take len) ((Bs.drop r0).take len) = true) :
    ∀ i, r0 ≤ i → i < r0 + len → rowOK W (Ms.getD i []) (Bs.getD i []) BsAll dk i = true := by
  intro i hi0 hi1
  have hlenM : ((Ms.drop r0).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hsound := rowBatchOK_sound W BsAll dk r0 ((Ms.drop r0).take len) ((Bs.drop r0).take len) hok (i - r0) (by omega)
  rw [getD_take_drop Ms [] r0 (i - r0) len (by omega),
      getD_take_drop Bs [] r0 (i - r0) len (by omega),
      show r0 + (i - r0) = i from by omega] at hsound
  exact hsound

def symUpperSlice (r0 len : Nat) (zs : List Mon3) (ms : List (List Int)) : STree Int :=
  sumTreesS 4 ((List.range len).map fun k =>
    rowUpperTree (r0 + k) (zs.getD (r0 + k) ⟨0, 0, 0⟩) zs (ms.getD (r0 + k) []))

lemma valid_symUpperSlice (r0 len : Nat) (zs : List Mon3) (ms : List (List Int)) :
    ValidS 12 (symUpperSlice r0 len zs ms) := by
  unfold symUpperSlice
  refine valid_sumTreesS 4 fun tr htr => ?_
  simp only [List.mem_map] at htr
  rcases htr with ⟨k, _, rfl⟩
  exact valid_rowUpperTree _ _ _ _

private lemma sum_range_eq_sum_Ico (f : ℕ → ℝ) (r0 : ℕ) :
    ∀ len : ℕ, (∑ k ∈ Finset.range len, f (r0 + k)) = ∑ i ∈ Finset.Ico r0 (r0 + len), f i
  | 0 => by simp
  | len + 1 => by
    rw [Finset.sum_range_succ, sum_range_eq_sum_Ico f r0 len,
        show r0 + (len + 1) = r0 + len + 1 from by omega,
        Finset.sum_Ico_succ_top (by omega)]

lemma polyEval_symUpperSlice (u v t : ℝ) {n r0 len : Nat} (zs : List Mon3) (ms : List (List Int))
    (hzs : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7)
    (hlenZ : zs.length = n) (h128 : n ≤ 128)
    (hlenM : ms.length = n) (hsq : sqMatOK n ms = true)
    (hle16 : len ≤ 16) (hrn : r0 + len ≤ n) :
    polyEval u v t (symUpperSlice r0 len zs ms) =
      ∑ i ∈ Finset.Ico r0 (r0 + len), ∑ m ∈ Finset.range n,
        (if m < i then (0 : ℝ) else if m = i then ((ms.getD i []).getD m 0 : ℝ) else 2 * ((ms.getD i []).getD m 0 : ℝ)) *
          monVal u v t (zs.getD i ⟨0, 0, 0⟩) * monVal u v t (zs.getD m ⟨0, 0, 0⟩) := by
  unfold symUpperSlice
  have hvalid : ∀ tr ∈ (List.range len).map (fun k => rowUpperTree (r0 + k) (zs.getD (r0 + k) ⟨0, 0, 0⟩) zs (ms.getD (r0 + k) [])),
      ValidS 12 tr := by
    intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨k, _, rfl⟩
    exact valid_rowUpperTree _ _ _ _
  have hlenR : ((List.range len).map fun k => rowUpperTree (r0 + k) (zs.getD (r0 + k) ⟨0, 0, 0⟩) zs (ms.getD (r0 + k) [])).length ≤ 2 ^ 4 := by
    rw [List.length_map, List.length_range]; omega
  rw [polyEval_sumTreesS u v t 4 hvalid hlenR, List.map_map, list_map_range_sum]
  have hz_get : ∀ i : Nat, (zs.getD i ⟨0, 0, 0⟩).i < 7 ∧ (zs.getD i ⟨0, 0, 0⟩).j < 7 ∧ (zs.getD i ⟨0, 0, 0⟩).k < 7 := by
    intro i
    by_cases hi : i < zs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hzs _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  have hterm : ∀ k ∈ Finset.range len,
      polyEval u v t (rowUpperTree (r0 + k) (zs.getD (r0 + k) ⟨0, 0, 0⟩) zs (ms.getD (r0 + k) [])) =
        ∑ m ∈ Finset.range n,
          (if m < r0 + k then (0 : ℝ) else if m = r0 + k then ((ms.getD (r0 + k) []).getD m 0 : ℝ) else 2 * ((ms.getD (r0 + k) []).getD m 0 : ℝ)) *
            monVal u v t (zs.getD (r0 + k) ⟨0, 0, 0⟩) * monVal u v t (zs.getD m ⟨0, 0, 0⟩) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hi : r0 + k < ms.length := by omega
    have hmi_mem : ms.getD (r0 + k) [] ∈ ms := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hcl : zs.length = (ms.getD (r0 + k) []).length := by
      rw [hlenZ, sqMatOK_sound ms hsq _ hmi_mem]
    have hp := polyEval_rowUpperTree u v t (r0 + k) (zs.getD (r0 + k) ⟨0, 0, 0⟩) (hz_get (r0 + k)) zs hzs (ms.getD (r0 + k) []) hcl (by omega)
    rw [hlenZ] at hp
    exact hp
  rw [Finset.sum_congr rfl fun k hk => by simp only [Function.comp_apply]; exact hterm k hk]
  exact sum_range_eq_sum_Ico (fun i => ∑ m ∈ Finset.range n,
    (if m < i then (0 : ℝ) else if m = i then ((ms.getD i []).getD m 0 : ℝ) else 2 * ((ms.getD i []).getD m 0 : ℝ)) *
      monVal u v t (zs.getD i ⟨0, 0, 0⟩) * monVal u v t (zs.getD m ⟨0, 0, 0⟩)) r0 len

structure RowSlice where
  r0 : ℕ
  len : ℕ
  qs : List (List Mon4)

def slicesCover (n : ℕ) : ℕ → List RowSlice → Bool
  | acc, [] => decide (acc = n)
  | acc, s :: rest => decide (s.r0 = acc) && decide (s.len ≤ 16) && decide (s.r0 + s.len ≤ n) && slicesCover n (s.r0 + s.len) rest

private lemma slicesCover_rows {W : ℤ} {dk : List ℤ} {BsAll Ms Bs : List (List ℤ)} {n : ℕ} :
    ∀ (acc : ℕ) (slices : List RowSlice),
      slicesCover n acc slices = true →
      (∀ s ∈ slices, ∀ i, s.r0 ≤ i → i < s.r0 + s.len → rowOK W (Ms.getD i []) (Bs.getD i []) BsAll dk i = true) →
      ∀ i, acc ≤ i → i < n → rowOK W (Ms.getD i []) (Bs.getD i []) BsAll dk i = true
  | acc, [], hcov, _, i, hi0, hi1 => by
    simp only [slicesCover, decide_eq_true_eq] at hcov; omega
  | acc, s :: rest, hcov, hrows, i, hi0, hi1 => by
    simp only [slicesCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨⟨hr0, hle⟩, hrn⟩, hrest⟩
    by_cases hilt : i < s.r0 + s.len
    · exact hrows s (by simp) i (by omega) hilt
    · exact slicesCover_rows (s.r0 + s.len) rest hrest (fun t ht => hrows t (by simp [ht])) i (by omega) hi1

private lemma slicesCover_poly (u v t : ℝ) {n : ℕ} (zs : List Mon3) (ms : List (List Int))
    (hzs : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7)
    (hlenZ : zs.length = n) (h128 : n ≤ 128) (hlenM : ms.length = n) (hsq : sqMatOK n ms = true) :
    ∀ (acc : ℕ) (slices : List RowSlice),
      slicesCover n acc slices = true →
      (∀ s ∈ slices, eqS (symUpperSlice s.r0 s.len zs ms) (toSTreeM s.qs) = true) →
      (slices.map fun s => polyEval u v t (toSTreeM s.qs)).sum =
        ∑ i ∈ Finset.Ico acc n, ∑ m ∈ Finset.range n,
          (if m < i then (0 : ℝ) else if m = i then ((ms.getD i []).getD m 0 : ℝ) else 2 * ((ms.getD i []).getD m 0 : ℝ)) *
            monVal u v t (zs.getD i ⟨0, 0, 0⟩) * monVal u v t (zs.getD m ⟨0, 0, 0⟩)
  | acc, [], hcov, _ => by
    simp only [slicesCover, decide_eq_true_eq] at hcov
    subst hcov; simp
  | acc, s :: rest, hcov, hpolys => by
    simp only [slicesCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨⟨hr0, hle⟩, hrn⟩, hrest⟩
    have ih := slicesCover_poly u v t zs ms hzs hlenZ h128 hlenM hsq (s.r0 + s.len) rest hrest
      (fun r hr => hpolys r (by simp [hr]))
    have hs_eq := polyEval_eqS u v t (valid_symUpperSlice s.r0 s.len zs ms) (valid_toSTreeM s.qs)
      (hpolys s (by simp))
    have hs_eval := polyEval_symUpperSlice u v t zs ms hzs hlenZ h128 hlenM hsq hle hrn
    simp only [List.map_cons, List.sum_cons, ← hs_eq, hs_eval, ih]
    subst hr0
    exact Finset.sum_Ico_consecutive _ (by omega) hrn

lemma slices_sosBlock_nonneg {n : ℕ} {den W : ℤ} {dk : List ℤ} {Z : List Mon3}
    {Ms Bs : List (List ℤ)} {slices : List RowSlice} {qs : List (List Mon4)}
    (hn128 : n ≤ 128)
    (hmeta : (decide (0 < den) && decide (0 < W) &&
      (dk.all fun x => decide (x ≥ 0)) &&
      decide (Ms.length = n) && decide (Bs.length = n) &&
      decide (Z.length = n) &&
      sqMatOK n Ms && symMat n Ms &&
      (Z.all fun z => decide (z.i < 7 && z.j < 7 && z.k < 7)) &&
      (qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (qs.length ≤ 1024)) = true)
    (hcov : slicesCover n 0 slices = true)
    (hsl_len : slices.length ≤ 32)
    (hrows : ∀ s ∈ slices, ∀ i, s.r0 ≤ i → i < s.r0 + s.len → rowOK W (Ms.getD i []) (Bs.getD i []) Bs dk i = true)
    (hpolys : ∀ s ∈ slices, eqS (symUpperSlice s.r0 s.len Z Ms) (toSTreeM s.qs) = true)
    (hcomb : eqS (sumTreesS 5 (slices.map fun s => toSTreeM s.qs)) (toSTreeM qs) = true)
    (u v t : ℝ) : 0 ≤ evalMM u v t qs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hzL⟩, hsq⟩, hsym⟩, hzB⟩, hqB⟩, hqL⟩
  have hrows_all : ∀ i : Fin n, rowOK W (Ms.getD i.val []) (Bs.getD i.val []) Bs dk i.val = true := fun i =>
    slicesCover_rows 0 slices hcov hrows i.val (Nat.zero_le _) i.isLt
  have hpsd := diagDom_psd_parts hden hW hdk hmL hbL hsq hsym hrows_all
    (fun i : Fin n => monVal u v t (Z.getD i.val ⟨0, 0, 0⟩))
  have hzB' : ∀ z ∈ Z, z.i < 7 ∧ z.j < 7 ∧ z.k < 7 := by
    intro z hz
    have h := (List.all_eq_true.mp hzB) z hz
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hqB' : ∀ ch ∈ qs, ∀ m ∈ ch, m.i < 13 ∧ m.j < 13 ∧ m.k < 13 := by
    intro ch hch m hm'
    have hc := (List.all_eq_true.mp hqB) ch hch
    have h := (List.all_eq_true.mp hc) m hm'
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hvalidS : ∀ tr ∈ slices.map (fun s => toSTreeM s.qs), ValidS 12 tr := by
    intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨s, _, rfl⟩
    exact valid_toSTreeM s.qs
  have hlenS : (slices.map (fun s => toSTreeM s.qs)).length ≤ 2 ^ 5 := by
    rw [List.length_map]; omega
  have hcombT := polyEval_sumTreesS u v t 5 hvalidS hlenS
  have heqT := polyEval_eqS u v t (valid_sumTreesS 5 hvalidS) (valid_toSTreeM qs) hcomb
  have htoT := polyEval_toSTreeM u v t qs hqB' hqL
  have hsum_slices := slicesCover_poly u v t Z Ms hzB' hzL hn128 hmL hsq 0 slices hcov hpolys
  simp only [Nat.Ico_zero_eq_range, List.map_map, Function.comp_def] at hsum_slices hcombT
  have hsum2 : (∑ i ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (if m < i then (0 : ℝ) else if m = i then ((Ms.getD i []).getD m 0 : ℝ) else 2 * ((Ms.getD i []).getD m 0 : ℝ)) *
        monVal u v t (Z.getD i ⟨0, 0, 0⟩) * monVal u v t (Z.getD m ⟨0, 0, 0⟩)) =
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : (∑ i : Fin n, ∑ m ∈ Finset.range n,
        (if m < i.val then (0 : ℝ) else if m = i.val then ((Ms.getD i.val []).getD m 0 : ℝ) else 2 * ((Ms.getD i.val []).getD m 0 : ℝ)) *
          monVal u v t (Z.getD i.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD m ⟨0, 0, 0⟩)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if (j : ℕ) < i.val then (0 : ℝ) else if (j : ℕ) = i.val then ((Ms.getD i.val []).getD j.val 0 : ℝ) else 2 * ((Ms.getD i.val []).getD j.val 0 : ℝ)) *
            monVal u v t (Z.getD i.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD j.val ⟨0, 0, 0⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
    rw [h1]
    have hsymR : ∀ i j : Fin n, (((Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) = ((Ms.getD j.val []).getD i.val 0 : ℤ) := by
      intro i j
      have hs := symMat_sound n Ms hmL.le (hmL ▸ hsq) hsym i.val j.val (hmL ▸ i.isLt) (hmL ▸ j.isLt)
      exact congrArg Int.cast hs
    exact upper_sum_eq_full (fun i j : Fin n => (((Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ)) hsymR
      (fun i : Fin n => monVal u v t (Z.getD i.val ⟨0, 0, 0⟩))
  have heval_eq : evalMM u v t qs =
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) := by
    rw [← htoT, ← heqT, hcombT, hsum_slices, hsum2]
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  rw [heval_eq]
  have hscaled : 0 ≤ (den : ℝ) *
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) :=
    mul_nonneg hden_pos.le hpsd
  have hsim : (den : ℝ) *
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) =
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    field_simp [hden_pos.ne']
  linarith

end Sphere.Work.M604
