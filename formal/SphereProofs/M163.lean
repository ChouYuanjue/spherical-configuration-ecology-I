import SphereTasks.Part1TamGraph

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

namespace M163Work

private def edgeB (A : List (List ℕ)) (i j : ℕ) : Bool :=
  decide (j ∈ A[i]?.getD [])

private def markedB (A : List (List ℕ)) (k v i j : ℕ) : Bool :=
  decide (i ≠ j ∧ edgeB A v i = true ∧ edgeB A v j = true ∧
    (edgeB A i j = true ∨
      ((List.range k).any fun z =>
        decide (z ≠ v ∧ edgeB A v z = false ∧ edgeB A i z = true ∧ edgeB A j z = true)) = true))

private def badPartnersB (A : List (List ℕ)) (k v i j1 j2 j3 : ℕ) : Bool :=
  decide (v < k ∧ i < k ∧ j1 < k ∧ j2 < k ∧ j3 < k ∧
    j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 ∧
    markedB A k v i j1 = true ∧ markedB A k v i j2 = true ∧ markedB A k v i j3 = true)

private def permFun (pL : List ℕ) (x : ℕ) : ℕ :=
  if x < pL.length then pL[x]?.getD x else x

private def witnessB (k : ℕ) (A : List (List ℕ)) (D : Diagram) (pL invL : List ℕ) : Bool :=
  decide (
    A.length = k ∧
    (A.all fun row => row.all fun x => decide (x < k)) = true ∧
    (rows D).length = k ∧
    ((rows D).all fun row => row.all fun x => decide (x < k)) = true ∧
    pL.length = k ∧
    invL.length = k ∧
    ((List.range k).all fun x =>
      decide (permFun pL x < k ∧ permFun invL x < k ∧
        permFun invL (permFun pL x) = x ∧ permFun pL (permFun invL x) = x)) = true ∧
    ((List.range k).all fun i =>
      (List.range k).all fun j =>
        decide ((permFun pL j ∈ A[permFun pL i]?.getD []) ↔
          (j ∈ (rows D)[i]?.getD []))) = true
  )

private lemma all_append_true {α : Type*} {xs ys : List α} {p : α → Bool}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy]
  rfl

private lemma mem_tableSearch_next {k f d : ℕ}
    {prev nxt : List (List (List ℕ))}
    (hprev : ∀ B ∈ tableSearch k f d, B ∈ prev)
    (hstep : (prev.all fun B => (nextRows k f B).all fun A => decide (A ∈ nxt)) = true) :
    ∀ A ∈ tableSearch k f (d + 1), A ∈ nxt := by
  intro A hA
  rcases List.mem_flatMap.mp hA with ⟨B, hB, hAB⟩
  have h1 := List.all_eq_true.mp hstep B (hprev B hB)
  have h2 := List.all_eq_true.mp h1 A hAB
  exact decide_eq_true_eq.mp h2

private lemma edge_of_edgeB {m : ℕ} {G : Fin m → Fin m → Prop} {A : List (List ℕ)}
    (hrep : represents G A) {u v : Fin m} (h : edgeB A u.val v.val = true) : G u v := by
  rw [hrep u v]
  simpa [edgeB] using h

private lemma not_edge_of_edgeB_false {m : ℕ} {G : Fin m → Fin m → Prop} {A : List (List ℕ)}
    (hrep : represents G A) {u v : Fin m} (h : edgeB A u.val v.val = false) : ¬ G u v := by
  intro hGuv
  have ht : edgeB A u.val v.val = true := by
    simpa [edgeB] using (hrep u v).mp hGuv
  rw [h] at ht
  cases ht

private lemma marked_of_markedB {m k : ℕ} (hkm : k ≤ m)
    {G : Fin m → Fin m → Prop} {A : List (List ℕ)} (hrep : represents G A)
    {v i j : ℕ} (hv : v < k) (hi : i < k) (hj : j < k)
    (hm : markedB A k v i j = true) :
    marked G ⟨v, hv.trans_le hkm⟩ ⟨i, hi.trans_le hkm⟩ ⟨j, hj.trans_le hkm⟩ := by
  simp only [markedB, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hm
  rcases hm with ⟨hne, hvi, hvj, hij | ⟨z, hzk, hzv, hnvz, hiz, hjz⟩⟩
  · exact ⟨fun h => hne (congrArg Fin.val h), edge_of_edgeB hrep hvi, edge_of_edgeB hrep hvj,
      Or.inl (edge_of_edgeB hrep hij)⟩
  · exact ⟨fun h => hne (congrArg Fin.val h), edge_of_edgeB hrep hvi, edge_of_edgeB hrep hvj,
      Or.inr ⟨⟨z, hzk.trans_le hkm⟩, fun h => hzv (congrArg Fin.val h),
        not_edge_of_edgeB_false hrep hnvz, edge_of_edgeB hrep hiz, edge_of_edgeB hrep hjz⟩⟩

private lemma absurd_partners {m k : ℕ} (hkm : k ≤ m)
    {G : Fin m → Fin m → Prop} (hG : Eligible G)
    {A : List (List ℕ)} (hrep : represents G A)
    (v i j1 j2 j3 : ℕ)
    (hok : badPartnersB A k v i j1 j2 j3 = true) : False := by
  classical
  simp only [badPartnersB, decide_eq_true_eq] at hok
  rcases hok with ⟨hv, hi, hj1, hj2, hj3, h12, h13, h23, hm1, hm2, hm3⟩
  let vf : Fin m := ⟨v, hv.trans_le hkm⟩
  let ifin : Fin m := ⟨i, hi.trans_le hkm⟩
  let L : List (Fin m) := [⟨j1, hj1.trans_le hkm⟩, ⟨j2, hj2.trans_le hkm⟩, ⟨j3, hj3.trans_le hkm⟩]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, Fin.ext_iff, h12, h13, h23]
  have hsub : (L.toFinset : Set (Fin m)) ⊆ {j : Fin m | marked G vf ifin j} := by
    intro x hx
    rw [Finset.mem_coe, List.mem_toFinset] at hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact marked_of_markedB hkm hrep hv hi hj1 hm1
    · exact marked_of_markedB hkm hrep hv hi hj2 hm2
    · exact marked_of_markedB hkm hrep hv hi hj3 hm3
  have h3 : 3 ≤ {j : Fin m | marked G vf ifin j}.ncard := by
    calc
      3 = L.length := rfl
      _ = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (L.toFinset : Set (Fin m)).ncard := (Set.ncard_coe_finset L.toFinset).symm
      _ ≤ {j : Fin m | marked G vf ifin j}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hp := hG.partners vf ifin
  omega

private lemma permFun_ge {pL : List ℕ} {x : ℕ} (hx : ¬ x < pL.length) :
    permFun pL x = x := by
  simp [permFun, hx]

private lemma realizes_of_witness {m k : ℕ} (hkm : k ≤ m)
    {G : Fin m → Fin m → Prop} {A : List (List ℕ)} (hrep : represents G A)
    (D : Diagram) (pL invL : List ℕ)
    (hw : witnessB k A D pL invL = true) :
    Realizes G D := by
  simp only [witnessB, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
  rcases hw with ⟨hAlen, hAbound, hDlen, hDbound, hpLlen, hinvLlen, hperm, hedges⟩
  have hto : ∀ x : Fin m, permFun pL x.val < m := fun x => by
    by_cases hx : x.val < k
    · exact (hperm x.val hx).1.trans_le hkm
    · rw [permFun_ge (by omega)]
      exact x.isLt
  have hinv : ∀ x : Fin m, permFun invL x.val < m := fun x => by
    by_cases hx : x.val < k
    · exact (hperm x.val hx).2.1.trans_le hkm
    · rw [permFun_ge (by omega)]
      exact x.isLt
  let p : Equiv.Perm (Fin m) :=
    { toFun := fun x => ⟨permFun pL x.val, hto x⟩
      invFun := fun x => ⟨permFun invL x.val, hinv x⟩
      left_inv := fun x => Fin.ext <| by
        dsimp only
        by_cases hx : x.val < k
        · exact (hperm x.val hx).2.2.1
        · rw [permFun_ge (x := x.val) (by omega)]
          exact permFun_ge (x := x.val) (by omega)
      right_inv := fun x => Fin.ext <| by
        dsimp only
        by_cases hx : x.val < k
        · exact (hperm x.val hx).2.2.2
        · rw [permFun_ge (x := x.val) (by omega)]
          exact permFun_ge (x := x.val) (by omega) }
  have hArow_lt : ∀ (u y : ℕ), y ∈ A[u]?.getD [] → y < k := by
    intro u y hy
    cases hget : A[u]? with
    | none => simp [hget] at hy
    | some row =>
      simp only [hget, Option.getD_some] at hy
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hu, rfl⟩
      exact hAbound _ (List.getElem_mem hu) y hy
  have hDrow_lt : ∀ (u y : ℕ), y ∈ (rows D)[u]?.getD [] → y < k := by
    intro u y hy
    cases hget : (rows D)[u]? with
    | none => simp [hget] at hy
    | some row =>
      simp only [hget, Option.getD_some] at hy
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hu, rfl⟩
      exact hDbound _ (List.getElem_mem hu) y hy
  refine ⟨by omega, p, ?_⟩
  intro i j
  rw [hrep (p i) (p j)]
  change permFun pL j.val ∈ A[permFun pL i.val]?.getD [] ↔ j.val ∈ (rows D)[i.val]?.getD []
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · exact hedges i.val hi j.val hj
    · have hj_ge : ¬ permFun pL j.val < k := by
        rw [permFun_ge (by omega)]; exact hj
      have hL : ¬ permFun pL j.val ∈ A[permFun pL i.val]?.getD [] := fun hm =>
        hj_ge (hArow_lt _ _ hm)
      have hR : ¬ j.val ∈ (rows D)[i.val]?.getD [] := fun hm =>
        hj (hDrow_lt _ _ hm)
      exact iff_of_false hL hR
  · have hi_ge : permFun pL i.val = i.val := permFun_ge (by omega)
    have hAnone : A[permFun pL i.val]? = none := List.getElem?_eq_none (by omega)
    have hDnone : (rows D)[i.val]? = none := List.getElem?_eq_none (by omega)
    rw [hAnone, hDnone]
    simp

private def kf_4_0_L0 : List (List (List ℕ)) := [[]]
private def kf_4_0_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3]]]
private def kf_4_0_L2 : List (List (List ℕ)) :=
    []
private def kf_4_0_L3 : List (List (List ℕ)) :=
    []
private def kf_4_0_L4 : List (List (List ℕ)) :=
    []

private lemma kf_4_0_H0 : ∀ A ∈ tableSearch 4 0 0, A ∈ kf_4_0_L0 := fun _ h => h
private lemma kf_4_0_H1 : ∀ A ∈ tableSearch 4 0 1, A ∈ kf_4_0_L1 :=
  mem_tableSearch_next kf_4_0_H0 (by decide)
private lemma kf_4_0_H2 : ∀ A ∈ tableSearch 4 0 2, A ∈ kf_4_0_L2 :=
  mem_tableSearch_next kf_4_0_H1 (by decide)
private lemma kf_4_0_H3 : ∀ A ∈ tableSearch 4 0 3, A ∈ kf_4_0_L3 :=
  mem_tableSearch_next kf_4_0_H2 (by decide)
private lemma kf_4_0_H4 : ∀ A ∈ tableSearch 4 0 4, A ∈ kf_4_0_L4 :=
  mem_tableSearch_next kf_4_0_H3 (by decide)

private lemma kf_4_0_Branch : branchCover 4 0 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_4_0_H4 A hA
  exact absurd hmem (by simp [kf_4_0_L4])
private def kf_4_2_L0 : List (List (List ℕ)) := [[]]
private def kf_4_2_L1 : List (List (List ℕ)) :=
    []
private def kf_4_2_L2 : List (List (List ℕ)) :=
    []
private def kf_4_2_L3 : List (List (List ℕ)) :=
    []
private def kf_4_2_L4 : List (List (List ℕ)) :=
    []

private lemma kf_4_2_H0 : ∀ A ∈ tableSearch 4 2 0, A ∈ kf_4_2_L0 := fun _ h => h
private lemma kf_4_2_H1 : ∀ A ∈ tableSearch 4 2 1, A ∈ kf_4_2_L1 :=
  mem_tableSearch_next kf_4_2_H0 (by decide)
private lemma kf_4_2_H2 : ∀ A ∈ tableSearch 4 2 2, A ∈ kf_4_2_L2 :=
  mem_tableSearch_next kf_4_2_H1 (by decide)
private lemma kf_4_2_H3 : ∀ A ∈ tableSearch 4 2 3, A ∈ kf_4_2_L3 :=
  mem_tableSearch_next kf_4_2_H2 (by decide)
private lemma kf_4_2_H4 : ∀ A ∈ tableSearch 4 2 4, A ∈ kf_4_2_L4 :=
  mem_tableSearch_next kf_4_2_H3 (by decide)

private lemma kf_4_2_Branch : branchCover 4 2 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_4_2_H4 A hA
  exact absurd hmem (by simp [kf_4_2_L4])
private def kf_4_4_L0 : List (List (List ℕ)) := [[]]
private def kf_4_4_L1 : List (List (List ℕ)) :=
    []
private def kf_4_4_L2 : List (List (List ℕ)) :=
    []
private def kf_4_4_L3 : List (List (List ℕ)) :=
    []
private def kf_4_4_L4 : List (List (List ℕ)) :=
    []

private lemma kf_4_4_H0 : ∀ A ∈ tableSearch 4 4 0, A ∈ kf_4_4_L0 := fun _ h => h
private lemma kf_4_4_H1 : ∀ A ∈ tableSearch 4 4 1, A ∈ kf_4_4_L1 :=
  mem_tableSearch_next kf_4_4_H0 (by decide)
private lemma kf_4_4_H2 : ∀ A ∈ tableSearch 4 4 2, A ∈ kf_4_4_L2 :=
  mem_tableSearch_next kf_4_4_H1 (by decide)
private lemma kf_4_4_H3 : ∀ A ∈ tableSearch 4 4 3, A ∈ kf_4_4_L3 :=
  mem_tableSearch_next kf_4_4_H2 (by decide)
private lemma kf_4_4_H4 : ∀ A ∈ tableSearch 4 4 4, A ∈ kf_4_4_L4 :=
  mem_tableSearch_next kf_4_4_H3 (by decide)

private lemma kf_4_4_Branch : branchCover 4 4 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_4_4_H4 A hA
  exact absurd hmem (by simp [kf_4_4_L4])
private def kf_5_1_L0 : List (List (List ℕ)) := [[]]
private def kf_5_1_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]]]
private def kf_5_1_L2 : List (List (List ℕ)) :=
    []
private def kf_5_1_L3 : List (List (List ℕ)) :=
    []
private def kf_5_1_L4 : List (List (List ℕ)) :=
    []
private def kf_5_1_L5 : List (List (List ℕ)) :=
    []

private lemma kf_5_1_H0 : ∀ A ∈ tableSearch 5 1 0, A ∈ kf_5_1_L0 := fun _ h => h
private lemma kf_5_1_H1 : ∀ A ∈ tableSearch 5 1 1, A ∈ kf_5_1_L1 :=
  mem_tableSearch_next kf_5_1_H0 (by decide)
private lemma kf_5_1_H2 : ∀ A ∈ tableSearch 5 1 2, A ∈ kf_5_1_L2 :=
  mem_tableSearch_next kf_5_1_H1 (by decide)
private lemma kf_5_1_H3 : ∀ A ∈ tableSearch 5 1 3, A ∈ kf_5_1_L3 :=
  mem_tableSearch_next kf_5_1_H2 (by decide)
private lemma kf_5_1_H4 : ∀ A ∈ tableSearch 5 1 4, A ∈ kf_5_1_L4 :=
  mem_tableSearch_next kf_5_1_H3 (by decide)
private lemma kf_5_1_H5 : ∀ A ∈ tableSearch 5 1 5, A ∈ kf_5_1_L5 :=
  mem_tableSearch_next kf_5_1_H4 (by decide)

private lemma kf_5_1_Branch : branchCover 5 1 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_5_1_H5 A hA
  exact absurd hmem (by simp [kf_5_1_L5])
private def kf_5_3_L0 : List (List (List ℕ)) := [[]]
private def kf_5_3_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]]]
private def kf_5_3_L2 : List (List (List ℕ)) :=
    []
private def kf_5_3_L3 : List (List (List ℕ)) :=
    []
private def kf_5_3_L4 : List (List (List ℕ)) :=
    []
private def kf_5_3_L5 : List (List (List ℕ)) :=
    []

private lemma kf_5_3_H0 : ∀ A ∈ tableSearch 5 3 0, A ∈ kf_5_3_L0 := fun _ h => h
private lemma kf_5_3_H1 : ∀ A ∈ tableSearch 5 3 1, A ∈ kf_5_3_L1 :=
  mem_tableSearch_next kf_5_3_H0 (by decide)
private lemma kf_5_3_H2 : ∀ A ∈ tableSearch 5 3 2, A ∈ kf_5_3_L2 :=
  mem_tableSearch_next kf_5_3_H1 (by decide)
private lemma kf_5_3_H3 : ∀ A ∈ tableSearch 5 3 3, A ∈ kf_5_3_L3 :=
  mem_tableSearch_next kf_5_3_H2 (by decide)
private lemma kf_5_3_H4 : ∀ A ∈ tableSearch 5 3 4, A ∈ kf_5_3_L4 :=
  mem_tableSearch_next kf_5_3_H3 (by decide)
private lemma kf_5_3_H5 : ∀ A ∈ tableSearch 5 3 5, A ∈ kf_5_3_L5 :=
  mem_tableSearch_next kf_5_3_H4 (by decide)

private lemma kf_5_3_Branch : branchCover 5 3 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_5_3_H5 A hA
  exact absurd hmem (by simp [kf_5_3_L5])
private def kf_5_5_L0 : List (List (List ℕ)) := [[]]
private def kf_5_5_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]]]
private def kf_5_5_L2 : List (List (List ℕ)) :=
    []
private def kf_5_5_L3 : List (List (List ℕ)) :=
    []
private def kf_5_5_L4 : List (List (List ℕ)) :=
    []
private def kf_5_5_L5 : List (List (List ℕ)) :=
    []

private lemma kf_5_5_H0 : ∀ A ∈ tableSearch 5 5 0, A ∈ kf_5_5_L0 := fun _ h => h
private lemma kf_5_5_H1 : ∀ A ∈ tableSearch 5 5 1, A ∈ kf_5_5_L1 :=
  mem_tableSearch_next kf_5_5_H0 (by decide)
private lemma kf_5_5_H2 : ∀ A ∈ tableSearch 5 5 2, A ∈ kf_5_5_L2 :=
  mem_tableSearch_next kf_5_5_H1 (by decide)
private lemma kf_5_5_H3 : ∀ A ∈ tableSearch 5 5 3, A ∈ kf_5_5_L3 :=
  mem_tableSearch_next kf_5_5_H2 (by decide)
private lemma kf_5_5_H4 : ∀ A ∈ tableSearch 5 5 4, A ∈ kf_5_5_L4 :=
  mem_tableSearch_next kf_5_5_H3 (by decide)
private lemma kf_5_5_H5 : ∀ A ∈ tableSearch 5 5 5, A ∈ kf_5_5_L5 :=
  mem_tableSearch_next kf_5_5_H4 (by decide)

private lemma kf_5_5_Branch : branchCover 5 5 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_5_5_H5 A hA
  exact absurd hmem (by simp [kf_5_5_L5])
private def kf_6_0_L0 : List (List (List ℕ)) := [[]]
private def kf_6_0_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3]]]
private def kf_6_0_L2 : List (List (List ℕ)) :=
    [[[1, 2, 3], [0, 2, 4]], [[1, 2, 3], [0, 4, 5]]]
private def kf_6_0_L3 : List (List (List ℕ)) :=
    [[[1, 2, 3], [0, 2, 4], [0, 1, 5]], [[1, 2, 3], [0, 4, 5], [0, 3, 4]]]
private def kf_6_0_L4 : List (List (List ℕ)) :=
    [[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 4, 5]], [[1, 2, 3], [0, 4, 5], [0, 3, 4], [0, 2, 5]]]
private def kf_6_0_L5 : List (List (List ℕ)) :=
    [[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 4, 5], [1, 3, 5]], [[1, 2, 3], [0, 4, 5], [0, 3, 4], [0, 2, 5], [1, 2, 5]]]
private def kf_6_0_L6 : List (List (List ℕ)) :=
    [[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 4, 5], [1, 3, 5], [2, 3, 4]], [[1, 2, 3], [0, 4, 5], [0, 3, 4], [0, 2, 5], [1, 2, 5], [1, 3, 4]]]

private lemma kf_6_0_H0 : ∀ A ∈ tableSearch 6 0 0, A ∈ kf_6_0_L0 := fun _ h => h
private lemma kf_6_0_H1 : ∀ A ∈ tableSearch 6 0 1, A ∈ kf_6_0_L1 :=
  mem_tableSearch_next kf_6_0_H0 (by decide)
private lemma kf_6_0_H2 : ∀ A ∈ tableSearch 6 0 2, A ∈ kf_6_0_L2 :=
  mem_tableSearch_next kf_6_0_H1 (by decide)
private lemma kf_6_0_H3 : ∀ A ∈ tableSearch 6 0 3, A ∈ kf_6_0_L3 :=
  mem_tableSearch_next kf_6_0_H2 (by decide)
private lemma kf_6_0_H4 : ∀ A ∈ tableSearch 6 0 4, A ∈ kf_6_0_L4 :=
  mem_tableSearch_next kf_6_0_H3 (by decide)
private lemma kf_6_0_H5 : ∀ A ∈ tableSearch 6 0 5, A ∈ kf_6_0_L5 :=
  mem_tableSearch_next kf_6_0_H4 (by decide)
private lemma kf_6_0_H6 : ∀ A ∈ tableSearch 6 0 6, A ∈ kf_6_0_L6 :=
  mem_tableSearch_next kf_6_0_H5 (by decide)

private lemma kf_6_0_Branch : branchCover 6 0 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_6_0_H6 A hA
  dsimp only [kf_6_0_L6] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  ·
    exact ⟨Diagram.g6A, realizes_of_witness hkm hrep Diagram.g6A [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5] (by decide)⟩
  ·
    exact ⟨Diagram.g6A, realizes_of_witness hkm hrep Diagram.g6A [0, 2, 3, 1, 4, 5] [0, 3, 1, 2, 4, 5] (by decide)⟩
private def kf_6_2_L0 : List (List (List ℕ)) := [[]]
private def kf_6_2_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]], [[2, 3, 4, 5]]]
private def kf_6_2_L2 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5]]]
private def kf_6_2_L3 : List (List (List ℕ)) :=
    []
private def kf_6_2_L4 : List (List (List ℕ)) :=
    []
private def kf_6_2_L5 : List (List (List ℕ)) :=
    []
private def kf_6_2_L6 : List (List (List ℕ)) :=
    []

private lemma kf_6_2_H0 : ∀ A ∈ tableSearch 6 2 0, A ∈ kf_6_2_L0 := fun _ h => h
private lemma kf_6_2_H1 : ∀ A ∈ tableSearch 6 2 1, A ∈ kf_6_2_L1 :=
  mem_tableSearch_next kf_6_2_H0 (by decide)
private lemma kf_6_2_H2 : ∀ A ∈ tableSearch 6 2 2, A ∈ kf_6_2_L2 :=
  mem_tableSearch_next kf_6_2_H1 (by decide)
private lemma kf_6_2_H3 : ∀ A ∈ tableSearch 6 2 3, A ∈ kf_6_2_L3 :=
  mem_tableSearch_next kf_6_2_H2 (by decide)
private lemma kf_6_2_H4 : ∀ A ∈ tableSearch 6 2 4, A ∈ kf_6_2_L4 :=
  mem_tableSearch_next kf_6_2_H3 (by decide)
private lemma kf_6_2_H5 : ∀ A ∈ tableSearch 6 2 5, A ∈ kf_6_2_L5 :=
  mem_tableSearch_next kf_6_2_H4 (by decide)
private lemma kf_6_2_H6 : ∀ A ∈ tableSearch 6 2 6, A ∈ kf_6_2_L6 :=
  mem_tableSearch_next kf_6_2_H5 (by decide)

private lemma kf_6_2_Branch : branchCover 6 2 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_6_2_H6 A hA
  exact absurd hmem (by simp [kf_6_2_L6])
private def kf_6_4_L0 : List (List (List ℕ)) := [[]]
private def kf_6_4_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]], [[1, 2, 4, 5]]]
private def kf_6_4_L2 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 3, 5]],
      [[1, 2, 3, 4], [0, 2, 4, 5]],
      [[1, 2, 4, 5], [0, 2, 3, 4]],
      [[1, 2, 4, 5], [0, 3, 4, 5]]
    ]
private def kf_6_4_L3 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]], [[1, 2, 3, 4], [0, 2, 4, 5], [0, 1, 3, 5]], [[1, 2, 4, 5], [0, 2, 3, 4], [0, 1, 3, 5]]]
private def kf_6_4_L4 : List (List (List ℕ)) :=
    []
private def kf_6_4_L5 : List (List (List ℕ)) :=
    []
private def kf_6_4_L6 : List (List (List ℕ)) :=
    []

private lemma kf_6_4_H0 : ∀ A ∈ tableSearch 6 4 0, A ∈ kf_6_4_L0 := fun _ h => h
private lemma kf_6_4_H1 : ∀ A ∈ tableSearch 6 4 1, A ∈ kf_6_4_L1 :=
  mem_tableSearch_next kf_6_4_H0 (by decide)
private lemma kf_6_4_H2 : ∀ A ∈ tableSearch 6 4 2, A ∈ kf_6_4_L2 :=
  mem_tableSearch_next kf_6_4_H1 (by decide)
private lemma kf_6_4_H3 : ∀ A ∈ tableSearch 6 4 3, A ∈ kf_6_4_L3 :=
  mem_tableSearch_next kf_6_4_H2 (by decide)
private lemma kf_6_4_H4 : ∀ A ∈ tableSearch 6 4 4, A ∈ kf_6_4_L4 :=
  mem_tableSearch_next kf_6_4_H3 (by decide)
private lemma kf_6_4_H5 : ∀ A ∈ tableSearch 6 4 5, A ∈ kf_6_4_L5 :=
  mem_tableSearch_next kf_6_4_H4 (by decide)
private lemma kf_6_4_H6 : ∀ A ∈ tableSearch 6 4 6, A ∈ kf_6_4_L6 :=
  mem_tableSearch_next kf_6_4_H5 (by decide)

private lemma kf_6_4_Branch : branchCover 6 4 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_6_4_H6 A hA
  exact absurd hmem (by simp [kf_6_4_L6])
private def kf_6_6_L0 : List (List (List ℕ)) := [[]]
private def kf_6_6_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]]]
private def kf_6_6_L2 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5]]]
private def kf_6_6_L3 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]]]
private def kf_6_6_L4 : List (List (List ℕ)) :=
    []
private def kf_6_6_L5 : List (List (List ℕ)) :=
    []
private def kf_6_6_L6 : List (List (List ℕ)) :=
    []

private lemma kf_6_6_H0 : ∀ A ∈ tableSearch 6 6 0, A ∈ kf_6_6_L0 := fun _ h => h
private lemma kf_6_6_H1 : ∀ A ∈ tableSearch 6 6 1, A ∈ kf_6_6_L1 :=
  mem_tableSearch_next kf_6_6_H0 (by decide)
private lemma kf_6_6_H2 : ∀ A ∈ tableSearch 6 6 2, A ∈ kf_6_6_L2 :=
  mem_tableSearch_next kf_6_6_H1 (by decide)
private lemma kf_6_6_H3 : ∀ A ∈ tableSearch 6 6 3, A ∈ kf_6_6_L3 :=
  mem_tableSearch_next kf_6_6_H2 (by decide)
private lemma kf_6_6_H4 : ∀ A ∈ tableSearch 6 6 4, A ∈ kf_6_6_L4 :=
  mem_tableSearch_next kf_6_6_H3 (by decide)
private lemma kf_6_6_H5 : ∀ A ∈ tableSearch 6 6 5, A ∈ kf_6_6_L5 :=
  mem_tableSearch_next kf_6_6_H4 (by decide)
private lemma kf_6_6_H6 : ∀ A ∈ tableSearch 6 6 6, A ∈ kf_6_6_L6 :=
  mem_tableSearch_next kf_6_6_H5 (by decide)

private lemma kf_6_6_Branch : branchCover 6 6 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_6_6_H6 A hA
  exact absurd hmem (by simp [kf_6_6_L6])
private def kf_7_1_L0 : List (List (List ℕ)) := [[]]
private def kf_7_1_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]]]
private def kf_7_1_L2 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 5]], [[1, 2, 3, 4], [0, 5, 6]]]
private def kf_7_1_L3 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 5], [0, 1, 6]], [[1, 2, 3, 4], [0, 5, 6], [0, 3, 5]]]
private def kf_7_1_L4 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 5]],
      [[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 6]],
      [[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 5, 6]],
      [[1, 2, 3, 4], [0, 5, 6], [0, 3, 5], [0, 2, 6]]
    ]
private def kf_7_1_L5 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 5], [0, 3, 6]], [[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 6], [0, 3, 5]]]
private def kf_7_1_L6 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 5], [0, 3, 6], [1, 3, 6]], [[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 6], [0, 3, 5], [1, 4, 6]]]
private def kf_7_1_L7 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 5], [0, 3, 6], [1, 3, 6], [2, 4, 5]], [[1, 2, 3, 4], [0, 2, 5], [0, 1, 6], [0, 4, 6], [0, 3, 5], [1, 4, 6], [2, 3, 5]]]

private lemma kf_7_1_H0 : ∀ A ∈ tableSearch 7 1 0, A ∈ kf_7_1_L0 := fun _ h => h
private lemma kf_7_1_H1 : ∀ A ∈ tableSearch 7 1 1, A ∈ kf_7_1_L1 :=
  mem_tableSearch_next kf_7_1_H0 (by decide)
private lemma kf_7_1_H2 : ∀ A ∈ tableSearch 7 1 2, A ∈ kf_7_1_L2 :=
  mem_tableSearch_next kf_7_1_H1 (by decide)
private lemma kf_7_1_H3 : ∀ A ∈ tableSearch 7 1 3, A ∈ kf_7_1_L3 :=
  mem_tableSearch_next kf_7_1_H2 (by decide)
private lemma kf_7_1_H4 : ∀ A ∈ tableSearch 7 1 4, A ∈ kf_7_1_L4 :=
  mem_tableSearch_next kf_7_1_H3 (by decide)
private lemma kf_7_1_H5 : ∀ A ∈ tableSearch 7 1 5, A ∈ kf_7_1_L5 :=
  mem_tableSearch_next kf_7_1_H4 (by decide)
private lemma kf_7_1_H6 : ∀ A ∈ tableSearch 7 1 6, A ∈ kf_7_1_L6 :=
  mem_tableSearch_next kf_7_1_H5 (by decide)
private lemma kf_7_1_H7 : ∀ A ∈ tableSearch 7 1 7, A ∈ kf_7_1_L7 :=
  mem_tableSearch_next kf_7_1_H6 (by decide)

private lemma kf_7_1_Branch : branchCover 7 1 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_7_1_H7 A hA
  dsimp only [kf_7_1_L7] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  ·
    exact ⟨Diagram.g7B, realizes_of_witness hkm hrep Diagram.g7B [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3, 4, 5, 6] (by decide)⟩
  ·
    exact ⟨Diagram.g7B, realizes_of_witness hkm hrep Diagram.g7B [0, 1, 2, 4, 3, 5, 6] [0, 1, 2, 4, 3, 5, 6] (by decide)⟩
private def kf_7_3_L0 : List (List (List ℕ)) := [[]]
private def kf_7_3_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]], [[1, 3, 4, 5]], [[3, 4, 5, 6]]]
private def kf_7_3_L2 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 3, 5]],
      [[1, 2, 3, 4], [0, 2, 5, 6]],
      [[1, 2, 3, 4], [0, 3, 4, 5]],
      [[1, 2, 3, 4], [0, 3, 5, 6]],
      [[1, 3, 4, 5], [0, 2, 3, 4]],
      [[1, 3, 4, 5], [0, 2, 3, 6]],
      [[1, 3, 4, 5], [0, 3, 4, 6]]
    ]
private def kf_7_3_L3 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 5, 6]],
      [[1, 2, 3, 4], [0, 2, 5, 6], [0, 1, 3, 5]]
    ]
private def kf_7_3_L4 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5], [0, 1, 6]]]
private def kf_7_3_L5 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5], [0, 1, 6], [0, 2, 6]]]
private def kf_7_3_L6 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5], [0, 1, 6], [0, 2, 6], [1, 2, 6]]]
private def kf_7_3_L7 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5], [0, 1, 6], [0, 2, 6], [1, 2, 6], [3, 4, 5]]]

private lemma kf_7_3_H0 : ∀ A ∈ tableSearch 7 3 0, A ∈ kf_7_3_L0 := fun _ h => h
private lemma kf_7_3_H1 : ∀ A ∈ tableSearch 7 3 1, A ∈ kf_7_3_L1 :=
  mem_tableSearch_next kf_7_3_H0 (by decide)
private lemma kf_7_3_H2 : ∀ A ∈ tableSearch 7 3 2, A ∈ kf_7_3_L2 :=
  mem_tableSearch_next kf_7_3_H1 (by decide)
private lemma kf_7_3_Step2 :
    (kf_7_3_L2.all fun B => (nextRows 7 3 B).all fun A => decide (A ∈ kf_7_3_L3)) = true := by
  have hc0 : ([
      [[1, 2, 3, 4], [0, 2, 3, 5]],
      [[1, 2, 3, 4], [0, 2, 5, 6]],
      [[1, 2, 3, 4], [0, 3, 4, 5]],
      [[1, 2, 3, 4], [0, 3, 5, 6]]
    ].all fun B => (nextRows 7 3 B).all fun A => decide (A ∈ kf_7_3_L3)) = true := by decide
  have hc1 : ([[[1, 3, 4, 5], [0, 2, 3, 4]], [[1, 3, 4, 5], [0, 2, 3, 6]], [[1, 3, 4, 5], [0, 3, 4, 6]]].all fun B => (nextRows 7 3 B).all fun A => decide (A ∈ kf_7_3_L3)) = true := by decide
  dsimp only [kf_7_3_L2]
  exact all_append_true hc0 (hc1)
private lemma kf_7_3_H3 : ∀ A ∈ tableSearch 7 3 3, A ∈ kf_7_3_L3 :=
  mem_tableSearch_next kf_7_3_H2 kf_7_3_Step2
private lemma kf_7_3_H4 : ∀ A ∈ tableSearch 7 3 4, A ∈ kf_7_3_L4 :=
  mem_tableSearch_next kf_7_3_H3 (by decide)
private lemma kf_7_3_H5 : ∀ A ∈ tableSearch 7 3 5, A ∈ kf_7_3_L5 :=
  mem_tableSearch_next kf_7_3_H4 (by decide)
private lemma kf_7_3_H6 : ∀ A ∈ tableSearch 7 3 6, A ∈ kf_7_3_L6 :=
  mem_tableSearch_next kf_7_3_H5 (by decide)
private lemma kf_7_3_H7 : ∀ A ∈ tableSearch 7 3 7, A ∈ kf_7_3_L7 :=
  mem_tableSearch_next kf_7_3_H6 (by decide)

private lemma kf_7_3_Branch : branchCover 7 3 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_7_3_H7 A hA
  dsimp only [kf_7_3_L7] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨Diagram.g7A, realizes_of_witness hkm hrep Diagram.g7A [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3, 4, 5, 6] (by decide)⟩
private def kf_7_5_L0 : List (List (List ℕ)) := [[]]
private def kf_7_5_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]], [[1, 2, 3, 5]], [[1, 2, 5, 6]]]
private def kf_7_5_L2 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 3, 5]],
      [[1, 2, 3, 4], [0, 2, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 4, 6]],
      [[1, 2, 3, 5], [0, 2, 5, 6]],
      [[1, 2, 3, 5], [0, 4, 5, 6]],
      [[1, 2, 5, 6], [0, 2, 3, 4]],
      [[1, 2, 5, 6], [0, 2, 3, 5]],
      [[1, 2, 5, 6], [0, 3, 4, 5]],
      [[1, 2, 5, 6], [0, 3, 5, 6]]
    ]
private def kf_7_5_L3 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 3, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 5, 6]],
      [[1, 2, 3, 4], [0, 2, 5, 6], [0, 1, 3, 5]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 4, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 4, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 4, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 5, 6], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 5, 6], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 5, 6], [0, 1, 4, 6]],
      [[1, 2, 5, 6], [0, 2, 3, 4], [0, 1, 3, 5]],
      [[1, 2, 5, 6], [0, 2, 3, 5], [0, 1, 3, 4]],
      [[1, 2, 5, 6], [0, 2, 3, 5], [0, 1, 3, 6]],
      [[1, 2, 5, 6], [0, 2, 3, 5], [0, 1, 4, 6]]
    ]
private def kf_7_5_L4 : List (List (List ℕ)) :=
    []
private def kf_7_5_L5 : List (List (List ℕ)) :=
    []
private def kf_7_5_L6 : List (List (List ℕ)) :=
    []
private def kf_7_5_L7 : List (List (List ℕ)) :=
    []

private lemma kf_7_5_H0 : ∀ A ∈ tableSearch 7 5 0, A ∈ kf_7_5_L0 := fun _ h => h
private lemma kf_7_5_H1 : ∀ A ∈ tableSearch 7 5 1, A ∈ kf_7_5_L1 :=
  mem_tableSearch_next kf_7_5_H0 (by decide)
private lemma kf_7_5_H2 : ∀ A ∈ tableSearch 7 5 2, A ∈ kf_7_5_L2 :=
  mem_tableSearch_next kf_7_5_H1 (by decide)
private lemma kf_7_5_Step2 :
    (kf_7_5_L2.all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L3)) = true := by
  have hc0 : ([
      [[1, 2, 3, 4], [0, 2, 3, 5]],
      [[1, 2, 3, 4], [0, 2, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 3, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L3)) = true := by decide
  have hc1 : ([
      [[1, 2, 3, 5], [0, 2, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 4, 6]],
      [[1, 2, 3, 5], [0, 2, 5, 6]],
      [[1, 2, 3, 5], [0, 4, 5, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L3)) = true := by decide
  have hc2 : ([
      [[1, 2, 5, 6], [0, 2, 3, 4]],
      [[1, 2, 5, 6], [0, 2, 3, 5]],
      [[1, 2, 5, 6], [0, 3, 4, 5]],
      [[1, 2, 5, 6], [0, 3, 5, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L3)) = true := by decide
  dsimp only [kf_7_5_L2]
  exact all_append_true hc0 (all_append_true hc1 (hc2))
private lemma kf_7_5_H3 : ∀ A ∈ tableSearch 7 5 3, A ∈ kf_7_5_L3 :=
  mem_tableSearch_next kf_7_5_H2 kf_7_5_Step2
private lemma kf_7_5_Step3 :
    (kf_7_5_L3.all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by
  have hc0 : ([
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 3, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 5, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  have hc1 : ([
      [[1, 2, 3, 4], [0, 2, 5, 6], [0, 1, 3, 5]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 4, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  have hc2 : ([
      [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 4, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  have hc3 : ([
      [[1, 2, 3, 5], [0, 2, 3, 6], [0, 1, 5, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 4, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  have hc4 : ([
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 4, 5]],
      [[1, 2, 3, 5], [0, 2, 4, 6], [0, 1, 5, 6]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  have hc5 : ([
      [[1, 2, 3, 5], [0, 2, 5, 6], [0, 1, 3, 4]],
      [[1, 2, 3, 5], [0, 2, 5, 6], [0, 1, 3, 6]],
      [[1, 2, 3, 5], [0, 2, 5, 6], [0, 1, 4, 6]],
      [[1, 2, 5, 6], [0, 2, 3, 4], [0, 1, 3, 5]]
    ].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  have hc6 : ([[[1, 2, 5, 6], [0, 2, 3, 5], [0, 1, 3, 4]], [[1, 2, 5, 6], [0, 2, 3, 5], [0, 1, 3, 6]], [[1, 2, 5, 6], [0, 2, 3, 5], [0, 1, 4, 6]]].all fun B => (nextRows 7 5 B).all fun A => decide (A ∈ kf_7_5_L4)) = true := by decide
  dsimp only [kf_7_5_L3]
  exact all_append_true hc0 (all_append_true hc1 (all_append_true hc2 (all_append_true hc3 (all_append_true hc4 (all_append_true hc5 (hc6))))))
private lemma kf_7_5_H4 : ∀ A ∈ tableSearch 7 5 4, A ∈ kf_7_5_L4 :=
  mem_tableSearch_next kf_7_5_H3 kf_7_5_Step3
private lemma kf_7_5_H5 : ∀ A ∈ tableSearch 7 5 5, A ∈ kf_7_5_L5 :=
  mem_tableSearch_next kf_7_5_H4 (by decide)
private lemma kf_7_5_H6 : ∀ A ∈ tableSearch 7 5 6, A ∈ kf_7_5_L6 :=
  mem_tableSearch_next kf_7_5_H5 (by decide)
private lemma kf_7_5_H7 : ∀ A ∈ tableSearch 7 5 7, A ∈ kf_7_5_L7 :=
  mem_tableSearch_next kf_7_5_H6 (by decide)

private lemma kf_7_5_Branch : branchCover 7 5 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_7_5_H7 A hA
  exact absurd hmem (by simp [kf_7_5_L7])
private def kf_7_7_L0 : List (List (List ℕ)) := [[]]
private def kf_7_7_L1 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4]]]
private def kf_7_7_L2 : List (List (List ℕ)) :=
    [[[1, 2, 3, 4], [0, 2, 3, 5]], [[1, 2, 3, 4], [0, 2, 5, 6]]]
private def kf_7_7_L3 : List (List (List ℕ)) :=
    [
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 3, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 5, 6]],
      [[1, 2, 3, 4], [0, 2, 5, 6], [0, 1, 3, 5]]
    ]
private def kf_7_7_L4 : List (List (List ℕ)) :=
    []
private def kf_7_7_L5 : List (List (List ℕ)) :=
    []
private def kf_7_7_L6 : List (List (List ℕ)) :=
    []
private def kf_7_7_L7 : List (List (List ℕ)) :=
    []

private lemma kf_7_7_H0 : ∀ A ∈ tableSearch 7 7 0, A ∈ kf_7_7_L0 := fun _ h => h
private lemma kf_7_7_H1 : ∀ A ∈ tableSearch 7 7 1, A ∈ kf_7_7_L1 :=
  mem_tableSearch_next kf_7_7_H0 (by decide)
private lemma kf_7_7_H2 : ∀ A ∈ tableSearch 7 7 2, A ∈ kf_7_7_L2 :=
  mem_tableSearch_next kf_7_7_H1 (by decide)
private lemma kf_7_7_H3 : ∀ A ∈ tableSearch 7 7 3, A ∈ kf_7_7_L3 :=
  mem_tableSearch_next kf_7_7_H2 (by decide)
private lemma kf_7_7_Step3 :
    (kf_7_7_L3.all fun B => (nextRows 7 7 B).all fun A => decide (A ∈ kf_7_7_L4)) = true := by
  have hc0 : ([
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 3, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 5]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 4, 6]],
      [[1, 2, 3, 4], [0, 2, 3, 5], [0, 1, 5, 6]]
    ].all fun B => (nextRows 7 7 B).all fun A => decide (A ∈ kf_7_7_L4)) = true := by decide
  have hc1 : ([[[1, 2, 3, 4], [0, 2, 5, 6], [0, 1, 3, 5]]].all fun B => (nextRows 7 7 B).all fun A => decide (A ∈ kf_7_7_L4)) = true := by decide
  dsimp only [kf_7_7_L3]
  exact all_append_true hc0 (hc1)
private lemma kf_7_7_H4 : ∀ A ∈ tableSearch 7 7 4, A ∈ kf_7_7_L4 :=
  mem_tableSearch_next kf_7_7_H3 kf_7_7_Step3
private lemma kf_7_7_H5 : ∀ A ∈ tableSearch 7 7 5, A ∈ kf_7_7_L5 :=
  mem_tableSearch_next kf_7_7_H4 (by decide)
private lemma kf_7_7_H6 : ∀ A ∈ tableSearch 7 7 6, A ∈ kf_7_7_L6 :=
  mem_tableSearch_next kf_7_7_H5 (by decide)
private lemma kf_7_7_H7 : ∀ A ∈ tableSearch 7 7 7, A ∈ kf_7_7_L7 :=
  mem_tableSearch_next kf_7_7_H6 (by decide)

private lemma kf_7_7_Branch : branchCover 7 7 := by
  intro m _hm hkm G hG A hA hrep
  have hmem := kf_7_7_H7 A hA
  exact absurd hmem (by simp [kf_7_7_L7])

end M163Work
open M163Work

theorem verifiedM163 : M163 := by
  intro k f hk4 hk7 hfk hpar
  have hcase :
    (k = 4 ∧ f = 0) ∨
    (k = 4 ∧ f = 2) ∨
    (k = 4 ∧ f = 4) ∨
    (k = 5 ∧ f = 1) ∨
    (k = 5 ∧ f = 3) ∨
    (k = 5 ∧ f = 5) ∨
    (k = 6 ∧ f = 0) ∨
    (k = 6 ∧ f = 2) ∨
    (k = 6 ∧ f = 4) ∨
    (k = 6 ∧ f = 6) ∨
    (k = 7 ∧ f = 1) ∨
    (k = 7 ∧ f = 3) ∨
    (k = 7 ∧ f = 5) ∨
    (k = 7 ∧ f = 7) := by
    interval_cases k <;> interval_cases f <;> omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact @kf_4_0_Branch
  · exact @kf_4_2_Branch
  · exact @kf_4_4_Branch
  · exact @kf_5_1_Branch
  · exact @kf_5_3_Branch
  · exact @kf_5_5_Branch
  · exact @kf_6_0_Branch
  · exact @kf_6_2_Branch
  · exact @kf_6_4_Branch
  · exact @kf_6_6_Branch
  · exact @kf_7_1_Branch
  · exact @kf_7_3_Branch
  · exact @kf_7_5_Branch
  · exact @kf_7_7_Branch

end Sphere.Proofs
