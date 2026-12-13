import SphereTasks.Part1TamGraph

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped BigOperators

namespace M162Work

private noncomputable def adjRow {n : ℕ} (G : Fin n → Fin n → Prop) (k i : ℕ) : List ℕ := by
  classical
  exact (List.range k).filter fun j =>
    if hi : i < n then if hj : j < n then decide (G ⟨i, hi⟩ ⟨j, hj⟩) else false else false

private noncomputable def partialTable {n : ℕ} (G : Fin n → Fin n → Prop) (k d : ℕ) :
    List (List ℕ) :=
  (List.range d).map (adjRow G k)

private lemma partialTable_length {n : ℕ} (G : Fin n → Fin n → Prop) (k d : ℕ) :
    (partialTable G k d).length = d := by
  simp [partialTable]

private lemma partialTable_succ {n : ℕ} (G : Fin n → Fin n → Prop) (k d : ℕ) :
    partialTable G k (d + 1) = partialTable G k d ++ [adjRow G k d] := by
  simp [partialTable, List.range_succ]

private lemma mem_adjRow {n : ℕ} (G : Fin n → Fin n → Prop) (k i j : ℕ) :
    j ∈ adjRow G k i ↔ j < k ∧ ∃ hi : i < n, ∃ hj : j < n, G ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  simp only [adjRow, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hj_k, hdec⟩
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [hi, hj, ↓reduceDIte, decide_eq_true_eq] at hdec
        exact ⟨hj_k, hi, hj, hdec⟩
      · simp [hi, hj] at hdec
    · simp [hi] at hdec
  · rintro ⟨hj_k, hi, hj, hG⟩
    refine ⟨hj_k, ?_⟩
    simp [hi, hj, hG]

private lemma adjRow_nodup {n : ℕ} (G : Fin n → Fin n → Prop) (k i : ℕ) :
    (adjRow G k i).Nodup := by
  classical
  exact List.nodup_range.filter _

private lemma adjRow_pairwise {n : ℕ} (G : Fin n → Fin n → Prop) (k i : ℕ) :
    (adjRow G k i).Pairwise (· < ·) := by
  classical
  exact List.pairwise_lt_range.filter _

private lemma partialTable_getD {n : ℕ} (G : Fin n → Fin n → Prop) (k d u : ℕ) :
    ((partialTable G k d)[u]?.getD []) = if u < d then adjRow G k u else [] := by
  by_cases hu : u < d
  · have hget : (partialTable G k d)[u]? = some (adjRow G k u) := by
      simp [partialTable, hu]
    simp [hu, hget]
  · have hlen : (partialTable G k d).length ≤ u := by
      rw [partialTable_length]; exact Nat.le_of_not_lt hu
    have hget : (partialTable G k d)[u]? = none := List.getElem?_eq_none hlen
    simp [hu, hget]

private lemma knownAt_partialTable {n : ℕ} {G : Fin n → Fin n → Prop} (hG : Eligible G)
    {k d : ℕ} (hdk : d ≤ k) (_hkn : k ≤ n) (u v : ℕ) :
    knownAt (partialTable G k d) u v = true ↔
      (u < d ∨ v < d) ∧ u < k ∧ v < k ∧
        ∃ hu : u < n, ∃ hv : v < n, G ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [knownAt, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  rw [partialTable_getD, partialTable_getD]
  constructor
  · rintro (hu | hv)
    · by_cases hud : u < d
      · simp only [hud, ↓reduceIte, mem_adjRow] at hu
        rcases hu with ⟨hv_k, hu_n, hv_n, hGuv⟩
        exact ⟨Or.inl hud, hud.trans_le hdk, hv_k, hu_n, hv_n, hGuv⟩
      · simp [hud] at hu
    · by_cases hvd : v < d
      · simp only [hvd, ↓reduceIte, mem_adjRow] at hv
        rcases hv with ⟨hu_k, hv_n, hu_n, hGvu⟩
        exact ⟨Or.inr hvd, hu_k, hvd.trans_le hdk, hu_n, hv_n, hG.symmetric _ _ hGvu⟩
      · simp [hvd] at hv
  · rintro ⟨hud | hvd, hu_k, hv_k, hu_n, hv_n, hGuv⟩
    · left
      simp only [hud, ↓reduceIte, mem_adjRow]
      exact ⟨hv_k, hu_n, hv_n, hGuv⟩
    · right
      simp only [hvd, ↓reduceIte, mem_adjRow]
      exact ⟨hu_k, hv_n, hu_n, hG.symmetric _ _ hGuv⟩

private lemma near_partialTable_nodup {n : ℕ} (G : Fin n → Fin n → Prop) (k d v : ℕ) :
    (near (partialTable G k d) k v).Nodup :=
  List.nodup_range.filter _

private lemma near_partialTable_pairwise {n : ℕ} (G : Fin n → Fin n → Prop) (k d v : ℕ) :
    (near (partialTable G k d) k v).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma mem_near_partialTable {n : ℕ} {G : Fin n → Fin n → Prop} (hG : Eligible G)
    {k d : ℕ} (hdk : d ≤ k) (hkn : k ≤ n) (v i : ℕ) :
    i ∈ near (partialTable G k d) k v ↔
      (v < d ∨ i < d) ∧ v < k ∧ i < k ∧
        ∃ hv : v < n, ∃ hi : i < n, G ⟨v, hv⟩ ⟨i, hi⟩ := by
  simp only [near, List.mem_filter, List.mem_range]
  rw [knownAt_partialTable hG hdk hkn]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h.2.2.1, h⟩

private lemma list_eq_of_pairwise_lt :
    ∀ {L₁ L₂ : List ℕ}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr (by simp)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp (by simp)) (by simp)
  | x :: xs, y :: ys, hx, hy, h => by
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (h x).mp (by simp)
      have hy_in : y ∈ x :: xs := (h y).mpr (by simp)
      rcases List.mem_cons.mp hx_in with rfl | hxs
      · rfl
      · rcases List.mem_cons.mp hy_in with rfl | hys
        · rfl
        · exact absurd ((List.pairwise_cons.mp hx).1 y hys |>.trans ((List.pairwise_cons.mp hy).1 x hxs)) (lt_irrefl _)
    subst hxy
    congr 1
    apply list_eq_of_pairwise_lt (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
    intro z
    have hz := h z
    simp only [List.mem_cons] at hz
    constructor
    · intro hzx
      have hne : z ≠ x := ((List.pairwise_cons.mp hx).1 z hzx).ne'
      rcases hz.mp (Or.inr hzx) with rfl | hzy
      · exact absurd rfl hne
      · exact hzy
    · intro hzy
      have hne : z ≠ x := ((List.pairwise_cons.mp hy).1 z hzy).ne'
      rcases hz.mpr (Or.inr hzy) with rfl | hzx
      · exact absurd rfl hne
      · exact hzx

private lemma chooseCols_mem_of_pairwise :
    ∀ (xs ys : List ℕ), xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
      (∀ y ∈ ys, y ∈ xs) → ys ∈ chooseCols ys.length xs
  | [], ys, _, _, hsub => by
    cases ys with
    | nil => simp [chooseCols]
    | cons y _ => exact absurd (hsub y (by simp)) (by simp)
  | x :: xs, ys, hxs, hys, hsub => by
    cases ys with
    | nil => simp [chooseCols]
    | cons y ys' =>
      simp only [List.length_cons, chooseCols, List.mem_append, List.mem_map]
      have hy_in : y ∈ x :: xs := hsub y (by simp)
      rcases List.mem_cons.mp hy_in with rfl | hy_xs
      · left
        refine ⟨ys', ?_, rfl⟩
        apply chooseCols_mem_of_pairwise xs ys' (List.pairwise_cons.mp hxs).2
          (List.pairwise_cons.mp hys).2
        intro z hz
        have hlt : y < z := (List.pairwise_cons.mp hys).1 z hz
        have hzin := hsub z (List.mem_cons_of_mem y hz)
        rcases List.mem_cons.mp hzin with rfl | hzs
        · exact absurd hlt (lt_irrefl _)
        · exact hzs
      · right
        have hxy : x < y := (List.pairwise_cons.mp hxs).1 y hy_xs
        apply chooseCols_mem_of_pairwise xs (y :: ys') (List.pairwise_cons.mp hxs).2 hys
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hy_xs
        · have hyz : y < z := (List.pairwise_cons.mp hys).1 z hzs
          have hxz : x < z := hxy.trans hyz
          have hzin := hsub z (List.mem_cons_of_mem y hzs)
          rcases List.mem_cons.mp hzin with rfl | hzx
          · exact absurd hxz (lt_irrefl _)
          · exact hzx

private lemma list_card_le_ncard {n : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (P : Fin n → Prop) (hsub : ∀ x ∈ L, ∃ hx : x < n, P ⟨x, hx⟩) :
    L.length ≤ {x : Fin n | P x}.ncard := by
  classical
  let Lp : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) fun x hx => (hsub x hx).1
  have hlen : Lp.length = L.length := List.length_pmap
  have hndp : Lp.Nodup :=
    hnd.pmap fun _ _ _ _ heq => congrArg Fin.val heq
  have hsub_set : (Lp.toFinset : Set (Fin n)) ⊆ {x : Fin n | P x} := by
    intro x hx
    rw [Finset.mem_coe, List.mem_toFinset] at hx
    rcases List.mem_pmap.mp hx with ⟨y, hy, rfl⟩
    exact (hsub y hy).2
  calc
    L.length = Lp.length := hlen.symm
    _ = Lp.toFinset.card := (List.toFinset_card_of_nodup hndp).symm
    _ = (Lp.toFinset : Set (Fin n)).ncard := (Set.ncard_coe_finset Lp.toFinset).symm
    _ ≤ {x : Fin n | P x}.ncard := Set.ncard_le_ncard hsub_set (Set.toFinite _)

private lemma length_flatMap_eq_pairMap {α β : Type*} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.flatMap fun a => (f a).map fun b => (a, b)).length := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]

private lemma nodup_flatMap_pairMap {α β : Type*} (L : List α) (f : α → List β)
    (hL : L.Nodup) (hf : ∀ a, (f a).Nodup) :
    (L.flatMap fun a => (f a).map fun b => (a, b)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (hf a).map (fun _ _ h => (Prod.ext_iff.mp h).2), ?_⟩
  refine List.Pairwise.imp (fun {a b} hne p hp1 hp2 => ?_) hL
  rw [List.mem_map] at hp1 hp2
  rcases hp1 with ⟨_, _, rfl⟩
  rcases hp2 with ⟨_, _, hEq⟩
  exact hne (Prod.ext_iff.mp hEq).1.symm

private lemma prod_list_card_le_ncard {n : ℕ} {L : List (ℕ × ℕ)} (hnd : L.Nodup)
    (P : Fin n × Fin n → Prop)
    (hsub : ∀ p ∈ L, ∃ h1 : p.1 < n, ∃ h2 : p.2 < n, P (⟨p.1, h1⟩, ⟨p.2, h2⟩)) :
    L.length ≤ {e : Fin n × Fin n | P e}.ncard := by
  classical
  let Lp : List (Fin n × Fin n) :=
    L.pmap (fun (p : ℕ × ℕ) (hp : p.1 < n ∧ p.2 < n) => ((⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) : Fin n × Fin n))
      fun p hp => ⟨(hsub p hp).1, (hsub p hp).2.1⟩
  have hlen : Lp.length = L.length := List.length_pmap
  have hndp : Lp.Nodup := hnd.pmap fun p q _ _ heq => by
    have h1 := congrArg (fun e : Fin n × Fin n => e.1.val) heq
    have h2 := congrArg (fun e : Fin n × Fin n => e.2.val) heq
    exact Prod.ext h1 h2
  have hsub_set : (Lp.toFinset : Set (Fin n × Fin n)) ⊆ {e : Fin n × Fin n | P e} := by
    intro e he
    rw [Finset.mem_coe, List.mem_toFinset] at he
    rcases List.mem_pmap.mp he with ⟨p, hp, rfl⟩
    exact (hsub p hp).2.2
  calc
    L.length = Lp.length := hlen.symm
    _ = Lp.toFinset.card := (List.toFinset_card_of_nodup hndp).symm
    _ = (Lp.toFinset : Set (Fin n × Fin n)).ncard := (Set.ncard_coe_finset Lp.toFinset).symm
    _ ≤ {e : Fin n × Fin n | P e}.ncard := Set.ncard_le_ncard hsub_set (Set.toFinite _)

private lemma valency_pos_lt_k {n k f : ℕ} (hf : f ≤ k)
    {G : Fin n → Fin n → Prop} (hdeg : byDegree G k f)
    {u v : Fin n} (hGuv : G u v) : u.val < k := by
  by_contra hge
  rw [not_lt] at hge
  have hval0 : valency G u = 0 := by
    have hd := hdeg u
    simp only [requiredDegree] at hd
    have hnf : ¬ (u.val < f) := by omega
    have hnk : ¬ (u.val < k) := by omega
    simp [hnf, hnk] at hd
    exact hd
  have h1 : 1 ≤ valency G u := by
    simpa [valency] using
      list_card_le_ncard (L := [v.val]) (List.nodup_singleton v.val) (fun z => G u z)
        (fun x hx => by
          rw [List.mem_singleton] at hx
          subst hx
          exact ⟨v.isLt, by simpa using hGuv⟩)
  omega

private lemma adjRow_length_eq_valency {n k f : ℕ} (_hkn : k ≤ n) (hf : f ≤ k)
    {G : Fin n → Fin n → Prop} (hG : Eligible G) (hdeg : byDegree G k f)
    (i : Fin n) :
    (adjRow G k i.val).length = valency G i := by
  classical
  have hj_lt : ∀ j : Fin n, G i j → j.val < k :=
    fun j hij => valency_pos_lt_k hf hdeg (hG.symmetric i j hij)
  have hsub : ∀ x ∈ adjRow G k i.val, ∃ hx : x < n, G i ⟨x, hx⟩ := by
    intro x hx
    rcases (mem_adjRow G k i.val x).mp hx with ⟨_, hi_n, hx_n, hGix⟩
    exact ⟨hx_n, by simpa using hGix⟩
  let Lp : List (Fin n) :=
    (adjRow G k i.val).pmap (fun x hx => ⟨x, hx⟩) fun x hx => (hsub x hx).1
  have hlen : Lp.length = (adjRow G k i.val).length := List.length_pmap
  have hndp : Lp.Nodup :=
    (adjRow_nodup G k i.val).pmap fun _ _ _ _ heq => congrArg Fin.val heq
  have hset : (Lp.toFinset : Set (Fin n)) = {j : Fin n | G i j} := by
    ext j
    simp only [Finset.mem_coe, List.mem_toFinset, Lp, List.mem_pmap, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hsub x hx).2
    · intro hij
      refine ⟨j.val, (mem_adjRow G k i.val j.val).mpr ?_, Fin.ext rfl⟩
      exact ⟨hj_lt j hij, i.isLt, j.isLt, by simpa using hij⟩
  calc
    (adjRow G k i.val).length = Lp.length := hlen.symm
    _ = Lp.toFinset.card := (List.toFinset_card_of_nodup hndp).symm
    _ = (Lp.toFinset : Set (Fin n)).ncard := (Set.ncard_coe_finset Lp.toFinset).symm
    _ = valency G i := by rw [hset]; rfl

private lemma partialTable_mem_tableSearch {n k f d : ℕ} (hkn : k ≤ n) (hf : f ≤ k)
    (hdk : d ≤ k) (G : Fin n → Fin n → Prop) (hG : Eligible G)
    (hdeg : byDegree G k f) (hpref : prefixOrder G) :
    partialTable G k d ∈ tableSearch k f d := by
  induction d with
  | zero => simp [partialTable, tableSearch]
  | succ d ih =>
    have hdk' : d ≤ k := Nat.le_of_lt hdk
    have hd_lt_k : d < k := hdk
    have hd_lt_n : d < n := hd_lt_k.trans_le hkn
    have hih := ih hdk'
    let A := partialTable G k d
    let left := near A k d
    let C := (adjRow G k d).filter fun j => decide (d < j)
    have hC_nd : C.Nodup := (adjRow_nodup G k d).filter _
    have hC_pw : C.Pairwise (· < ·) := (adjRow_pairwise G k d).filter _
    have hleft_lt : ∀ x ∈ left, x < d := by
      intro x hx
      rcases (mem_near_partialTable hG hdk' hkn d x).mp hx with ⟨hxd | hxd, _⟩
      · exact absurd hxd (lt_irrefl _)
      · exact hxd
    have hC_gt : ∀ x ∈ C, d < x := by
      intro x hx
      simpa [C] using (List.mem_filter.mp hx).2
    have hleftC_pw : (left ++ C).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨near_partialTable_pairwise G k d d, hC_pw, ?_⟩
      intro x hx y hy
      exact (hleft_lt x hx).trans (hC_gt y hy)
    have hleftC_eq : left ++ C = adjRow G k d := by
      apply list_eq_of_pairwise_lt hleftC_pw (adjRow_pairwise G k d)
      intro x
      simp only [List.mem_append, left, C, List.mem_filter, decide_eq_true_eq]
      rw [mem_near_partialTable hG hdk' hkn d x, mem_adjRow]
      constructor
      · rintro (⟨_, _, hxk, hd_n, hx_n, hGdx⟩ | ⟨hmem, _⟩)
        · exact ⟨hxk, hd_n, hx_n, hGdx⟩
        · exact hmem
      · rintro ⟨hxk, hd_n, hx_n, hGdx⟩
        rcases lt_trichotomy x d with hxd | rfl | hdx
        · exact Or.inl ⟨Or.inr hxd, hd_lt_k, hxk, hd_n, hx_n, hGdx⟩
        · exact absurd hGdx (hG.loopless _)
        · exact Or.inr ⟨⟨hxk, hd_n, hx_n, hGdx⟩, hdx⟩
    have hlen_sum : left.length + C.length = requiredDegree k f d := by
      have hlen_eq : (left ++ C).length = (adjRow G k d).length := congrArg List.length hleftC_eq
      rw [List.length_append] at hlen_eq
      have hval := adjRow_length_eq_valency hkn hf hG hdeg ⟨d, hd_lt_n⟩
      have hdeg_d := hdeg ⟨d, hd_lt_n⟩
      exact hlen_eq.trans (hval.trans hdeg_d)
    have hC_len : C.length = requiredDegree k f d - left.length := by omega
    have hC_free : ∀ j ∈ C,
        j ∈ (List.range k).filter fun j =>
          decide (d < j ∧ (near A k j).length < requiredDegree k f j) := by
      intro j hj
      have hjd : d < j := hC_gt j hj
      have hj_adj : j ∈ adjRow G k d := (List.mem_filter.mp hj).1
      rcases (mem_adjRow G k d j).mp hj_adj with ⟨hjk, hd_n, hj_n, hGdj⟩
      have hjn : j < n := hj_n
      let d_fin : Fin n := ⟨d, hd_n⟩
      let j_fin : Fin n := ⟨j, hjn⟩
      have hGjd : G j_fin d_fin := hG.symmetric d_fin j_fin hGdj
      have hd_notin : d ∉ near A k j := by
        intro hd_mem
        rcases (mem_near_partialTable hG hdk' hkn j d).mp hd_mem with ⟨hjd' | hdd, _⟩
        · omega
        · exact lt_irrefl d hdd
      have hlist_nd : (d :: near A k j).Nodup :=
        List.nodup_cons.mpr ⟨hd_notin, near_partialTable_nodup G k d j⟩
      have hsub_j : ∀ x ∈ d :: near A k j, ∃ hx : x < n, G j_fin ⟨x, hx⟩ := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_near
        · exact ⟨hd_n, hGjd⟩
        · rcases (mem_near_partialTable hG hdk' hkn j x).mp hx_near with ⟨_, _, _, hj_n', hx_n', hGjx⟩
          exact ⟨hx_n', by simpa using hGjx⟩
      have hcard := list_card_le_ncard hlist_nd (fun z => G j_fin z) hsub_j
      have hval_j : {z : Fin n | G j_fin z}.ncard = requiredDegree k f j := by
        change valency G j_fin = requiredDegree k f j
        exact hdeg j_fin
      simp only [List.length_cons] at hcard
      have hlt_deg : (near A k j).length < requiredDegree k f j := by omega
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hjk, hjd, hlt_deg⟩
    have hC_choices : C ∈ chooseCols (requiredDegree k f d - left.length)
        ((List.range k).filter fun j =>
          decide (d < j ∧ (near A k j).length < requiredDegree k f j)) := by
      rw [← hC_len]
      exact chooseCols_mem_of_pairwise _ C (List.pairwise_lt_range.filter _) hC_pw hC_free
    have hC_ord : (C.all fun b =>
        let a := b - 1
        decide (d < a ∧ requiredDegree k f a = requiredDegree k f b ∧ near A k a = near A k b) ==
          false || C.contains a) = true := by
      rw [List.all_eq_true]
      intro b hb
      let a := b - 1
      by_cases hcond :
          d < a ∧ requiredDegree k f a = requiredDegree k f b ∧ near A k a = near A k b
      · rcases hcond with ⟨hda, hreq, hnear⟩
        have hb_adj : b ∈ adjRow G k d := (List.mem_filter.mp hb).1
        rcases (mem_adjRow G k d b).mp hb_adj with ⟨hbk, hd_n, hb_n, hGdb⟩
        have ha_lt_b : a < b := by omega
        have ha_lt_k : a < k := ha_lt_b.trans hbk
        have ha_lt_n : a < n := ha_lt_k.trans_le hkn
        let d_fin : Fin n := ⟨d, hd_n⟩
        let a_fin : Fin n := ⟨a, ha_lt_n⟩
        let b_fin : Fin n := ⟨b, hb_n⟩
        have hda_fin : d_fin < a_fin := hda
        have hab_val : a_fin.val + 1 = b_fin.val := by
          dsimp [a_fin, b_fin, a]
          omega
        have hval_eq : valency G a_fin = valency G b_fin := by
          rw [hdeg a_fin, hdeg b_fin, hreq]
        have hprefix : ∀ h : Fin n, h < d_fin → (G h a_fin ↔ G h b_fin) := by
          intro h hh
          have hhd : h.val < d := hh
          have hhk : h.val < k := hhd.trans hd_lt_k
          have ha_iff : h.val ∈ near A k a ↔ G h a_fin := by
            rw [mem_near_partialTable hG hdk' hkn a h.val]
            constructor
            · rintro ⟨_, _, _, ha', hh', hGah⟩
              exact hG.symmetric _ _ (by simpa [a_fin] using hGah)
            · intro hGha
              exact ⟨Or.inr hhd, ha_lt_k, hhk, ha_lt_n, h.isLt, hG.symmetric _ _ hGha⟩
          have hb_iff : h.val ∈ near A k b ↔ G h b_fin := by
            rw [mem_near_partialTable hG hdk' hkn b h.val]
            constructor
            · rintro ⟨_, _, _, hb', hh', hGbh⟩
              exact hG.symmetric _ _ (by simpa [b_fin] using hGbh)
            · intro hGhb
              exact ⟨Or.inr hhd, hbk, hhk, hb_n, h.isLt, hG.symmetric _ _ hGhb⟩
          rw [← ha_iff, ← hb_iff, hnear]
        have hGda : G d_fin a_fin := hpref d_fin a_fin b_fin hda_fin hab_val hval_eq hprefix hGdb
        have ha_C : a ∈ C := by
          simp only [C, List.mem_filter, decide_eq_true_eq]
          exact ⟨(mem_adjRow G k d a).mpr ⟨ha_lt_k, hd_n, ha_lt_n, hGda⟩, hda⟩
        simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
        exact Or.inr ha_C
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not]
        exact Or.inl hcond
    have hlocal : localTest k f (partialTable G k (d + 1)) = true := by
      let A' := partialTable G k (d + 1)
      change ((List.range k).all fun v =>
        let N := near A' k v
        decide (N.length ≤ requiredDegree k f v) &&
        (List.range v).all (fun w => decide ((N.filter (knownAt A' w)).length ≤ 2)) &&
        decide (((N.flatMap fun i => N.filter (knownAt A' i)).length) ≤
          if v < f then 6 else 2)) = true
      rw [List.all_eq_true]
      intro v hv_range
      have hv_k : v < k := List.mem_range.mp hv_range
      have hv_n : v < n := hv_k.trans_le hkn
      let v_fin : Fin n := ⟨v, hv_n⟩
      let N := near A' k v
      have hN_nd : N.Nodup := near_partialTable_nodup G k (d + 1) v
      have hN_sub : ∀ x ∈ N, ∃ hx : x < n, G v_fin ⟨x, hx⟩ := by
        intro x hx
        rcases (mem_near_partialTable hG hdk hkn v x).mp hx with ⟨_, _, _, hv', hx', hGvx⟩
        exact ⟨hx', by simpa [v_fin] using hGvx⟩
      have h1 : decide (N.length ≤ requiredDegree k f v) = true := by
        rw [decide_eq_true_eq]
        have hcard := list_card_le_ncard hN_nd (fun z => G v_fin z) hN_sub
        have hval_v : {z : Fin n | G v_fin z}.ncard = requiredDegree k f v := by
          change valency G v_fin = requiredDegree k f v
          exact hdeg v_fin
        omega
      have h2 : (List.range v).all (fun w => decide ((N.filter (knownAt A' w)).length ≤ 2)) = true := by
        rw [List.all_eq_true]
        intro w hw_range
        have hwv : w < v := List.mem_range.mp hw_range
        have hwk : w < k := hwv.trans hv_k
        have hwn : w < n := hwk.trans_le hkn
        let w_fin : Fin n := ⟨w, hwn⟩
        have hne_vw : v_fin ≠ w_fin := by
          intro h
          have : v = w := congrArg Fin.val h
          omega
        have hNw_nd : (N.filter (knownAt A' w)).Nodup := hN_nd.filter _
        have hNw_sub : ∀ x ∈ N.filter (knownAt A' w),
            ∃ hx : x < n, G v_fin ⟨x, hx⟩ ∧ G w_fin ⟨x, hx⟩ := by
          intro x hx
          rcases List.mem_filter.mp hx with ⟨hxN, hkw⟩
          rcases hN_sub x hxN with ⟨hx_n, hGvx⟩
          rcases (knownAt_partialTable hG hdk hkn w x).mp hkw with ⟨_, _, _, hw', hx', hGwx⟩
          exact ⟨hx_n, hGvx, by simpa [w_fin] using hGwx⟩
        have hcard := list_card_le_ncard hNw_nd (fun z => G v_fin z ∧ G w_fin z) hNw_sub
        have hcom := hG.common v_fin w_fin hne_vw
        rw [decide_eq_true_eq]
        omega
      have h3 : decide (((N.flatMap fun i => N.filter (knownAt A' i)).length) ≤
          if v < f then 6 else 2) = true := by
        rw [decide_eq_true_eq]
        let L := N.flatMap fun i => (N.filter (knownAt A' i)).map fun j => (i, j)
        have hL_len : (N.flatMap fun i => N.filter (knownAt A' i)).length = L.length :=
          length_flatMap_eq_pairMap N fun i => N.filter (knownAt A' i)
        have hL_nd : L.Nodup :=
          nodup_flatMap_pairMap N (fun i => N.filter (knownAt A' i)) hN_nd fun i => hN_nd.filter _
        have hL_sub : ∀ p ∈ L, ∃ h1 : p.1 < n, ∃ h2 : p.2 < n,
            G v_fin ⟨p.1, h1⟩ ∧ G v_fin ⟨p.2, h2⟩ ∧ G ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
          intro p hp
          rcases List.mem_flatMap.mp hp with ⟨i, hiN, hp_map⟩
          rcases List.mem_map.mp hp_map with ⟨j, hj_fil, rfl⟩
          rcases List.mem_filter.mp hj_fil with ⟨hjN, hknow⟩
          rcases hN_sub i hiN with ⟨hi_n, hGvi⟩
          rcases hN_sub j hjN with ⟨hj_n, hGvj⟩
          rcases (knownAt_partialTable hG hdk hkn i j).mp hknow with ⟨_, _, _, hi', hj', hGij⟩
          exact ⟨hi_n, hj_n, hGvi, hGvj, by simpa using hGij⟩
        have hcard := prod_list_card_le_ncard hL_nd
          (fun e => G v_fin e.1 ∧ G v_fin e.2 ∧ G e.1 e.2) hL_sub
        have htri := hG.triangles v_fin
        have hdeg_v : valency G v_fin = requiredDegree k f v := hdeg v_fin
        have hcmp : (if valency G v_fin = 3 then 2 else 6) = if v < f then 6 else 2 := by
          rw [hdeg_v]
          dsimp only [requiredDegree]
          by_cases hvf : v < f
          · simp [hvf]
          · simp [hvf, hv_k]
        omega
      simp only [Bool.and_eq_true]
      exact ⟨⟨h1, h2⟩, h3⟩
    rw [partialTable_succ]
    change A ++ [adjRow G k d] ∈ (tableSearch k f d).flatMap (nextRows k f)
    rw [List.mem_flatMap]
    refine ⟨A, hih, ?_⟩
    have hAlen : A.length = d := partialTable_length G k d
    unfold nextRows
    rw [hAlen]
    simp only [List.mem_filter, List.mem_map]
    refine ⟨⟨C, ⟨hC_choices, hC_ord⟩, ?_⟩, ?_⟩
    · change A ++ [left ++ C] = A ++ [adjRow G k d]
      rw [hleftC_eq]
    · dsimp only [A]
      rw [← partialTable_succ]
      exact hlocal

end M162Work
open M162Work

theorem verifiedM162 : M162 := by
  intro n k f _hn _hk hkn hf G hG hdeg hpref
  let A := partialTable G k k
  refine ⟨A, partialTable_mem_tableSearch hkn hf (le_refl k) G hG hdeg hpref, ?_⟩
  intro i j
  rw [partialTable_getD]
  by_cases hik : i.val < k
  · simp only [hik, ↓reduceIte, mem_adjRow]
    constructor
    · intro hGij
      have hjk : j.val < k := valency_pos_lt_k hf hdeg (hG.symmetric i j hGij)
      exact ⟨hjk, i.isLt, j.isLt, by simpa using hGij⟩
    · rintro ⟨_, hi_n, hj_n, hGij⟩
      simpa using hGij
  · simp only [hik, ↓reduceIte, List.not_mem_nil, iff_false]
    intro hGij
    exact hik (valency_pos_lt_k hf hdeg hGij)

end Sphere.Proofs
