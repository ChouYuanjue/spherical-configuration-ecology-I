import SphereTasks.Part8C

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Sphere.Tasks

namespace SphereWork.M861.Recovery

abbrev E7 := ChordIndex 7

def endpoints (e : E7) : Finset (Fin 7) := {e.1.1, e.1.2}

lemma endpoints_card (e : E7) : (endpoints e).card = 2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  simp [endpoints, hne]

lemma mem_endpoints_iff (e : E7) (v : Fin 7) :
    v ∈ endpoints e ↔ v = e.1.1 ∨ v = e.1.2 := by
  simp [endpoints]

def incident (v : Fin 7) (e : E7) : Prop := v = e.1.1 ∨ v = e.1.2

lemma incident_iff_mem (v : Fin 7) (e : E7) : incident v e ↔ v ∈ endpoints e := by
  simp [incident, endpoints]

def Adj (e f : E7) : Prop := e ≠ f ∧ ∃ v : Fin 7, incident v e ∧ incident v f

def cliqueEdges (S : Finset (Fin 7)) : Finset E7 :=
  Finset.univ.filter (fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S)

lemma mem_cliqueEdges {S : Finset (Fin 7)} {e : E7} :
    e ∈ cliqueEdges S ↔ e.1.1 ∈ S ∧ e.1.2 ∈ S := by
  simp [cliqueEdges]

lemma endpoints_subset_of_mem_cliqueEdges {S : Finset (Fin 7)} {e : E7}
    (h : e ∈ cliqueEdges S) : endpoints e ⊆ S := by
  intro v hv
  rw [mem_endpoints_iff] at hv
  rcases hv with hv | hv <;> simp [hv, (mem_cliqueEdges.mp h)]

lemma cliqueEdges_eq_empty_of_card_lt_two {S : Finset (Fin 7)} (hS : S.card < 2) :
    cliqueEdges S = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro he
  have hsub := endpoints_subset_of_mem_cliqueEdges he
  have hle := Finset.card_le_card hsub
  rw [endpoints_card] at hle
  omega

lemma cliqueEdges_inj_of_card_ge_two {S T : Finset (Fin 7)}
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card)
    (h : cliqueEdges S = cliqueEdges T) : S = T := by
  classical
  have hsub : S ⊆ T := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
    have hvw : v ≠ w := Ne.symm hwv
    let e : E7 := if hlt : v < w then ⟨(v,w),hlt⟩ else ⟨(w,v), lt_of_le_of_ne (le_of_not_gt hlt) hwv⟩
    have heS : e ∈ cliqueEdges S := by
      rw [mem_cliqueEdges]
      dsimp [e]
      by_cases hlt : v < w
      · simp [hlt, hv, hw]
      · simp [hlt, hv, hw]
    rw [h] at heS
    have := endpoints_subset_of_mem_cliqueEdges heS
    apply this
    by_cases hlt : v < w <;> simp [e, hlt, endpoints]
  have hsub' : T ⊆ S := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) v
    have hvw : v ≠ w := Ne.symm hwv
    let e : E7 := if hlt : v < w then ⟨(v,w),hlt⟩ else ⟨(w,v), lt_of_le_of_ne (le_of_not_gt hlt) hwv⟩
    have heT : e ∈ cliqueEdges T := by
      rw [mem_cliqueEdges]
      dsimp [e]
      by_cases hlt : v < w
      · simp [hlt, hv, hw]
      · simp [hlt, hv, hw]
    rw [← h] at heT
    have := endpoints_subset_of_mem_cliqueEdges heT
    apply this
    by_cases hlt : v < w <;> simp [e, hlt, endpoints]
  exact Finset.Subset.antisymm hsub hsub'

lemma cliqueEdges_inj_on_card4 {S T : Finset (Fin 7)}
    (hS : S.card = 4) (hT : T.card = 4)
    (h : cliqueEdges S = cliqueEdges T) : S = T :=
  cliqueEdges_inj_of_card_ge_two (by omega) (by omega) h

lemma cliqueEdges_inj_on_card3 {S T : Finset (Fin 7)}
    (hS : S.card = 3) (hT : T.card = 3)
    (h : cliqueEdges S = cliqueEdges T) : S = T :=
  cliqueEdges_inj_of_card_ge_two (by omega) (by omega) h

def BadFamily (bad : Finset (Finset (Fin 7))) : Prop :=
  (∀ T ∈ bad, T.card = 3) ∧
  (∀ T₁ ∈ bad, ∀ T₂ ∈ bad, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ 1)

lemma BadFamily.card_eq_three {bad : Finset (Finset (Fin 7))}
    (hb : BadFamily bad) {T : Finset (Fin 7)} (hT : T ∈ bad) : T.card = 3 := hb.1 T hT

lemma BadFamily.inter_le_one {bad : Finset (Finset (Fin 7))}
    (hb : BadFamily bad) {T₁ T₂ : Finset (Fin 7)}
    (hT₁ : T₁ ∈ bad) (hT₂ : T₂ ∈ bad) (hne : T₁ ≠ T₂) :
    (T₁ ∩ T₂).card ≤ 1 := hb.2 T₁ hT₁ T₂ hT₂ hne

lemma BadFamily.eq_of_subset_pair {bad : Finset (Finset (Fin 7))}
    (hb : BadFamily bad) {T₁ T₂ : Finset (Fin 7)}
    (hT₁ : T₁ ∈ bad) (hT₂ : T₂ ∈ bad)
    {a b : Fin 7} (hab : a ≠ b) (ha₁ : a ∈ T₁) (hb₁ : b ∈ T₁)
    (ha₂ : a ∈ T₂) (hb₂ : b ∈ T₂) : T₁ = T₂ := by
  by_contra hne
  have hint : ({a, b} : Finset (Fin 7)) ⊆ T₁ ∩ T₂ := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [ha₁,hb₁,ha₂,hb₂]
  have hcard : ({a, b} : Finset (Fin 7)).card ≤ (T₁ ∩ T₂).card := Finset.card_le_card hint
  have h2 : ({a, b} : Finset (Fin 7)).card = 2 := by simp [hab]
  have hle := hb.inter_le_one hT₁ hT₂ hne
  omega

lemma BadFamily.bad_subset_four_le_one {bad : Finset (Finset (Fin 7))}
    (hb : BadFamily bad) {A : Finset (Fin 7)} (hA : A.card = 4) :
    (bad.filter (fun T => T ⊆ A)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro T₁ hT₁ T₂ hT₂
  rw [Finset.mem_filter] at hT₁ hT₂
  by_contra hne
  have h1 : T₁.card = 3 := hb.card_eq_three hT₁.1
  have h2 : T₂.card = 3 := hb.card_eq_three hT₂.1
  have hinter : 2 ≤ (T₁ ∩ T₂).card := by
    have hu : (T₁ ∪ T₂) ⊆ A := Finset.union_subset hT₁.2 hT₂.2
    have hle : (T₁ ∪ T₂).card ≤ A.card := Finset.card_le_card hu
    have hcard := Finset.card_union_add_card_inter T₁ T₂
    omega
  have hle := hb.inter_le_one hT₁.1 hT₂.1 hne
  omega

def valid4 (bad : Finset (Finset (Fin 7))) (A : Finset (Fin 7)) : Prop :=
  A.card = 4 ∧ ∀ T ∈ bad, ¬ T ⊆ A

lemma valid4_iff_no_bad_filter {bad : Finset (Finset (Fin 7))} {A : Finset (Fin 7)}
    (hA : A.card = 4) :
    valid4 bad A ↔ (bad.filter (fun T => T ⊆ A)).card = 0 := by
  classical
  constructor
  · intro hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT hsub
    exact hv.2 T hT hsub
  · intro h0
    refine ⟨hA, ?_⟩
    intro T hT hsub
    have hmem : T ∈ bad.filter (fun T => T ⊆ A) := Finset.mem_filter.mpr ⟨hT, hsub⟩
    have hempty := Finset.card_eq_zero.mp h0
    have hmem0 : T ∈ (∅ : Finset (Finset (Fin 7))) := by
      rw [← hempty]
      exact hmem
    exact Finset.notMem_empty T hmem0

open Classical in
noncomputable def cCount (bad : Finset (Finset (Fin 7))) (e f : E7) : ℕ :=
  (Finset.univ.filter (fun A : Finset (Fin 7) =>
    valid4 bad A ∧ e.1.1 ∈ A ∧ e.1.2 ∈ A ∧ f.1.1 ∈ A ∧ f.1.2 ∈ A)).card

lemma cCount_eq_zero_iff {bad : Finset (Finset (Fin 7))} {e f : E7} :
    cCount bad e f = 0 ↔
      ∀ A : Finset (Fin 7), valid4 bad A →
        ¬ (e.1.1 ∈ A ∧ e.1.2 ∈ A ∧ f.1.1 ∈ A ∧ f.1.2 ∈ A) := by
  classical
  constructor
  · intro h A hA hmem
    have hempty : (Finset.univ.filter (fun A : Finset (Fin 7) =>
        valid4 bad A ∧ e.1.1 ∈ A ∧ e.1.2 ∈ A ∧ f.1.1 ∈ A ∧ f.1.2 ∈ A)) = ∅ :=
      Finset.card_eq_zero.mp h
    have hmemf : A ∈ (Finset.univ.filter (fun A : Finset (Fin 7) =>
        valid4 bad A ∧ e.1.1 ∈ A ∧ e.1.2 ∈ A ∧ f.1.1 ∈ A ∧ f.1.2 ∈ A)) := by
      simp [hA, hmem]
    rw [hempty] at hmemf
    exact Finset.notMem_empty A hmemf
  · intro h
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro A _ hnot
    by_cases hA : valid4 bad A
    · exact (h A hA) hnot.2
    · exact hA hnot.1

lemma edge_eq_of_endpoints_eq {e f : E7} (h : endpoints e = endpoints f) : e = f := by
  apply Subtype.ext
  rcases e with ⟨⟨a, b⟩, hab⟩
  rcases f with ⟨⟨c, d⟩, hcd⟩
  have ha_mem : a ∈ ({c, d} : Finset (Fin 7)) := by
    have : a ∈ endpoints (⟨(c, d), hcd⟩ : E7) := by
      rw [← h]
      simp [endpoints]
    simpa [endpoints] using this
  have hb_mem : b ∈ ({c, d} : Finset (Fin 7)) := by
    have : b ∈ endpoints (⟨(c, d), hcd⟩ : E7) := by
      rw [← h]
      simp [endpoints]
    simpa [endpoints] using this
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  have habn : a.val < b.val := hab
  have hcdn : c.val < d.val := hcd
  rcases ha_mem with h1 | h1 <;> rcases hb_mem with h2 | h2
  · exfalso
    have h1n : a.val = c.val := congrArg Fin.val h1
    have h2n : b.val = c.val := congrArg Fin.val h2
    omega
  · apply Prod.ext
    · exact h1
    · exact h2
  · exfalso
    have h1n : a.val = d.val := congrArg Fin.val h1
    have h2n : b.val = c.val := congrArg Fin.val h2
    omega
  · exfalso
    have h1n : a.val = d.val := congrArg Fin.val h1
    have h2n : b.val = d.val := congrArg Fin.val h2
    omega

def edgeOfNe (i j : Fin 7) (h : i ≠ j) : E7 :=
  if hij : i < j then ⟨(i, j), hij⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)⟩

lemma endpoints_edgeOfNe (i j : Fin 7) (h : i ≠ j) :
    endpoints (edgeOfNe i j h) = {i, j} := by
  unfold edgeOfNe endpoints
  by_cases hij : i < j
  · simp [hij]
  · simp [hij, Finset.pair_comm]

lemma mem_endpoints_edgeOfNe (i j x : Fin 7) (h : i ≠ j) :
    x ∈ endpoints (edgeOfNe i j h) ↔ x = i ∨ x = j := by
  simp [endpoints_edgeOfNe]

lemma edge_eq_edgeOfNe (e : E7) : e = edgeOfNe e.1.1 e.1.2 (ne_of_lt e.2) := by
  apply edge_eq_of_endpoints_eq
  rw [endpoints_edgeOfNe]
  ext x
  simp [endpoints]

lemma endpoints_inter_card_of_adj {e f : E7} (h : Adj e f) :
    (endpoints e ∩ endpoints f).card = 1 := by
  rcases h with ⟨hne, v, hve, hvf⟩
  have hv_e : v ∈ endpoints e := (incident_iff_mem v e).mp hve
  have hv_f : v ∈ endpoints f := (incident_iff_mem v f).mp hvf
  have hnon : (endpoints e ∩ endpoints f).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv_e, hv_f⟩⟩
  have hle : (endpoints e ∩ endpoints f).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hxe : x ∈ endpoints e := (Finset.mem_inter.mp hx).1
    have hxf : x ∈ endpoints f := (Finset.mem_inter.mp hx).2
    have hye : y ∈ endpoints e := (Finset.mem_inter.mp hy).1
    have hyf : y ∈ endpoints f := (Finset.mem_inter.mp hy).2
    have hxycard : ({x, y} : Finset (Fin 7)).card = 2 := by simp [hxy]
    have hE : endpoints e = {x, y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxe
        · exact hye
      · rw [endpoints_card, hxycard]
    have hF : endpoints f = {x, y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxf
        · exact hyf
      · rw [endpoints_card, hxycard]
    exact hne (edge_eq_of_endpoints_eq (hE.trans hF.symm))
  have hpos : 1 ≤ (endpoints e ∩ endpoints f).card := Finset.card_pos.mpr hnon
  omega

lemma union_endpoints_card_of_adj {e f : E7} (h : Adj e f) :
    (endpoints e ∪ endpoints f).card = 3 := by
  have hcard := Finset.card_union_add_card_inter (endpoints e) (endpoints f)
  have he := endpoints_card e
  have hf := endpoints_card f
  have hi := endpoints_inter_card_of_adj h
  omega

lemma union_endpoints_card_of_not_adj {e f : E7} (hne : e ≠ f) (hnot : ¬ Adj e f) :
    (endpoints e ∪ endpoints f).card = 4 := by
  have hdisj : Disjoint (endpoints e) (endpoints f) := by
    rw [Finset.disjoint_left]
    intro v hve hvf
    apply hnot
    refine ⟨hne, v, (incident_iff_mem v e).mpr hve, (incident_iff_mem v f).mpr hvf⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hcard, endpoints_card e, endpoints_card f]

open Classical in
lemma cCount_eq_filter_union (bad : Finset (Finset (Fin 7))) (e f : E7) :
    cCount bad e f =
      (Finset.univ.filter (fun A : Finset (Fin 7) =>
        valid4 bad A ∧ endpoints e ∪ endpoints f ⊆ A)).card := by
  classical
  rw [cCount]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, he1, he2, hf1, hf2⟩
    refine ⟨hv, ?_⟩
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [mem_endpoints_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [mem_endpoints_iff] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨hv, hsub⟩
    refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · exact hsub (Finset.mem_union_left _ (by simp [endpoints]))
    · exact hsub (Finset.mem_union_left _ (by simp [endpoints]))
    · exact hsub (Finset.mem_union_right _ (by simp [endpoints]))
    · exact hsub (Finset.mem_union_right _ (by simp [endpoints]))

open Classical in
lemma filter_valid4_insert_card (bad : Finset (Finset (Fin 7)))
    {U : Finset (Fin 7)} (hU : U.card = 3) :
    (Finset.univ.filter (fun A : Finset (Fin 7) =>
        valid4 bad A ∧ U ⊆ A)).card =
      (Finset.univ.filter (fun x : Fin 7 =>
        x ∉ U ∧ valid4 bad (insert x U))).card := by
  classical
  symm
  refine Finset.card_bij (fun x hx => insert x U) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2, Finset.subset_insert x U⟩
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    by_contra hne
    have hxmem : x ∈ insert y U := by
      rw [← hxy]
      exact Finset.mem_insert_self x U
    rw [Finset.mem_insert] at hxmem
    rcases hxmem with h | h
    · exact hne h
    · exact hx.2.1 h
  · intro A hA
    rw [Finset.mem_filter] at hA
    have hUA : U ⊆ A := hA.2.2
    have hA4 : A.card = 4 := hA.2.1.1
    have hne : U ≠ A := by
      intro heq
      rw [heq] at hU
      omega
    have hssub : U ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hUA, hne⟩
    obtain ⟨x, hxA, hxU⟩ := Finset.exists_of_ssubset hssub
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hxU, ?_⟩
      have hcard : (insert x U).card = 4 := by
        rw [Finset.card_insert_of_notMem hxU, hU]
      refine ⟨hcard, ?_⟩
      intro T hT hTsub
      exact hA.2.1.2 T hT (hTsub.trans (Finset.insert_subset_iff.mpr ⟨hxA, hUA⟩))
    · have hcard : (insert x U).card = 4 := by
        rw [Finset.card_insert_of_notMem hxU, hU]
      apply Finset.eq_of_subset_of_card_le
      · rw [Finset.insert_subset_iff]
        exact ⟨hxA, hUA⟩
      · rw [hcard, hA4]

open Classical in
lemma cCount_eq_filter_insert_of_card3 (bad : Finset (Finset (Fin 7))) (e f : E7)
    (hU : (endpoints e ∪ endpoints f).card = 3) :
    cCount bad e f =
      (Finset.univ.filter (fun x : Fin 7 =>
        x ∉ endpoints e ∪ endpoints f ∧
          valid4 bad (insert x (endpoints e ∪ endpoints f)))).card := by
  rw [cCount_eq_filter_union]
  exact filter_valid4_insert_card bad hU

open Classical in
lemma cCount_eq_zero_of_insert_all_invalid (bad : Finset (Finset (Fin 7)))
    {e f : E7} (hU : (endpoints e ∪ endpoints f).card = 3)
    (h : ∀ x : Fin 7, x ∉ endpoints e ∪ endpoints f →
      ¬ valid4 bad (insert x (endpoints e ∪ endpoints f))) :
    cCount bad e f = 0 := by
  rw [cCount_eq_filter_insert_of_card3 bad e f hU]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  exact h x hx.1 hx.2

open Classical in
lemma cCount_le_one_of_card4 (bad : Finset (Finset (Fin 7))) (e f : E7)
    (hU : (endpoints e ∪ endpoints f).card = 4) :
    cCount bad e f ≤ 1 := by
  classical
  rw [cCount_eq_filter_union]
  rw [Finset.card_le_one]
  intro A hA B hB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
  have hUA : endpoints e ∪ endpoints f ⊆ A := hA.2
  have hUB : endpoints e ∪ endpoints f ⊆ B := hB.2
  have hA4 : A.card = 4 := hA.1.1
  have hB4 : B.card = 4 := hB.1.1
  have hAeq : endpoints e ∪ endpoints f = A :=
    Finset.eq_of_subset_of_card_le hUA (by omega)
  have hBeq : endpoints e ∪ endpoints f = B :=
    Finset.eq_of_subset_of_card_le hUB (by omega)
  exact hAeq.symm.trans hBeq

open Classical in
lemma cCount_eq_one_of_card4_valid (bad : Finset (Finset (Fin 7))) (e f : E7)
    (hU : (endpoints e ∪ endpoints f).card = 4)
    (hv : valid4 bad (endpoints e ∪ endpoints f)) :
    cCount bad e f = 1 := by
  classical
  rw [cCount_eq_filter_union]
  have hfilter : (Finset.univ.filter (fun A : Finset (Fin 7) =>
      valid4 bad A ∧ endpoints e ∪ endpoints f ⊆ A)) =
        {endpoints e ∪ endpoints f} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, hsub⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        have := hA.1
        omega)).symm
    · rintro rfl
      exact ⟨hv, Finset.Subset.refl _⟩
  rw [hfilter, Finset.card_singleton]

open Classical in
lemma cCount_eq_zero_of_card4_not_valid (bad : Finset (Finset (Fin 7))) (e f : E7)
    (hU : (endpoints e ∪ endpoints f).card = 4)
    (hv : ¬ valid4 bad (endpoints e ∪ endpoints f)) :
    cCount bad e f = 0 := by
  rw [cCount_eq_filter_union]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hA
  have hA4 : A.card = 4 := hA.1.1
  have hsub := hA.2
  have heq : endpoints e ∪ endpoints f = A :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [heq] at hv
  exact hv hA.1

end SphereWork.M861.Recovery
