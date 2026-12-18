import SphereWork.M324.Domains

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- For seven vertices of degrees one or two, there are three disjoint
edges. Here we only use the degree bounds of M321. The certificate allows
everything outside the selected edges, so no test for short cycles is needed. -/

structure Links (w : Table) : Prop where
  flip : ∀ {i j}, Strong w i j → Strong w j i
  ne : ∀ {i j}, Strong w i j → i ≠ j
  next : ∀ i, ∃ j, Strong w i j
  degree : ∀ {i j k l}, Strong w i j → Strong w i k → Strong w i l →
    j = k ∨ j = l ∨ k = l

lemma as_negative {X : Points 7} (hx : UnitPoints X) (i j : Vertex) :
    Strong (negTable X) i j ↔ negativeEdge X i j := by
  by_cases h : i = j
  · subst j
    norm_num [Strong, negTable, negativeEdge, gram_self hx]
  · simp only [Strong, negTable, h, ite_false, negativeEdge]
    constructor <;> intro ha <;> linarith

lemma make_links (hM321 : M321) {X : Points 7} (hx : design7 X) (hm : MaxLe X qRef) :
    Links (negTable X) := by
  have h := (hM321 X hx hm).1
  constructor
  · intro i j e
    rwa [Strong, neg_symm X j i]
  · intro i j e he
    subst j
    norm_num [Strong, negTable] at e
  · intro i
    obtain ⟨j,hj⟩ := (Set.ncard_pos (s := {j | negativeEdge X i j})).mp
      (lt_of_lt_of_le (by decide : 0 < 1) (h i).1)
    exact ⟨j,(as_negative hx.1 i j).mpr hj⟩
  · intro i j k l hj hk hl
    by_contra! hn
    have hcard : ({j,k,l} : Set Vertex).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨j,k,l,hn.1,hn.2.1,hn.2.2,rfl⟩
    have sub : ({j,k,l} : Set Vertex) ⊆ {u | negativeEdge X i u} := by
      intro x hmem
      change negativeEdge X i x
      rw [← as_negative hx.1]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl|rfl|rfl <;> assumption
    have hc := (Set.ncard_le_ncard sub).trans (h i).2
    omega

lemma fresh (s : List Vertex) (hs : s.length < 7) : ∃ i, i ∉ s := by
  have h : s.toFinset.card < (Finset.univ : Finset Vertex).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (List.toFinset_card_le s) hs
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨i, by simpa using hi⟩

lemma fresh_three (s : List Vertex) (hs : s.length ≤ 4) :
    ∃ x y z, x ∉ s ∧ y ∉ s ∧ z ∉ s ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨z,hz⟩ := fresh s (by omega)
  obtain ⟨y,hy⟩ := fresh (z :: s) (by simp only [List.length_cons]; omega)
  obtain ⟨x,hx⟩ := fresh (y :: z :: s) (by simp only [List.length_cons]; omega)
  simp only [List.mem_cons, not_or] at hy hx
  exact ⟨x,y,z,hx.2.2,hy.2,hz,hx.1,hx.2.1,hy.1⟩

def Touch (w : Table) (a b x : Vertex) := Strong w a x ∨ Strong w b x

private lemma two_edges {w : Table} (h : Links w) :
    ∃ a b c d, [a,b,c,d].Nodup ∧ Strong w a b ∧ Strong w c d := by
  let a : Vertex := 0
  obtain ⟨b,hab⟩ := h.next a
  have hn := h.ne hab
  have hc : ∃ c, c ∉ [a,b] ∧ ¬Touch w a b c := by
    by_contra! hf
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := fresh_three [a,b] (by simp)
    have hx' := hf x hx
    have hy' := hf y hy
    have hz' := hf z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy hz
    have deg := @Links.degree w h
    have hba := h.flip hab
    unfold Touch at hx' hy' hz'
    grind
  obtain ⟨c,hc,hc'⟩ := hc
  obtain ⟨d,hcd⟩ := h.next c
  have hda : d ≠ a := by rintro rfl; exact hc' (.inl (h.flip hcd))
  have hdb : d ≠ b := by rintro rfl; exact hc' (.inr (h.flip hcd))
  refine ⟨a,b,c,d,?_,hab,hcd⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  simp [hn,Ne.symm hc.1,Ne.symm hc.2,hda.symm,hdb.symm,h.ne hcd]

def Matching (w : Table) : Prop :=
  ∃ a b c d e f, [a,b,c,d,e,f].Nodup ∧ Strong w a b ∧ Strong w c d ∧ Strong w e f

/-- Unless a third edge is available, at most one unmatched vertex can touch a
given matched edge. Opposite endpoints would give an augmenting path. -/
private lemma at_most_one {w : Table} (h : Links w) (no : ¬Matching w)
    {a b c d x y : Vertex} (ab : Strong w a b) (cd : Strong w c d)
    (hn : [a,b,c,d].Nodup) (hx : x ∉ [a,b,c,d]) (hy : y ∉ [a,b,c,d]) (ne : x ≠ y)
    (u : Touch w a b x) (v : Touch w a b y) : False := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hn hx hy
  rcases u with ax | bx <;> rcases v with ay | by'
  · have := h.degree ab ax ay
    grind
  · refine no ⟨a,x,b,y,c,d,?_,ax,by',cd⟩
    simp [List.nodup_cons]
    grind
  · refine no ⟨b,x,a,y,c,d,?_,bx,ay,cd⟩
    simp [List.nodup_cons]
    grind
  · have := h.degree (h.flip ab) bx by'
    grind

theorem three_edges {w : Table} (h : Links w) : Matching w := by
  obtain ⟨a,b,c,d,hn,ab,cd⟩ := two_edges h
  by_contra no
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := fresh_three [a,b,c,d] (by simp)
  have covers (i : Vertex) (hi : i ∉ [a,b,c,d]) : Touch w a b i ∨ Touch w c d i := by
    obtain ⟨j,ij⟩ := h.next i
    have hj : j ∈ [a,b,c,d] := by
      by_contra h'
      exact no ⟨i,j,a,b,c,d,List.nodup_cons.mpr
        ⟨by simp only [List.mem_cons, not_or] at *; exact ⟨h.ne ij, hi⟩,
          List.nodup_cons.mpr ⟨h',hn⟩⟩,ij,ab,cd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have ji := h.flip ij
    unfold Touch
    grind
  have hswap : [c,d,a,b].Nodup := by
    simp [List.nodup_cons] at hn ⊢
    grind
  have move (i : Vertex) (hi : i ∉ [a,b,c,d]) : i ∉ [c,d,a,b] := by
    simp at hi ⊢
    grind
  have p := at_most_one h no ab cd hn hx hy hxy
  have q := at_most_one h no ab cd hn hx hz hxz
  have r := at_most_one h no ab cd hn hy hz hyz
  have s := at_most_one h no cd ab hswap (move x hx) (move y hy) hxy
  have t := at_most_one h no cd ab hswap (move x hx) (move z hz) hxz
  have u := at_most_one h no cd ab hswap (move y hy) (move z hz) hyz
  have fx := covers x hx
  have fy := covers y hy
  have fz := covers z hz
  grind

end Sphere.Proofs.M324Work
