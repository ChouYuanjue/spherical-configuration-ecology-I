import SphereWork.M864.EdgeAction

/-! The extreme-edge class is a nonempty matching. Its adjacency operator
cannot act as one scalar on the three-dimensional zero-mass kernel. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

abbrev EdgesAt (X : Points 7) (t : ℝ) :=
  {e : ChordIndex 7 // gramEdges X e=t}

noncomputable instance (X : Points 7) (t : ℝ) : Fintype (EdgesAt X t) := Fintype.ofFinite _

def linked (X : Points 7) (t : ℝ) (i j : Fin 7) : Prop :=
  i≠j ∧ ⟪X i,X j⟫=t

lemma linked_symm {X : Points 7} {t : ℝ} {i j : Fin 7} (h : linked X t i j) :
    linked X t j i :=
  ⟨h.1.symm,(real_inner_comm (X i) (X j)).trans h.2⟩

lemma linked_unique (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) {i j k : Fin 7}
    (h₁ : linked X t i j) (h₂ : linked X t i k) : j=k :=
  (hM634 X hX.1 hX.2.1 hX.2.2).1 i j k h₁.1 h₂.1
    (h₁.2.trans_lt ht) (h₂.2.trans_lt ht)

def extremeIndicator (X : Points 7) (t : ℝ) : EdgeSpace 7 :=
  fun e => if gramEdges X e=t then 1 else 0

lemma extremeIndicator_grouped (X : Points 7) (t : ℝ) :
    extremeIndicator X t ∈ edgeClasses X :=
  (mem_edgeClass_iff X _).mpr fun e f h => by simp [extremeIndicator,h]

open scoped Classical in
lemma edgeMatrix_indicator (X : Points 7) (t : ℝ) (i j : Fin 7) :
    edgeMatrix (extremeIndicator X t) i j = if linked X t i j then 1 else 0 := by
  classical
  rcases lt_trichotomy i j with h|rfl|h
  · by_cases he : ⟪X i,X j⟫ = t <;>
      simp [edgeMatrix,extremeIndicator,linked,gramEdges,h,h.ne,he]
  · simp [edgeMatrix,linked]
  · simp [edgeMatrix,extremeIndicator,linked,gramEdges,h,h.not_gt,h.ne',
      real_inner_comm (X i) (X j)]

def leftEdge {X : Points 7} {t : ℝ} (e : EdgesAt X t) : Fin 7 := e.val.val.1
def rightEdge {X : Points 7} {t : ℝ} (e : EdgesAt X t) : Fin 7 := e.val.val.2

lemma left_lt_right {X : Points 7} {t : ℝ} (e : EdgesAt X t) :
    leftEdge e < rightEdge e := e.val.property

lemma edge_linked {X : Points 7} {t : ℝ} (e : EdgesAt X t) :
    linked X t (leftEdge e) (rightEdge e) := ⟨(left_lt_right e).ne,e.property⟩

lemma edgesAt_ext {X : Points 7} {t : ℝ} {e f : EdgesAt X t}
    (hl : leftEdge e=leftEdge f) (hr : rightEdge e=rightEdge f) : e=f :=
  Subtype.ext (Subtype.ext (Prod.ext hl hr))

def endpoint {X : Points 7} {t : ℝ} (p : EdgesAt X t × Bool) : Fin 7 :=
  if p.2 then rightEdge p.1 else leftEdge p.1

lemma endpoint_injective (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) :
    Function.Injective (endpoint (X := X) (t := t)) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  cases b <;> cases c
  · have hl : leftEdge e=leftEdge f := h
    have h₁ : linked X t (leftEdge e) (rightEdge f) := by
      rw [hl]
      exact edge_linked f
    exact Prod.ext (edgesAt_ext hl (linked_unique hM634 hX ht (edge_linked e) h₁)) rfl
  · have h1 : leftEdge e=rightEdge f := h
    have h₂ : linked X t (leftEdge e) (leftEdge f) := by
      rw [h1]
      exact linked_symm (edge_linked f)
    have h2 : rightEdge e=leftEdge f := linked_unique hM634 hX ht (edge_linked e) h₂
    have hh := left_lt_right e
    rw [h1,h2] at hh
    exact (lt_asymm hh (left_lt_right f)).elim
  · have h1 : rightEdge e=leftEdge f := h
    have h₂ : linked X t (rightEdge e) (rightEdge f) := by
      rw [h1]
      exact edge_linked f
    have h2 : leftEdge e=rightEdge f :=
      linked_unique hM634 hX ht (linked_symm (edge_linked e)) h₂
    have hh := left_lt_right e
    rw [h1,h2] at hh
    exact (lt_asymm hh (left_lt_right f)).elim
  · have hr : rightEdge e=rightEdge f := h
    have h₁ : linked X t (rightEdge e) (leftEdge f) := by
      rw [hr]
      exact linked_symm (edge_linked f)
    exact Prod.ext (edgesAt_ext
      (linked_unique hM634 hX ht (linked_symm (edge_linked e)) h₁) hr) rfl

lemma card_edgesAt_le_three (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) :
    Fintype.card (EdgesAt X t) ≤ 3 := by
  classical
  have h := Fintype.card_le_of_injective _ (endpoint_injective hM634 hX ht)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  omega

lemma indicatorAction_of_neighbor (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) {i j : Fin 7} (hij : linked X t i j)
    (z : Vec 7) : edgeAction (extremeIndicator X t) z i=z j := by
  classical
  unfold edgeAction
  calc
    _ = ∑ k : Fin 7, if k=j then z j else 0 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [edgeMatrix_indicator]
      by_cases hk : k=j
      · subst k; simp [hij]
      · have hn : ¬linked X t i k := fun h => hk (linked_unique hM634 hX ht h hij)
        simp [hk,hn]
    _ = _ := by simp

lemma indicatorAction_no_neighbor {X : Points 7} {t : ℝ} {i : Fin 7}
    (hn : ¬∃ j, linked X t i j) (z : Vec 7) : edgeAction (extremeIndicator X t) z i=0 := by
  classical
  unfold edgeAction
  simp only [edgeMatrix_indicator,show ∀ j, ¬linked X t i j from fun j h => hn ⟨j,h⟩,
    if_false,zero_mul,Finset.sum_const_zero]

def leftCoordinates (X : Points 7) (t : ℝ) :
    kernelZeroSum X →ₗ[ℝ] (EdgesAt X t → ℝ) where
  toFun z e := z.val (leftEdge e)
  map_add' a b := rfl
  map_smul' c a := rfl

private lemma scalar_at_pair (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) {c : ℝ} {z : Vec 7}
    (hs : edgeAction (extremeIndicator X t) z=c • z) {i j : Fin 7}
    (hij : linked X t i j) : z j=c*z i := by
  have he := congrFun hs i
  change edgeAction (extremeIndicator X t) z i=c*z i at he
  rwa [indicatorAction_of_neighbor hM634 hX ht hij] at he

private lemma leftCoordinates_injective (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) {c : ℝ} (hc : c≠0)
    (hs : ∀ z∈kernelZeroSum X, edgeAction (extremeIndicator X t) z=c • z) :
    Function.Injective (leftCoordinates X t) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have h0 (e : EdgesAt X t) : z.val (leftEdge e)=0 :=
    congrFun (LinearMap.mem_ker.mp hz) e
  have hsz := hs z.val z.property
  apply Subtype.ext
  funext i
  by_cases h : ∃ j, linked X t i j
  · obtain ⟨j,hij⟩ := h
    rcases lt_or_gt_of_ne hij.1 with hlt|hlt
    · let e : EdgesAt X t := ⟨⟨(i,j),hlt⟩,hij.2⟩
      exact h0 e
    · let e : EdgesAt X t := ⟨⟨(j,i),hlt⟩,(linked_symm hij).2⟩
      have hj : z.val j=0 := h0 e
      have he := scalar_at_pair hM634 hX ht hsz (linked_symm hij)
      rwa [hj,mul_zero] at he
  · have he := congrFun hsz i
    change edgeAction (extremeIndicator X t) z.val i=c*z.val i at he
    rw [indicatorAction_no_neighbor h] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc

/-- Nonzero adjacency eigenvalue is impossible: left coordinates determine the
kernel vector, and dimension three makes all left-coordinate assignments
attainable. Assign one edge only, then use zero mass and distinct vertices. -/
lemma matching_scalar_ne_nonzero (hM634 : M634) {X : Points 7} (hX : smallSeven X)
    {t : ℝ} (ht : t < -391/500) (e : EdgesAt X t)
    (hdim : Module.finrank ℝ (kernelZeroSum X)=3)
    {c : ℝ} (hc : c≠0)
    (hs : ∀ z∈kernelZeroSum X, edgeAction (extremeIndicator X t) z=c • z) : False := by
  classical
  let L := leftCoordinates X t
  have hL := leftCoordinates_injective hM634 hX ht hc hs
  have hcard := card_edgesAt_le_three hM634 hX ht
  have hr : Module.finrank ℝ L.range = 3 := by
    rw [LinearMap.finrank_range_of_inj hL,hdim]
  have hd : Module.finrank ℝ (EdgesAt X t → ℝ)=Fintype.card (EdgesAt X t) := by
    simp [Module.finrank_pi_fintype]
  have hbig := Submodule.finrank_mono (show L.range ≤ ⊤ from le_top)
  rw [hr,finrank_top,hd] at hbig
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by omega))
  obtain ⟨z,hz⟩ := hsurj (fun f => if f=e then (1:ℝ) else 0)
  have hco (f : EdgesAt X t) : z.val (leftEdge f) = if f=e then 1 else 0 :=
    congrFun hz f
  let i := leftEdge e
  let j := rightEdge e
  have hij : i<j := left_lt_right e
  have hi : z.val i=1 := by simpa [i] using hco e
  have hj := scalar_at_pair hM634 hX ht (hs z.val z.property) (edge_linked e)
  change z.val j=c*z.val i at hj
  rw [hi,mul_one] at hj
  have hzrest (k : Fin 7) (ki : k≠i) (kj : k≠j) : z.val k=0 := by
    by_cases h : ∃ l, linked X t k l
    · obtain ⟨l,hkl⟩ := h
      rcases lt_or_gt_of_ne hkl.1 with hlt|hlt
      · let f : EdgesAt X t := ⟨⟨(k,l),hlt⟩,hkl.2⟩
        have hn : f≠e := fun he => ki (congrArg leftEdge he)
        have he := hco f
        change z.val k = (if f=e then 1 else 0) at he
        rwa [if_neg hn] at he
      · let f : EdgesAt X t := ⟨⟨(l,k),hlt⟩,(linked_symm hkl).2⟩
        have hn : f≠e := fun he => kj (congrArg rightEdge he)
        have he := hco f
        change z.val l = (if f=e then 1 else 0) at he
        rw [if_neg hn] at he
        have h' := scalar_at_pair hM634 hX ht (hs z.val z.property) (linked_symm hkl)
        rwa [he,mul_zero] at h'
    · have he := congrFun (hs z.val z.property) k
      change edgeAction (extremeIndicator X t) z.val k=c*z.val k at he
      rw [indicatorAction_no_neighbor h] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hc
  have hzform : z.val = coeffBasis i + c • coeffBasis j := by
    funext k
    change z.val k = (if k=i then 1 else 0) + c*(if k=j then 1 else 0)
    by_cases hi' : k=i
    · subst k; simp [hij.ne,hi]
    by_cases hj' : k=j
    · subst k; simp [hij.ne',hj]
    simp [hi',hj',hzrest k hi' hj']
  have hmass : coeffSum z.val=0 := z.property.2
  rw [hzform,map_add,map_smul,coeffSum_basis,coeffSum_basis] at hmass
  change 1+c*1=0 at hmass
  have hcneg : c= -1 := by linarith
  have hpos : vertexMap X z.val=0 := z.property.1
  rw [hzform,map_add,map_smul,vertexMap_basis,vertexMap_basis,hcneg,neg_one_smul,
    ← sub_eq_add_neg,sub_eq_zero] at hpos
  exact hij.ne (hX.1.1 hpos)

end Sphere.Proofs.M864Work
