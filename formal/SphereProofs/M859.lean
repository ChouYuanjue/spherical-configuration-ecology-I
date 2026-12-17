import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M859
open scoped RealInnerProductSpace
noncomputable section

private abbrev I := Fin 7
private abbrev H (X : Points 7) := (repeatedEdges X)ᶜ
private abbrev D (X : Points 7) := (↥(H X) × Bool)
private abbrev V (X : Points 7) := Submodule.span ℝ
  {b : H X → ℝ | ∃ v, Tangent X v ∧ ∀ e, b e = edgeVelocity X v e.val}

variable {X : Points 7}

private def src (e : D X) := if e.2 then e.1.val.val.2 else e.1.val.val.1
private def dst (e : D X) := if e.2 then e.1.val.val.1 else e.1.val.val.2

private theorem ends (e : D X) : src e ≠ dst e := by
  have h := e.1.val.property
  unfold src dst
  split
  · exact h.ne'
  · exact h.ne

private theorem inj {e f : D X} (hs : src e = src f) (hd : dst e = dst f) : e = f := by
  rcases e with ⟨e,b⟩
  rcases f with ⟨f,c⟩
  have he := e.val.property
  have hf := f.val.property
  cases b <;> cases c <;> simp [src,dst] at hs hd
  · exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext hs hd))) rfl
  · rw [hs,hd] at he
    exact (he.not_ge hf.le).elim
  · rw [hs,hd] at he
    exact (he.not_ge hf.le).elim
  · exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext hd hs))) rfl

private theorem velo (v : Points 7) (e : D X) :
    edgeVelocity X v e.1.val = ⟪v (src e),X (dst e)⟫ + ⟪X (src e),v (dst e)⟫ := by
  unfold src dst edgeVelocity edgeD
  split
  · rw [real_inner_comm (v _),real_inner_comm (X _),add_comm]
  · rfl

private def hits (x : ChordIndex 7) (i j : I) :=
  (x.val.1 = i ∧ x.val.2 = j) ∨ (x.val.1 = j ∧ x.val.2 = i)

private theorem unique_edge {x y : ChordIndex 7} {i j} (hx : hits x i j)
    (hy : hits y i j) : x = y := by
  have h1 := x.property
  have h2 := y.property
  rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hy with ⟨hc,hd⟩|⟨hc,hd⟩ <;>
    rw [ha,hb] at h1 <;> rw [hc,hd] at h2
  · exact Subtype.ext (Prod.ext (ha.trans hc.symm) (hb.trans hd.symm))
  · exact (h1.not_ge h2.le).elim
  · exact (h1.not_ge h2.le).elim
  · exact Subtype.ext (Prod.ext (ha.trans hc.symm) (hb.trans hd.symm))

private theorem other (h : noCutVertex X) (i k : I) (hik : i ≠ k) :
    ∃ j, j ≠ i ∧ j ≠ k ∧ ∀ e : D X, src e = i → dst e ≠ j := by
  have hh : ∃ j : I, j ≠ k ∧ j ∉ ({i} : Set I) := by
    have hs : (({i,k} : Finset I)ᶜ).card = 5 := by simp [Finset.card_compl,hik,I]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (({i,k} : Finset I)ᶜ).card by omega)
    simp at hj
    exact ⟨j,hj.2,hj.1⟩
  obtain ⟨x,hx,h1,h2,he⟩ := h k {i} hik.symm ⟨i,rfl⟩ hh
  have hf (j) (hj : hits x i j) (e : D X) (hs : src e = i) (hd : dst e = j) : False := by
    have hy : hits e.1.val i j := by
      unfold src at hs
      unfold dst at hd
      cases hb : e.2 <;> simp [hb] at hs hd
      · exact Or.inl ⟨hs,hd⟩
      · exact Or.inr ⟨hd,hs⟩
    exact e.1.property (unique_edge hj hy ▸ hx)
  simp only [Set.mem_singleton_iff] at he
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨x.val.2,hb,h2,hf _ (Or.inl ⟨ha,rfl⟩)⟩
  · exact ⟨x.val.1,hb,h1,hf _ (Or.inr ⟨rfl,ha⟩)⟩

private theorem four (h : noCutVertex X) (i : I) :
    ∃ S : Finset I, S.card = 4 ∧ i ∉ S ∧ ∀ e : D X, src e = i → dst e ∈ S := by
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨a,ha,_,ha'⟩ := other h i k hk.symm
  obtain ⟨b,hb,hba,hb'⟩ := other h i a ha.symm
  refine ⟨{b,a,i}ᶜ,by simp [Finset.card_compl,ha,hb,hba,I],by simp,?_⟩
  intro e hs
  have hd := ends e
  rw [hs] at hd
  simp [hb' e hs,ha' e hs,hd.symm]
private def bad (X : Points 7) (t i j : Fin 7) :=
  X t ∈ Submodule.span ℝ {X i,X j}

private theorem swap_back {X : Points 7} {t i j} (h : bad X t i j) : bad X t j i := by
  unfold bad at *
  rwa [Set.pair_comm]

private theorem recover (hM : M855) (h : smallSeven X) {t i j}
    (ht : t ≠ i) (hb : bad X t i j) :
    X j ∈ Submodule.span ℝ {X t,X i} := by
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hb
  have hne : b ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    have ha : |a| = 1 := by
      have hh := congrArg norm he
      simpa [norm_smul,h.1.2] using hh
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp ha with ha|ha
    · rw [ha,one_smul] at he
      exact ht (h.1.1 he.symm)
    · rw [ha,neg_one_smul] at he
      have hh : -499/500 < ⟪X t,X i⟫ := by
        apply (hM X h).1
        rcases lt_or_gt_of_ne ht with h'|h'
        · exact ⟨t,i,h',rfl⟩
        · exact ⟨i,t,h',real_inner_comm _ _⟩
      rw [← he,inner_neg_left,real_inner_self_eq_norm_sq,h.1.2] at hh
      norm_num at hh
  rw [← Submodule.smul_mem_iff _ hne,show b • X j = X t - a • X i by rw [←he,add_sub_cancel_left]]
  exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem unique (hM : M855) (h : smallSeven X) {t i j k}
    (hti : t ≠ i) (htj : t ≠ j) (htk : t ≠ k) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h1 : bad X t i j) (h2 : bad X t i k) : False := by
  let a : Fin 4 → Fin 7 := ![t,i,j,k]
  have ha : Function.Injective a := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [a,hti,htj,htk,hij,hik,hjk,Ne.symm hti,Ne.symm htj,Ne.symm htk,
        Ne.symm hij,Ne.symm hik,Ne.symm hjk] at huv ⊢
  let W := Submodule.span ℝ {X t,X i}
  have hw : W = ⊤ := by
    apply top_unique
    rw [← show Submodule.span ℝ (Set.range (X ∘ a)) = ⊤ from (hM X h).2.1 a ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    fin_cases u
    · exact Submodule.subset_span (by simp [a])
    · exact Submodule.subset_span (by simp [a])
    · exact recover hM h hti h1
    · exact recover hM h hti h2
  have hr : Module.finrank ℝ W ≤ 2 := by
    classical
    refine (finrank_span_le_card ({X t,X i} : Set E)).trans ?_
    by_cases eq : X t = X i <;> simp [eq]
  rw [hw] at hr
  simp [E] at hr


private structure Row (X : Points 7) (i : I) where
  S : Finset I
  ok : ∀ e : D X, src e = i → dst e ∈ S
  color : I → Bool
  mate : I → I
  away : ∀ j ∈ S, mate j ≠ i ∧ mate j ≠ j
  twin : ∀ j ∈ S, ∀ k ∈ S, color j = color k → j ≠ k → mate j = k
  cross : ∀ j ∈ S, ∀ k ∈ S, color j ≠ color k → ¬bad X j i k

private theorem mate_in {S : Finset I} (hs : S.card = 2) {j} (hj : j ∈ S) :
    ∃ k ∈ S, k ≠ j ∧ ∀ l ∈ S, j ≠ l → k = l := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢
  rcases hj with rfl|rfl
  · refine ⟨b,Or.inr rfl,hab.symm,?_⟩
    rintro l (rfl|rfl) h
    · exact (h rfl).elim
    · rfl
  · refine ⟨a,Or.inl rfl,hab,?_⟩
    rintro l (rfl|rfl) h
    · rfl
    · exact (h rfl).elim

/-- Two bins of capacity two. If there is a coplanar pair, put it in the
    first bin. No other coplanar pair can straddle the two bins. -/
private theorem row (hM : M855) (h : smallSeven X) (hc : noCutVertex X) (i : I) :
    Nonempty (Row X i) := by
  obtain ⟨S,hs,hi,hS⟩ := four hc i
  have hne (j) (hj : j ∈ S) : j ≠ i := fun e => hi (e ▸ hj)
  have pair : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      (bad X a i b ∨ ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ¬ bad X j i k) := by
    by_cases hp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ bad X a i b
    · obtain ⟨a,ha,b,hb,hab,hbad⟩ := hp
      exact ⟨a,ha,b,hb,hab,Or.inl hbad⟩
    push Not at hp
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨a,ha,b,hb,hab,Or.inr hp⟩
  obtain ⟨a,ha,b,hb,hab,hpair⟩ := pair
  let A : Finset I := {a,b}
  have hA : A ⊆ S := by
    intro j hj
    simp [A] at hj
    rcases hj with rfl|rfl
    · exact ha
    · exact hb
  have h2 : A.card = 2 := by simp [A,hab]
  have h3 : (S \ A).card = 2 := by rw [Finset.card_sdiff_of_subset hA,hs,h2]
  let c := fun j => decide (j ∈ A)
  have pick (j) (hj : j ∈ S) : ∃ k, (k ≠ i ∧ k ≠ j) ∧
      ∀ l ∈ S, c j = c l → j ≠ l → k = l := by
    by_cases hJ : j ∈ A
    · obtain ⟨k,hk,hkj,hh⟩ := mate_in h2 hJ
      exact ⟨k,⟨hne k (hA hk),hkj⟩,fun l _ hcl => hh l (by simpa [c,hJ] using hcl)⟩
    · obtain ⟨k,hk,hkj,hh⟩ := mate_in h3 (Finset.mem_sdiff.mpr ⟨hj,hJ⟩)
      exact ⟨k,⟨hne k (Finset.mem_sdiff.mp hk).1,hkj⟩,fun l hl hcl =>
        hh l (Finset.mem_sdiff.mpr ⟨hl,by simpa [c,hJ] using hcl⟩)⟩
  let m := fun j => if hj : j ∈ S then (pick j hj).choose else i
  have hm (j) (hj : j ∈ S) : m j = (pick j hj).choose := dite_eq_left hj
  refine ⟨⟨S,hS,c,m,fun j hj => ?_,fun j hj => ?_,?_⟩⟩
  · rw [hm j hj]
    exact (pick j hj).choose_spec.1
  · rw [hm j hj]
    exact (pick j hj).choose_spec.2
  have sep (j) (hj : j ∈ S) (k) (hk : k ∈ S) (hjA : j ∈ A) (hkA : k ∉ A)
      (hjk : bad X j i k) : False := by
    rcases hpair with hpair|hpair
    · simp [A] at hjA hkA
      rcases hjA with rfl|rfl
      · exact unique hM h (hne _ ha) hab (Ne.symm hkA.1) (hne _ hb).symm
          (hne _ hk).symm (Ne.symm hkA.2) hpair hjk
      · have hba : bad X j i a := swap_back (recover hM h (hne _ ha) hpair)
        exact unique hM h (hne _ hb) hab.symm (Ne.symm hkA.2) (hne _ ha).symm
          (hne _ hk).symm (Ne.symm hkA.1) hba hjk
    · exact hpair j hj k hk (fun e => hkA (e ▸ hjA)) hjk
  intro j hj k hk hcol hbad
  by_cases hjA : j ∈ A
  · exact sep _ hj _ hk hjA (by simpa [c,hjA] using hcol) hbad
  · exact sep _ hk _ hj (by simpa [c,hjA] using hcol) hjA
      (swap_back (recover hM h (hne _ hj) hbad))

private abbrev Order7 := Equiv.Perm I
private abbrev Rows (X : Points 7) := ∀ i, Row X i
private abbrev alt (R : Rows X) (e : D X) := (R (src e)).mate (dst e)
private def win (R : Rows X) (σ : Order7) (e : D X) : Prop :=
  σ (dst e) < σ (src e) ∧ σ (dst e) < σ (alt R e)
private abbrev W (R : Rows X) (σ : Order7) := {e : D X // win R σ e}

private theorem alt_ne (R : Rows X) (e : D X) :
    alt R e ≠ src e ∧ alt R e ≠ dst e :=
  (R (src e)).away _ ((R (src e)).ok _ rfl)

private theorem diff {R : Rows X} {σ : Order7} {e f : W R σ}
    {i} (he : src e.val = i) (hf : src f.val = i) (hne : e ≠ f) :
    (R i).color (dst e.val) ≠ (R i).color (dst f.val) := by
  intro h
  have hd : dst e.val ≠ dst f.val :=
    fun hh => hne (Subtype.ext (inj (he.trans hf.symm) hh))
  have ha := e.property.2
  have hb := f.property.2
  unfold alt at ha hb
  rw [he,(R i).twin _ ((R i).ok _ he) _ ((R i).ok _ hf) h hd] at ha
  rw [hf,(R i).twin _ ((R i).ok _ hf) _ ((R i).ok _ he) h.symm hd.symm] at hb
  exact ha.not_ge hb.le

private theorem plain (hM : M855) (h : smallSeven X) {i j : I} (hne : i ≠ j) :
    X j ∉ ℝ ∙ X i := by
  intro hn
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hn
  have hh := congrArg norm hc
  have he : |c| = 1 := by simpa [norm_smul,h.1.2] using hh
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · rw [one_smul] at hc
    exact hne (h.1.1 hc)
  · rw [neg_one_smul] at hc
    have hq : -499/500 < ⟪X i,X j⟫ := by
      apply (hM X h).1
      rcases lt_or_gt_of_ne hne with h'|h'
      · exact ⟨i,j,h',rfl⟩
      · exact ⟨j,i,h',real_inner_comm _ _⟩
    rw [← hc,inner_neg_right,real_inner_self_eq_norm_sq,h.1.2] at hq
    norm_num at hq

private theorem orth {A : Submodule ℝ E} {x : E} (hx : x ∉ A) :
    ∃ v ∈ Aᗮ, ⟪v,x⟫ ≠ 0 := by
  by_contra! he
  apply hx
  rw [← A.orthogonal_orthogonal]
  exact (Submodule.mem_orthogonal _ _).mpr he

private theorem select (hM : M855) (h : smallSeven X) {R : Rows X} {σ : Order7}
    (e : W R σ) : ∃ v : E, ⟪X (src e.val),v⟫ = 0 ∧ ⟪v,X (dst e.val)⟫ ≠ 0 ∧
      ∀ f : W R σ, src f.val = src e.val → e ≠ f → ⟪v,X (dst f.val)⟫ = 0 := by
  by_cases hh : ∃ f : W R σ, src f.val = src e.val ∧ e ≠ f
  · obtain ⟨f,hf,hne⟩ := hh
    have nd := (R (src e.val)).cross _ ((R _).ok e.val rfl) _ ((R _).ok f.val hf)
      (diff rfl hf hne)
    unfold bad at nd
    obtain ⟨v,hv,hv'⟩ := orth nd
    have H := (Submodule.mem_orthogonal _ _).mp hv
    refine ⟨v,H _ (Submodule.subset_span (by simp)),hv',?_⟩
    intro g hg hne'
    have he : g = f := by
      by_contra hn
      have h1 := diff rfl hf hne
      have h2 := diff rfl hg hne'
      have h3 := diff hg hf hn
      cases ha : (R (src e.val)).color (dst e.val) <;>
        cases hb : (R (src e.val)).color (dst f.val) <;>
        cases hc : (R (src e.val)).color (dst g.val) <;> simp [ha,hb,hc] at h1 h2 h3
    rw [he,real_inner_comm]
    exact H _ (Submodule.subset_span (by simp))
  · obtain ⟨v,hv,hv'⟩ := orth (plain hM h (ends e.val))
    exact ⟨v,(Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (by simp)),
      hv',fun f hf hn => (hh ⟨f,hf,hn⟩).elim⟩

/-- Each selected incidence obtains a tangent perturbation at its source.
    At equal or earlier sources the resulting edge table has just one pivot. -/
private theorem pivot (hM : M855) (h : smallSeven X) {R : Rows X} {σ : Order7}
    (e : W R σ) : ∃ b : V X, b.val e.val.1 ≠ 0 ∧
      ∀ f : W R σ, σ (src f.val) ≤ σ (src e.val) → e ≠ f → b.val f.val.1 = 0 := by
  obtain ⟨v,ht,he,hf⟩ := select hM h e
  let Y : Points 7 := fun k => if k = src e.val then v else 0
  have htY : Tangent X Y := by
    intro k
    by_cases hk : k = src e.val
    · simpa [Y,hk] using ht
    · simp [Y,hk]
  let b : H X → ℝ := fun t => edgeVelocity X Y t.val
  have hb : b ∈ V X := Submodule.subset_span ⟨Y,htY,fun _ => rfl⟩
  refine ⟨⟨b,hb⟩,?_,?_⟩
  · change edgeVelocity X Y e.val.1.val ≠ 0
    rw [velo Y e.val]
    simpa [Y,(ends e.val).symm] using he
  · intro f hp hne
    have hd : dst f.val ≠ src e.val := by
      intro hd
      have ha := f.property.1
      rw [hd] at ha
      exact ha.not_ge hp
    change edgeVelocity X Y f.val.1.val = 0
    rw [velo Y f.val]
    by_cases hs : src f.val = src e.val
    · simpa [Y,hd,hs] using hf f hs hne
    · simp [Y,hd,hs]

private theorem rank (hM : M855) (h : smallSeven X) (R : Rows X) (σ : Order7) :
    Nat.card (W R σ) ≤ Module.finrank ℝ (V X) := by
  classical
  let _ := Fintype.ofFinite (W R σ)
  choose b hb ht using pivot (R:=R) (σ:=σ) hM h
  have hli : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc e
    by_contra hne
    let S := Finset.univ.filter (fun i => c i ≠ 0)
    have he : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
    obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun a => σ (src a.val)) ⟨e,he⟩
    have hh := congrArg (fun u : V X => u.val i.val.1) hc
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,ZeroMemClass.coe_zero,Pi.zero_apply] at hh
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hh
    · exact (mul_ne_zero (Finset.mem_filter.mp hi).2 (hb i)) hh
    · intro j _ hj
      by_cases hz : c j = 0
      · rw [hz,zero_mul]
      · rw [ht j i (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)) hj,mul_zero]
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

private def first (a b c : I) (σ : Order7) : ℕ :=
  if σ a < σ b ∧ σ a < σ c then 1 else 0

/-- Each of the three distinct labels is earliest equally often. -/
private theorem thirds {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 * (∑ σ : Order7, first a b c σ) = Fintype.card Order7 := by
  have swap (i j k : I) (hi : k ≠ i) (hj : k ≠ j) :
      (∑ σ : Order7, first i j k σ) = ∑ σ : Order7, first j i k σ := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (first i j k)]
    apply Finset.sum_congr rfl
    intro σ _
    change first i j k (σ * Equiv.swap i j) = _
    simp [first,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hs := swap a b c hac.symm hbc.symm
  have ht : (∑ σ : Order7, first a b c σ) = ∑ σ : Order7, first c a b σ := by
    rw [← swap a c b hab.symm hbc]
    simp [first,and_comm]
  rw [show 3*(∑ σ : Order7, first a b c σ) = (∑ σ : Order7, first a b c σ) +
      (∑ σ : Order7, first b a c σ) + (∑ σ : Order7, first c a b σ) by omega,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have one (σ : Order7) : first a b c σ + first b a c σ + first c a b σ = 1 := by
    have h1 := σ.injective.ne hab
    have h2 := σ.injective.ne hac
    have h3 := σ.injective.ne hbc
    unfold first
    unfold I at *
    split_ifs <;> omega
  simp [one]

private theorem average (hM : M855) (h : smallSeven X) (R : Rows X) :
    2*(H X).ncard ≤ 3*Module.finrank ℝ (V X) := by
  classical
  have fs (σ : Order7) : (∑ e : D X, first (dst e) (src e) (alt R e) σ) =
      Nat.card (W R σ) := by
    let P := fun e : D X => σ (dst e) < σ (src e) ∧ σ (dst e) < σ (alt R e)
    let _ : DecidablePred P := fun e => inferInstanceAs
      (Decidable (σ (dst e) < σ (src e) ∧ σ (dst e) < σ (alt R e)))
    change (∑ e : D X, if P e then 1 else 0) = Nat.card {e : D X // P e}
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype P,Finset.sum_boole,Nat.cast_id]
  have he (e : D X) : 3 * (∑ σ : Order7, first (dst e) (src e) (alt R e) σ) =
      Fintype.card Order7 :=
    thirds (ends e).symm (alt_ne R e).2.symm (alt_ne R e).1.symm
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=Order7))
  calc
    _ = ∑ _e : D X, Fintype.card Order7 := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
      unfold D
      rw [Fintype.card_prod,Fintype.card_bool,Set.fintypeCard_eq_ncard,mul_comm 2]
    _ = ∑ e : D X, 3 * (∑ σ : Order7, first (dst e) (src e) (alt R e) σ) :=
      Finset.sum_congr rfl fun e _ => (he e).symm
    _ = ∑ σ : Order7, 3 * Nat.card (W R σ) := by
      simp_rw [← fs,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _σ : Order7, 3*Module.finrank ℝ (V X) :=
      Finset.sum_le_sum fun σ _ => Nat.mul_le_mul_left 3 (rank hM h R σ)
    _ = _ := by simp [mul_comm]

end

end M859

theorem verifiedM859 (hM855 : M855) : M859 := by
  intro X h hc
  let R : M859.Rows X := fun i => Classical.choice (M859.row hM855 h hc i)
  exact M859.average hM855 h R

end Sphere.Proofs
