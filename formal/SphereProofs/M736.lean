import SphereTasks.Part7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M736Work
noncomputable section
variable {X : Points 8} {u v x : E}


private def group (u v : E) : Set (E → E) :=
  {id, reflection u, reflection v, reflection u ∘ reflection v}

private lemma orbit_eq (u v x : E) :
    orbit (group u v) x = {x,reflection u x,reflection v x,reflection u (reflection v x)} := by
  ext y
  constructor
  · rintro ⟨g,h,rfl⟩
    simp only [group,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [Function.comp_apply]
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨id,by simp [group],rfl⟩
    · exact ⟨reflection u,by simp [group],rfl⟩
    · exact ⟨reflection v,by simp [group],rfl⟩
    · exact ⟨reflection u ∘ reflection v,by simp [group],rfl⟩

private lemma flip (h : Mirror X u) (hx : x ∈ Set.range X) : reflection u x ∈ Set.range X :=
  h.2 ▸ Set.mem_image_of_mem (reflection u) hx

private lemma dot_neg (h : Mirror X u) (x : E) : ⟪reflection u x,u⟫ = -⟪x,u⟫ := by
  rw [reflection,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.1]
  ring

private lemma dot_ortho (h : ⟪u,v⟫=0) (x : E) : ⟪reflection u x,v⟫ = ⟪x,v⟫ := by
  rw [reflection,inner_sub_left,real_inner_smul_left,h,mul_zero,sub_zero]

private lemma twice (h : Mirror X u) (x : E) : reflection u (reflection u x)=x := by
  rw [reflection,dot_neg h,reflection,mul_neg,neg_smul,sub_neg_eq_add,
    sub_add_cancel]

private lemma commute (h : ⟪u,v⟫=0) (x : E) :
    reflection u (reflection v x)=reflection v (reflection u x) := by
  have hs : ⟪v,u⟫=0 := (real_inner_comm _ _).trans h
  conv_lhs => rw [reflection,dot_ortho hs]
  conv_rhs => rw [reflection,dot_ortho h]
  rw [reflection,reflection,sub_right_comm]

private lemma pair (_hu : Mirror X u) (hv : Mirror X v) (h : ⟪u,v⟫=0)
    (hf : (fixed X u).ncard=2) (hd : Disjoint (fixed X u) (fixed X v))
    (hx : x ∈ fixed X u) : orbit (group u v) x = fixed X u := by
  have hn : x ≠ reflection v x := fun e => Set.disjoint_left.mp hd hx ⟨hx.1,e.symm⟩
  have hk : reflection v x ∈ fixed X u :=
    ⟨flip hv hx.1, by rw [commute h,hx.2]⟩
  rw [orbit_eq,commute h,hx.2]
  have e : ({x,x,reflection v x,reflection v x} : Set E) = {x,reflection v x} := by ext;simp
  rw [e]
  apply Set.eq_of_subset_of_ncard_le
  · exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hk)
  · rw [hf,Set.ncard_pair hn]
  · exact Set.finite_of_ncard_ne_zero (by omega)

private lemma outside (hv : Mirror X v) (h : ⟪u,v⟫=0)
    (hx : x ∈ Set.range X \ (fixed X u ∪ fixed X v)) :
    reflection v x ∈ Set.range X \ (fixed X u ∪ fixed X v) := by
  refine ⟨flip hv hx.1,?_⟩
  rintro (hu|hw)
  · have he := hu.2
    rw [commute h] at he
    apply hx.2
    left
    exact ⟨hx.1,by simpa only [twice hv] using congrArg (reflection v) he⟩
  · have he := hw.2
    rw [twice hv] at he
    exact hx.2 (Or.inr ⟨hx.1,he.symm⟩)

private def rest (X : Points 8) (u v : E) := Set.range X \ (fixed X u ∪ fixed X v)

private lemma orphan (_h : Mirror X u) (hx : x ∈ Set.range X) (hn : x ∉ fixed X u) :
    ⟪x,u⟫ ≠ 0 := by
  intro he
  exact hn ⟨hx,by simp [reflection,he]⟩

private lemma quad (hu : Mirror X u) (hv : Mirror X v) (h : ⟪u,v⟫=0)
    (hr : (rest X u v).ncard=4) (hx : x ∈ rest X u v) :
    orbit (group u v) x = rest X u v := by
  have hs : ⟪v,u⟫=0 := (real_inner_comm _ _).trans h
  have h₁ : reflection u x ∈ rest X u v := by
    have hy : x ∈ rest X v u := by rwa [rest,Set.union_comm]
    rw [rest,Set.union_comm]
    exact outside hu hs hy
  have h₂ : reflection v x ∈ rest X u v := outside hv h hx
  have h₃ : reflection u (reflection v x) ∈ rest X u v := by
    rw [commute h]
    exact outside hv h h₁
  have hn := orphan hu hx.1 (fun k => hx.2 (Or.inl k))
  have hm := orphan hv hx.1 (fun k => hx.2 (Or.inr k))
  have ne {p q : E} (r : E) (he : ⟪p,r⟫ ≠ ⟪q,r⟫) : p ≠ q :=
    fun e => he (congrArg (fun z : E => ⟪z,r⟫) e)
  have e₁ : x ≠ reflection u x := ne u (by rw [dot_neg hu]; intro e;apply hn;linarith only [e])
  have e₂ : x ≠ reflection v x := ne v (by rw [dot_neg hv]; intro e;apply hm;linarith only [e])
  have e₃ : x ≠ reflection u (reflection v x) := ne u (by rw [dot_neg hu,dot_ortho hs]; intro e;apply hn;linarith only [e])
  have e₄ : reflection u x ≠ reflection v x := ne u (by rw [dot_neg hu,dot_ortho hs]; intro e;apply hn;linarith only [e])
  have e₅ : reflection u x ≠ reflection u (reflection v x) :=
    ne v (by rw [dot_ortho h,dot_ortho h,dot_neg hv]; intro e;apply hm;linarith only [e])
  have e₆ : reflection v x ≠ reflection u (reflection v x) :=
    ne u (by rw [dot_neg hu,dot_ortho hs]; intro e;apply hn;linarith only [e])
  rw [orbit_eq]
  apply Set.eq_of_subset_of_ncard_le
  · exact Set.insert_subset hx (Set.insert_subset h₁
      (Set.insert_subset h₂ (Set.singleton_subset_iff.mpr h₃)))
  · rw [hr,Set.ncard_insert_of_notMem (by simp [e₁,e₂,e₃]) (by simp),
      Set.ncard_insert_of_notMem (by simp [e₄,e₅]) (by simp),Set.ncard_pair e₆]
  · exact Set.finite_of_ncard_ne_zero (by omega)

private lemma group_swap (u v : E) (h : ⟪u,v⟫=0) : group v u=group u v := by
  have e : reflection u ∘ reflection v = reflection v ∘ reflection u := funext (commute h)
  rw [group,group,e,Set.insert_comm (reflection v) (reflection u)]

private lemma partition (hx : Configuration X) (hu : Mirror X u) (hv : Mirror X v)
    (h : ⟪u,v⟫=0) (hf : (fixed X u).ncard=2) (hg : (fixed X v).ncard=2)
    (hd : Disjoint (fixed X u) (fixed X v)) :
    OrbitSizes X (group u v) [2,2,4] := by
  have hr : (rest X u v).ncard=4 := by
    have hs : fixed X u ∪ fixed X v ⊆ Set.range X := by
      rintro _ (h|h) <;> exact h.1
    rw [rest,Set.ncard_sdiff hs ((Set.finite_range X).subset hs),Set.ncard_union_eq hd
      (Set.finite_of_ncard_ne_zero (by omega)) (Set.finite_of_ncard_ne_zero (by omega)),
      Set.ncard_range_of_injective hx.1,hf,hg]
    norm_num
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero (show (fixed X u).ncard ≠ 0 by omega)
  obtain ⟨q,hq⟩ := Set.nonempty_of_ncard_ne_zero (show (fixed X v).ncard ≠ 0 by omega)
  obtain ⟨r,hr'⟩ := Set.nonempty_of_ncard_ne_zero (show (rest X u v).ncard ≠ 0 by omega)
  have ha := pair hu hv h hf hd hp
  have hb := pair hv hu ((real_inner_comm _ _).trans h) hg hd.symm hq
  rw [group_swap u v h] at hb
  have hc := quad hu hv h hr hr'
  let pts : Fin 3 → E := ![p,q,r]
  refine ⟨pts,?_,?_⟩
  · intro i
    change Fin 3 at i
    fin_cases i
    · exact ⟨hp.1,ha ▸ hf⟩
    · exact ⟨hq.1,hb ▸ hg⟩
    · exact ⟨hr'.1,hc ▸ hr⟩
  · intro x hx
    by_cases hu' : x ∈ fixed X u
    · refine ⟨(0:Fin 3),(show x ∈ orbit (group u v) p by rwa [ha]),?_⟩
      intro i hi
      change Fin 3 at i
      fin_cases i
      · rfl
      · exact (Set.disjoint_left.mp hd hu' (hb ▸ hi)).elim
      · exact ((show x ∈ rest X u v from hc ▸ hi).2 (Or.inl hu')).elim
    by_cases hv' : x ∈ fixed X v
    · refine ⟨(1:Fin 3),(show x ∈ orbit (group u v) q by rwa [hb]),?_⟩
      intro i hi
      change Fin 3 at i
      fin_cases i
      · exact (hu' (ha ▸ hi)).elim
      · rfl
      · exact ((show x ∈ rest X u v from hc ▸ hi).2 (Or.inr hv')).elim
    · have hz : x ∈ rest X u v := ⟨hx,fun h => h.elim hu' hv'⟩
      refine ⟨(2:Fin 3),(show x ∈ orbit (group u v) r by rwa [hc]),?_⟩
      intro i hi
      change Fin 3 at i
      fin_cases i
      · exact (hu' (ha ▸ hi)).elim
      · exact (hv' (hb ▸ hi)).elim
      · rfl

end
end M736Work

theorem verifiedM736 (hM735 : M735) : M736 := by
  intro V X u hv hm hu hf
  obtain ⟨v,⟨h₁,h₂⟩,hg,hd⟩ := hM735 X u ⟨V,hv,hm⟩ hu hf
  exact ⟨v,⟨h₁,h₂⟩,hg,hd,M736Work.partition hm.1 hu h₁ h₂ hf hg hd⟩

end Sphere.Proofs
