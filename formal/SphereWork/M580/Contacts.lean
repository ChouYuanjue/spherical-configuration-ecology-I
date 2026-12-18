import SphereWork.M580.Canonical
import SphereWork.M580.ModeAlgebra

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

theorem topIndex_inj : Function.Injective topIndex := by
  intro h g e
  exact Sum.inl.inj (finSumFinEquiv.injective e)

theorem botIndex_inj : Function.Injective botIndex := by
  intro h g e
  exact Sum.inr.inj (finSumFinEquiv.injective e)

theorem shift_left_inv (h g : SignGroup) : shift h (shift h g) = g := by
  fin_cases h <;> fin_cases g <;> rfl

theorem exists_succ_of_ne_zero (g : SignGroup) (hg : g ≠ 0) :
    ∃ i : Fin 3, i.succ = g := by
  fin_cases g
  · exact (hg rfl).elim
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem shift_succ_ne (h : SignGroup) (i : Fin 3) : h ≠ shift h i.succ := by
  intro e
  have he := congrArg (shift h) e
  rw [shift_left_inv,(shift_eq_zero_iff h h).mpr rfl] at he
  exact Fin.succ_ne_zero i he.symm

def canonicalEdge {q : ℝ} {u v : Profile} (hq : 0 < q) (hprod : ∀ i, u i*v i = q)
    (p : SignGroup × Fin 3) : activeAt (canonicalPoints u v) q :=
  ⟨(topIndex p.1,botIndex (shift p.1 p.2.succ)),
    top_lt_bot _ _, (crossContact hq hprod _ _).mpr (shift_succ_ne _ _)⟩

theorem canonicalEdge_inj {q : ℝ} {u v : Profile} (hq : 0 < q) (hprod : ∀ i, u i*v i = q) :
    Function.Injective (canonicalEdge hq hprod) := by
  rintro ⟨h,i⟩ ⟨g,j⟩ e
  have he : topIndex h = topIndex g := congrArg (fun p => p.val.1) e
  have he' := topIndex_inj he
  subst g
  have hj : botIndex (shift h i.succ) = botIndex (shift h j.succ) :=
    congrArg (fun p => p.val.2) e
  have hshift := congrArg (shift h) (botIndex_inj hj)
  have hsucc : i.succ = j.succ := by simpa only [shift_left_inv] using hshift
  exact congrArg (Prod.mk h) (Fin.succ_inj.mp hsucc)

theorem canonicalEdge_surj {q : ℝ} {u v : Profile} (hlo : (8:ℝ)/25 < q) (hq : 0 < q)
    (hprod : ∀ i, u i*v i = q)
    (hu : ∀ i, u i^2 < 3/5) (hv : ∀ i, v i^2 < 3/5)
    (hU : u 0^2+u 1^2+u 2^2 = 1) (hV : v 0^2+v 1^2+v 2^2 = 1) :
    Function.Surjective (canonicalEdge hq hprod) := by
  rintro ⟨⟨i,j⟩,hp⟩
  change i < j ∧ ⟪canonicalPoints u v i,canonicalPoints u v j⟫ = q at hp
  rcases index_dichotomy i with ⟨h,rfl⟩|⟨h,rfl⟩ <;>
    rcases index_dichotomy j with ⟨g,rfl⟩|⟨g,rfl⟩
  · have hh : h ≠ g := fun e => hp.1.ne (congrArg topIndex e)
    have hc := physicalInner_lt hlo hu hU hh
    rw [canonical_top,canonical_top] at hp
    rw [hp.2] at hc
    exact ((lt_irrefl q) hc).elim
  · have hh := (crossContact hq hprod h g).mp hp.2
    have hn : shift h g ≠ 0 := fun e => hh ((shift_eq_zero_iff h g).mp e)
    obtain ⟨l,hl⟩ := exists_succ_of_ne_zero _ hn
    refine ⟨(h,l),Subtype.ext ?_⟩
    change (topIndex h,botIndex (shift h l.succ)) = (topIndex h,botIndex g)
    rw [hl,shift_left_inv]
  · exact (not_lt_of_ge (top_lt_bot g h).le hp.1).elim
  · have hh : h ≠ g := fun e => hp.1.ne (congrArg botIndex e)
    have hc := physicalInner_lt hlo hv hV hh
    rw [canonical_bot,canonical_bot,inner_neg_left,inner_neg_right,neg_neg] at hp
    rw [hp.2] at hc
    exact ((lt_irrefl q) hc).elim

def canonicalEdgeEquiv {q : ℝ} {u v : Profile} (hlo : (8:ℝ)/25 < q) (hq : 0 < q)
    (hprod : ∀ i, u i*v i = q)
    (hu : ∀ i, u i^2 < 3/5) (hv : ∀ i, v i^2 < 3/5)
    (hU : u 0^2+u 1^2+u 2^2 = 1) (hV : v 0^2+v 1^2+v 2^2 = 1) :
    (SignGroup × Fin 3) ≃ activeAt (canonicalPoints u v) q :=
  Equiv.ofBijective (canonicalEdge hq hprod)
    ⟨canonicalEdge_inj hq hprod,canonicalEdge_surj hlo hq hprod hu hv hU hV⟩

theorem canonical_ncard {q : ℝ} {u v : Profile} (hlo : (8:ℝ)/25 < q) (hq : 0 < q)
    (hprod : ∀ i, u i*v i = q)
    (hu : ∀ i, u i^2 < 3/5) (hv : ∀ i, v i^2 < 3/5)
    (hU : u 0^2+u 1^2+u 2^2 = 1) (hV : v 0^2+v 1^2+v 2^2 = 1) :
    (activeAt (canonicalPoints u v) q).ncard = 12 := by
  classical
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (canonicalEdgeEquiv hlo hq hprod hu hv hU hV)]
  norm_num [Nat.card_eq_fintype_card]

end

end Sphere.Proofs.M580Work
