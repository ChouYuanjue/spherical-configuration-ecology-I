import SphereWork.M727.Geometry
open Real Set
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs.M727Vertical
open Sphere.Tasks M727Geometry
noncomputable section

def ord (i j : Fin 8) := (min i j,max i j)

theorem ord_eq {i j k l : Fin 8} (h : ord i j=ord k l) : i=k ∧ j=l ∨ i=l ∧ j=k := by
  unfold ord at h
  rcases le_total i j with h1|h1 <;> rcases le_total k l with h2|h2 <;>
    simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h1,h2] at h <;> tauto

theorem edge_lt {i j : Fin 8} (h : i≠j) : (ord i j).1 < (ord i j).2 := by
  rcases lt_or_gt_of_ne h with hh|hh <;> simp [ord,hh.le,hh]

theorem gram_ord (X : Points 8) (i j : Fin 8) : dGram X (ord i j).1 (ord i j).2=⟪X i,X j⟫ := by
  rcases le_total i j with h|h <;> simp [ord,dGram,h,real_inner_comm (X j) (X i)]

theorem not_three {X : Points 8} {Q : O} (h : meanBelow X 3 0.465)
    {a b c d e : E} (ha : a∈cloud X Q) (hb : b∈cloud X Q) (hc : c∈cloud X Q)
    (hd : d∈cloud X Q) (he : e∈cloud X Q)
    (hn : a≠b ∧ a≠c ∧ b≠c ∧ d≠e ∧ d≠a ∧ d≠b ∧ d≠c)
    (u : 0.465 < ⟪a,b⟫) (v : 0.465 < ⟪a,c⟫) (w : 0.465 < ⟪d,e⟫) : False := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := ha
  obtain ⟨_,⟨j,rfl⟩,rfl⟩ := hb
  obtain ⟨_,⟨k,rfl⟩,rfl⟩ := hc
  obtain ⟨_,⟨l,rfl⟩,rfl⟩ := hd
  obtain ⟨_,⟨m,rfl⟩,rfl⟩ := he
  rcases hn with ⟨hij,hik,hjk,hlm,hli,hlj,hlk⟩
  have F {s t : Fin 8} (h : Q (X s)≠Q (X t)) : s≠t := fun z => h (z ▸ rfl)
  have ff : ord i j≠ord i k := by intro hz;rcases ord_eq hz with ⟨_,h'⟩|⟨h',_⟩;exact F hjk h';exact F hik h'
  have gg : ord i j≠ord l m := by intro hz;rcases ord_eq hz with ⟨h',_⟩|⟨_,h'⟩;exact F hli h'.symm;exact F hlj h'.symm
  have hh : ord i k≠ord l m := by intro hz;rcases ord_eq hz with ⟨h',_⟩|⟨_,h'⟩;exact F hli h'.symm;exact F hlk h'.symm
  let S : Finset (Fin 8 × Fin 8) := {ord i j,ord i k,ord l m}
  have hc : S.card=3 := by simp [S,ff,gg,hh]
  have he (t) (ht : t∈S) : t.1<t.2 := by
    rcases (show t=ord i j ∨ t=ord i k ∨ t=ord l m by simpa [S] using ht) with rfl|rfl|rfl
    · exact edge_lt (F hij)
    · exact edge_lt (F hik)
    · exact edge_lt (F hlm)
  have := h S hc he
  simp [S,ff,gg,hh,gram_ord] at this
  rw [Q.inner_map_map] at u v w
  linarith

theorem noPole {X : Points 8} {w : E} {Q : O} (hx : Configuration X) (hm : Mirror X w)
    (hq : Q w=mirrorNormal) (hc : (fixed X w).ncard=2) (hmax : MaxLt X 0.53)
    (hfront : meanBelow X 3 0.465) (P : E) (hP : P∈topSide (cloud X Q)) : 0<rho P := by
  let C := cloud X Q
  obtain ⟨hdec,hr,ht⟩ := decompose hx hm hq
  change C = rim C ∪ (topSide C ∪ flipZ '' topSide C) at hdec
  change (rim C).ncard=(fixed X w).ncard at hr
  have h3 : (topSide C).ncard=3 := by rw [hc] at hr;change (rim C).ncard+2*(topSide C).ncard=8 at ht;omega
  have hflip (v : E) (hv : v∈topSide C) : flipZ v∈C := hdec.symm ▸ Or.inr (Or.inr ⟨v,hv,rfl⟩)
  have height {v : E} (hv : v∈topSide C) : 0.465<v 2 := by
    have ns : v≠flipZ v := fun e => hv.2.ne ((flipFix _).1 e.symm).symm
    have h := cap hmax hv.1 (hflip v hv) ns
    unfold flipZ reflection at h
    rw [inner_sub_right,real_inner_self_eq_norm_sq,cloud_unit hx hv.1,one_pow,real_inner_smul_right,dotN] at h
    nlinarith [hv.2]
  by_contra! hz
  have hr0 : rho P=0 := le_antisymm hz (polarData _).1
  have hnorm := (radUnit (cloud_unit hx hP.1)).2
  rw [hr0] at hnorm
  have hp1 : P 2=1 := by nlinarith [hP.2]
  have hN : P=mirrorNormal := by
    have hh := (polarData P).2.2.2
    rw [hr0,hp1] at hh;simpa [mirrorNormal] using hh
  have hself (U V : E) (hu : U∈topSide C) (hv : V∈topSide C) (hU : P≠U) (hV : P≠V) (hne : U≠V) : False := by
    have hneg (t v : E) (ht : t∈topSide C) (hv : v∈topSide C) : flipZ t ≠ v := by
      intro hh; have x := congrArg (fun z : E=>z 2) hh
      change flipZ t 2=v 2 at x
      rw [flip3] at x
      linarith [ht.2,hv.2]
    have hnn : flipZ P≠flipZ U := fun h => hU (by simpa only [flipTwice] using congrArg flipZ h)
    have inn (u : E) : ⟪P,u⟫=u 2 := by rw [hN,real_inner_comm,dotN]
    have flipInn : ⟪flipZ P,flipZ U⟫=⟪P,U⟫ := by
      unfold flipZ reflection
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
        dotN,real_inner_comm mirrorNormal U,real_inner_self_eq_norm_sq,normN,one_pow]
      change _=_
      ring
    apply not_three hfront hP.1 hu.1 hv.1 (hflip P hP) (hflip U hu)
      ⟨hU,hV,hne,hnn,hneg _ _ hP hP,hneg _ _ hP hu,hneg _ _ hP hv⟩
    · rw [inn];exact height hu
    · rw [inn];exact height hv
    · rw [flipInn,inn];exact height hu
  obtain ⟨a,b,c,hab,hac,hbc,htop⟩ := Set.ncard_eq_three.mp h3
  have ha : a∈topSide C := htop.symm ▸ (by simp)
  have hb : b∈topSide C := htop.symm ▸ (by simp)
  have hc' : c∈topSide C := htop.symm ▸ (by simp)
  have hh : P=a ∨ P=b ∨ P=c := by change P∈topSide C at hP;rw [htop] at hP;simpa using hP
  rcases hh with rfl|rfl|rfl
  · exact hself b c hb hc' hab hac hbc
  · exact hself a c ha hc' hab.symm hbc hac
  · exact hself a b ha hb hac.symm hbc.symm hab
end
end Sphere.Proofs.M727Vertical
