import SphereWork.M727.Cycle
open Real Set
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M727Data
open Sphere.Tasks M727Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 1500

def atom (l t : ℝ) : Set E := {polar (sin l) t,polar (-sin l) t}
theorem atom_period (l t : ℝ) : atom l (t+2*π)=atom l t := by simp [atom,polar_period]
theorem atom_subperiod (l t : ℝ) : atom l (t-2*π)=atom l t := by
  rw [←atom_period l (t-2*π),sub_add_cancel]
theorem atom_zero (t) : atom 0 t={polar 0 t} := by simp [atom]
theorem unpack (L A : Fin 5 → ℝ) :
    reps L A = atom (L 0) (A 0) ∪ (atom (L 1) (A 1) ∪ (atom (L 2) (A 2) ∪
      (atom (L 3) (A 3) ∪ atom (L 4) (A 4)))) := by
  ext x
  simp only [reps, Set.mem_ofPred_eq, Set.mem_union, atom, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  rw [show (0 : Fin 4).succ = (1 : Fin 5) from by decide,
    show (0 : Fin 3).succ.succ = (2 : Fin 5) from by decide,
    show (0 : Fin 2).succ.succ.succ = (3 : Fin 5) from by decide,
    show (0 : Fin 1).succ.succ.succ.succ = (4 : Fin 5) from by decide]

theorem normal_turn {X : Points 8} {w : E} {Q : O} (hw : Q w=mirrorNormal)
    {L A : Fin 5 → ℝ} (h : cloud X Q=reps L A) (δ e : ℝ) (he : Sign e) :
    ∃ R : O,R w=mirrorNormal ∧ cloud X R=reps L (fun i => δ+e*A i) := by
  obtain ⟨T,hT⟩ := turn_isometry δ e 1 he (Or.inl rfl)
  have ht (p : E) : T p=turn δ e 1 p := congrFun hT p
  have hz (z t : ℝ) : T (polar z t)=polar z (δ+e*t) := by
    rw [ht]
    rcases he with rfl|rfl
    · simp [turn,polar,xyz,cos_add,sin_add]  <;> (try ring) <;> simp
    · simp [turn,polar,xyz,cos_sub,sin_sub,sub_eq_add_neg,cos_add,sin_add]  <;> (try ring) <;> simp
  refine ⟨Q.trans T,?_,?_⟩
  · change T (Q w)=_;rw [hw,ht];simp [turn,mirrorNormal,xyz]
  · have hc : cloud X (Q.trans T)=T '' cloud X Q := by
      ext y
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨Q (X i),⟨X i,Set.mem_range_self _,rfl⟩,rfl⟩
      · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
        exact ⟨X i,Set.mem_range_self _,rfl⟩
    rw [hc,h]
    ext y
    constructor
    · rintro ⟨u,⟨i,hu|hu⟩,rfl⟩
      · exact ⟨i,Or.inl (congrArg T hu |>.trans (hz _ _))⟩
      · exact ⟨i,Or.inr (congrArg T hu |>.trans (hz _ _))⟩
    · rintro ⟨i,rfl|rfl⟩
      · exact ⟨polar (sin (L i)) (A i),⟨i,Or.inl rfl⟩,hz _ _⟩
      · exact ⟨polar (-sin (L i)) (A i),⟨i,Or.inr rfl⟩,hz _ _⟩

def sample (u v l p q x y z : ℝ) : Points 8 :=
  ![polar 0 u, polar 0 v,polar (sin l) x,polar (-sin l) x,
    polar (sin p) y,polar (-sin p) y,polar (sin q) z,polar (-sin q) z]

private theorem rangeEight {V : Type} (a b c d e f g h : V) :
    Set.range ![a,b,c,d,e,f,g,h] =
      {a} ∪ ({b} ∪ ({c,d} ∪ ({e,f} ∪ {g,h}))) := by
  ext t
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h | h | h | h | h) <;> subst t <;> tauto
  · rintro (h | h | (h | h) | (h | h) | h | h) <;> subst t <;> tauto

theorem sample_range (u v l p q x y z : ℝ) :
    Set.range (sample u v l p q x y z)=
      {polar 0 u} ∪ ({polar 0 v} ∪ (atom l x ∪ (atom p y ∪ atom q z))) := by
  unfold sample atom
  exact rangeEight _ _ _ _ _ _ _ _

theorem adj {X : Points 8} {w : E} {Q : O} (hw : Q w=mirrorNormal) (hx : Configuration X)
    (c : Cycle (cloud X Q)) (h : ∀ i,c.L i=0 ↔ i=0 ∨ i=1) :
    ∃ (R : O) (σ : Equiv.Perm (Fin 8)),R w=mirrorNormal ∧
      adjacentFixed (fun i => R (X (σ i))) := by
  let Y := sample (c.A 0) (c.A 1) (c.L 2) (c.L 3) (c.L 4) (c.A 2) (c.A 3) (c.A 4)
  have h0 := (h 0).2 (Or.inl rfl)
  have h1 := (h 1).2 (Or.inr rfl)
  have he : cloud X Q=Set.range Y := by
    refine c.cloud.trans ?_
    rw [unpack,h0,h1,atom_zero,atom_zero];exact (sample_range ..).symm
  obtain ⟨σ,heq⟩ := relabel hx he
  refine ⟨Q,σ,hw,c.A,![sin (c.L 2),sin (c.L 3),sin (c.L 4)],?_,c.angles.1,c.angles.2,?_⟩
  · have hh (i : Fin 5) (hi : i≠0 ∧ i≠1) : 0<sin (c.L i) ∧ sin (c.L i)≤1 := by
      have H := c.lat i (fun eq => ((h i).1 eq).elim hi.1 hi.2)
      exact ⟨sin_pos_of_pos_of_lt_pi (by linarith [H.1]) (by linarith [H.2,pi_pos]),sin_le_one _⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun impossible => Fin.elim0 impossible) k) j) i
    · exact hh 2 (by decide)
    · exact hh 3 (by decide)
    · exact hh 4 (by decide)
  · exact funext heq
end
end Sphere.Proofs.M727Data
