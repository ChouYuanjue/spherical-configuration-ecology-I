import SphereWork.M727.Frame
open Real Set
namespace Sphere.Proofs.M727Data
open Sphere.Tasks M727Geometry
noncomputable section
set_option maxHeartbeats 1200000

private theorem deliver {X : Points 8} {w : E} {R : O} (hx : Configuration X)
    (hr : R w=mirrorNormal) {α l p q x y z : ℝ}
    (hg : cloud X R=Set.range (sample α (-α) l p q x y (-z)))
    (ha : α∈Icc ((1034:ℝ)/1024/2) (π-1034/1024/2))
    (hl : l∈Icc ((1034:ℝ)/1024/2) (π/2)) (hp : p∈Icc ((1034:ℝ)/1024/2) (π/2))
    (hq : q∈Icc ((1034:ℝ)/1024/2) (π/2))
    (h1 : 0≤x) (h2 : x≤min α (π-α)) (h3 : α≤y) (h4 : α≤z)
    (h5 : π≤y+z) (h6 : y+z≤2*π) (h7 : max y z≤π+α) :
    ∃ (Q : O) (σ : Equiv.Perm (Fin 8)),Q w=mirrorNormal ∧ separatedFixed (fun i=>Q (X (σ i))) := by
  obtain ⟨σ,hσ⟩ := relabel hx hg
  exact ⟨R,σ,hr,α,l,p,q,x,y,z,ha,hl,hp,hq,h1,h2,h3,h4,h5,h6,h7,funext hσ⟩

theorem sep {X : Points 8} {w : E} {Q : O} (hw : Q w=mirrorNormal) (hx : Configuration X)
    (c : Cycle (cloud X Q)) (h : ∀ i,c.L i=0 ↔ i=0 ∨ i=2) :
    ∃ (R : O) (σ : Equiv.Perm (Fin 8)),R w=mirrorNormal ∧ separatedFixed (fun i=>R (X (σ i))) := by
  let o := (c.A 0+c.A 2)/2
  let α := (c.A 2-c.A 0)/2
  let x := c.A 1-o
  let y := c.A 3-o
  let z := 2*π-(c.A 4-o)
  have e0 : -o+c.A 0= -α := by dsimp [α,o];ring
  have e2 : -o+c.A 2=α := by dsimp [α,o];ring
  have e1 : -o+c.A 1=x := by dsimp [x];ring
  have e3 : -o+c.A 3=y := by dsimp [y];ring
  have e4 : -o+c.A 4= -z+2*π := by dsimp [z];ring
  have h01 : c.A 1-c.A 0∈Icc 0 π := c.angles.1 0
  have h12 : c.A 2-c.A 1∈Icc 0 π := c.angles.1 1
  have h23 : c.A 3-c.A 2∈Icc 0 π := c.angles.1 2
  have h34 : c.A 4-c.A 3∈Icc 0 π := c.angles.1 3
  have h40 := c.angles.2
  rcases h01 with ⟨h01a,h01b⟩
  rcases h12 with ⟨h12a,h12b⟩
  rcases h23 with ⟨h23a,h23b⟩
  rcases h34 with ⟨h34a,h34b⟩
  rcases h40 with ⟨h40a,h40b⟩
  have hL0 := (h 0).2 (Or.inl rfl)
  have hL2 := (h 2).2 (Or.inr rfl)
  have H := c.apart 2 0 (by decide) hL2 hL0
  have hangle : cos (2*α)<0.53 := by
    rw [show 2*α = c.A 2-c.A 0 from by dsimp [α]; ring]
    exact H
  have hangle' : cos (2*π-2*α)<0.53 := by rwa [cos_two_pi_sub]
  have hpos : 0≤2*α := by dsimp [α];linarith
  have hpos' : 0≤2*π-2*α := by dsimp [α];linarith
  have ha : α∈Icc ((1034:ℝ)/1024/2) (π-1034/1024/2) :=
    ⟨by linarith [gap _ hpos hangle],by linarith [gap _ hpos' hangle']⟩
  have houter : α≤y ∧ α≤z ∧ π≤y+z ∧ y+z≤2*π ∧ y≤π+α ∧ z≤π+α := by
    dsimp [y,z,α,o]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hy,hz,hs0,hs1,hy',hz'⟩ := houter
  have xx : x≤min α (π-α) ∧ -x≤min α (π-α) := by
    dsimp [x,α,o];constructor <;> apply le_min <;> linarith
  have LA (i : Fin 5) (hi : i≠0 ∧ i≠2) := c.lat i (fun eq => (h i).1 eq |>.elim hi.1 hi.2)
  have hl := LA 1 (by decide)
  have hp := LA 3 (by decide)
  have hq := LA 4 (by decide)
  by_cases hsgn : 0≤x
  · obtain ⟨R,hR,hc⟩ := normal_turn hw c.cloud (-o) 1 (Or.inl rfl)
    apply deliver hx hR (α:=α) (l:=c.L 1) (p:=c.L 3) (q:=c.L 4) (x:=x) (y:=y) (z:=z)
        _ ha hl hp hq hsgn xx.1 hy hz hs0 hs1 (max_le hy' hz')
    rw [hc,unpack,sample_range]
    simp only [one_mul,hL0,hL2,e0,e1,e2,e3,e4,atom_zero,atom_period]
    ac_rfl
  · obtain ⟨R,hR,hc⟩ := normal_turn hw c.cloud o (-1) (Or.inr rfl)
    apply deliver hx hR (α:=α) (l:=c.L 1) (p:=c.L 4) (q:=c.L 3) (x:=-x) (y:=z) (z:=y)
        _ ha hl hq hp (by linarith) xx.2 hz hy (by linarith) (by linarith) (max_le hz' hy')
    have f0 : o-c.A 0=α := by linarith
    have f1 : o-c.A 1= -x := by linarith
    have f2 : o-c.A 2= -α := by linarith
    have f3 : o-c.A 3= -y := by linarith
    have f4 : o-c.A 4=z-2*π := by linarith
    rw [hc,unpack,sample_range]
    simp only [neg_one_mul,←sub_eq_add_neg,hL0,hL2,f0,f1,f2,f3,f4,atom_zero,atom_subperiod]
    ac_rfl
end
end Sphere.Proofs.M727Data
