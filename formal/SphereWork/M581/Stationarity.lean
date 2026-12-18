import SphereWork.M581.LogWitness

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

def lagCoeff (f : ℝ → ℝ) (X : Points 8) (q : ℝ) (y : Points 8) (i j : Fin 8) :=
  deriv f ⟪X i,X j⟫ + weight X q y i j

def balanced (f : ℝ → ℝ) (X : Points 8) (q : ℝ) (y : Points 8) : Prop :=
  ∀ v : Points 8, Tangent X v →
    sumEdges (fun i j => lagCoeff f X q y i j * edgeD X v i j) = 0

theorem radial_balance {f : ℝ → ℝ} {X y : Points 8} {q : ℝ}
    (h : ∀ i, ∃ r : ℝ, force X (lagCoeff f X q y) i = r • X i) :
    balanced f X q y := by
  intro v hv
  have hs (i j : Fin 8) : lagCoeff f X q y j i = lagCoeff f X q y i j := by
    unfold lagCoeff
    rw [real_inner_comm (X j) (X i),weight_symm X q y i j]
  rw [force_balance X v _ hs]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨r,hr⟩ := h i
  rw [hr,real_inner_smul_right,real_inner_comm (X i) (v i),hv i,mul_zero]

theorem transfer_center {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (he : ∀ i, Q (X i) = Y (σ i)) (hy : Centered Y) : Centered X := by
  apply Q.injective
  rw [map_sum,map_zero]
  simp_rw [he]
  rw [Equiv.sum_comp σ Y]
  exact hy

theorem force_transfer {X Y : Points 8} {d e : Fin 8 → Fin 8 → ℝ}
    (Q : O) (σ : Equiv.Perm (Fin 8)) (hX : ∀ i, Q (X i) = Y (σ i))
    (hd : ∀ i j, d i j = e (σ i) (σ j)) (i : Fin 8) :
    Q (force X d i) = force Y e (σ i) := by
  unfold force
  rw [map_sum,← Equiv.sum_comp σ (fun j => (if σ i = j then 0 else e (σ i) j) • Y j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul,hX j,hd i j,Equiv.apply_eq_iff_eq]

theorem equilibrium {ε q : ℝ} {X : Points 8} (hε : 0 < ε) (he : ε < 1/75)
    (hs : 0 < atomScale ε) (hm : 256*atomScale ε < ε*Real.sqrt ε)
    (hq : q = 1/3-ε) (hX : AsZ X q) :
    ∃ u, Tangent X u ∧ Centered u ∧ balanced (leftAtom ε) X q u := by
  obtain ⟨x,y,h,Q,σ,hQ⟩ := align_AsZ (by linarith) (by linarith) hX
  have hg := absolute_root_gap hε h.qpos hq h.sum h.prod
  have hxy := sub_ne_zero.mp (abs_pos.mp ((Real.sqrt_pos.mpr hε).trans_le hg))
  let s := atomScale ε
  let l := weightFlat q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
  let m := weightTall q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
  have hlm : 0 < l ∧ 0 < m := positive_weights hε he hs hm hq
    ⟨h.x₀.le,h.xupper.le⟩ ⟨h.y₀.le,h.yupper.le⟩ h.sum h.prod
  obtain ⟨v,ht,hc,hw⟩ := log_witness h hxy hlm.1 hlm.2
  let u : Points 8 := fun i => Q.symm (v (σ i))
  have hu (i : Fin 8) : Q (u i) = v (σ i) := Q.apply_symm_apply _
  refine ⟨u,?_,transfer_center Q σ hu hc,radial_balance ?_⟩
  · intro i
    rw [← Q.inner_map_map (X i) (u i),hQ i,hu i,ht (σ i)]
  let d (i j : Fin 8) := atomDeriv s (orbitGram q x y i j) + orbitWeight l m i j
  have hd (i j : Fin 8) : lagCoeff (leftAtom ε) X q u i j = d (σ i) (σ j) := by
    unfold lagCoeff d
    rw [leftAtom_deriv hε,← hw,← orbit_gram _ _ _ h]
    unfold weight edgeD
    rw [← Q.inner_map_map (X i) (X j),← Q.inner_map_map (u i) (X j),
      ← Q.inner_map_map (X i) (u j),hQ i,hQ j,hu i,hu j]
  intro i
  obtain ⟨r,hr⟩ := orbit_force_radial h hxy s (σ i)
  refine ⟨r,Q.injective ?_⟩
  rw [force_transfer Q σ hQ hd i,map_smul,hQ i]
  exact hr

end
end Sphere.Proofs.M581Work
