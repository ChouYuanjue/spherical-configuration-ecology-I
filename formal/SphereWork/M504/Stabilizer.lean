import SphereWork.M504.LocalMinBridge

noncomputable section
open Filter Set Metric
open scoped RealInnerProductSpace BigOperators Topology
namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m : ℕ}

/-! The stabilizer's action on a normal representative uses the same
rotation transport as the in-project M501 method. Local uniqueness
makes the branch fixed under each such transformation. -/
private lemma normal_action {X v : Points n} (nv : normalSlice X v)
    {Q : O} {σ : Equiv.Perm (Fin n)} (h : ∀ i, X (σ i) = Q (X i)) :
    let u := fun i => Q.symm (v (σ i))
    normalSlice X u ∧ ‖u‖ = ‖v‖ ∧
      ∀ i, onSlice X u i = Q.symm (onSlice X v (σ i)) := by
  let u := fun i => Q.symm (v (σ i))
  have qu (i) : Q (u i) = v (σ i) := Q.apply_symm_apply _
  have nu (i) : ‖u i‖ = ‖v (σ i)‖ := Q.symm.norm_map _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    change ⟪X i,u i⟫ = 0
    rw [← Q.inner_map_map,qu,← h,nv.1]
  · rintro z ⟨A,hA,eA⟩
    let B : E →ₗ[ℝ] E :=
      Q.toLinearEquiv.toLinearMap.comp (A.comp Q.symm.toLinearEquiv.toLinearMap)
    have b (x) : B x = Q (A (Q.symm x)) := rfl
    have skewB (x y) : ⟪B x,y⟫ + ⟪x,B y⟫ = 0 := by
      rw [← Q.symm.inner_map_map (B x),← Q.symm.inner_map_map x,b,b,
        Q.symm_apply_apply,Q.symm_apply_apply,hA]
    have e0 := nv.2 (fun i => B (X i)) ⟨B,skewB,fun _ => rfl⟩
    rw [← e0,← Equiv.sum_comp σ (fun i => ⟪v i,B (X i)⟫)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change ⟪u i,z i⟫ = ⟪v (σ i),B (X (σ i))⟫
    rw [← Q.inner_map_map (u i),qu,eA,b,h,Q.symm_apply_apply]
  · change ‖u‖ = _
    refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun i => (nu i).trans_le (norm_le_pi_norm v _))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [← nu]
      exact norm_le_pi_norm _ _
  · intro i
    change onSlice X u i = _
    simp only [onSlice,sphericalPath,nu,h i,map_add,map_smul,Q.symm_apply_apply]
    rfl

theorem branch_fixed {X : Points n} {p : Vec m → normalSpace X}
    {a w : Fin k → ℝ} (hX : UnitPoints X) (hp : ContinuousAt p 0) (hp0 : p 0 = 0)
    (hgraph : ∀ᶠ u : Vec m × normalSpace X in 𝓝 (0,0), normalGrad a w u = 0 ↔ p u.1 = u.2)
    (hglobal : ∀ᶠ z : Vec m in 𝓝 0, ∀ Y : Points n, UnitPoints Y →
      objective a w z (normalMap X (p z)) ≤ objective a w z Y) :
    ∀ᶠ z : Vec m in 𝓝 0, fixedSlice X (p z).val := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hgraph
  have ev : ∀ᶠ z in 𝓝 (0 : Vec m), p z ∈ ball (0 : normalSpace X) ε :=
    hp (by rw [hp0]; exact ball_mem_nhds _ hε)
  filter_upwards [ev,ball_mem_nhds (0 : Vec m) hε,hglobal] with z hpz hz hg
  have hv := mem_normalSpace.mp (p z).property
  refine ⟨hv,?_⟩
  intro Q σ hσ
  obtain ⟨hU,hn,hslice⟩ := normal_action hv hσ
  let q : normalSpace X := ⟨fun i => Q.symm ((p z).val (σ i)),mem_normalSpace.mpr hU⟩
  have hq : ‖q‖ = ‖p z‖ := by
    calc
      _ = ‖q.val‖ := (Submodule.norm_coe q).symm
      _ = ‖(p z).val‖ := hn
      _ = _ := Submodule.norm_coe _
  have hShape : shape (normalMap X q) = shape (normalMap X (p z)) :=
    (shape_eq_iff _ _).mpr ⟨Q.symm,σ,hslice⟩
  have hG : normalGrad a w (z,q) = 0 :=
    normalGrad_at_global hX a w z (fun Y hY => by rw [objective_shape a w z hShape]; exact hg Y hY)
  have hd : dist (z,q) ((0 : Vec m),(0 : normalSpace X)) < ε := by
    rw [Prod.dist_eq,dist_zero_right,dist_zero_right,max_lt_iff,hq]
    exact ⟨by simpa only [mem_ball,dist_zero_right] using hz,
      by simpa only [mem_ball,dist_zero_right] using hpz⟩
  have hqeq := (he hd).mp hG
  intro i
  have hi := congrArg (fun w : normalSpace X => Q (w.val i)) hqeq
  exact (Q.apply_symm_apply _).symm.trans hi.symm

end Sphere.Proofs.M504Work
