import SphereWork.M549.StableBase

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Each permutation realized at a nearby set is already realized
somewhere in the compact orthogonal group at the base. On an
equivariant perturbation full rank then identifies the maps themselves. -/

namespace Stability
variable {n : ℕ} {X : Points n}

private lemma no_new (X : Points n) :
    ∀ᶠ Y in 𝓝 X, ∀ σ : Equiv.Perm (Fin n), (∃ Q : O, ∀ i, Y (σ i) = Q (Y i)) →
      ∃ R : O, ∀ i, X (σ i) = R (X i) := by
  refine eventually_all.mpr fun σ => ?_
  by_cases e : ∃ R : O, ∀ i, X (σ i) = R (X i)
  · exact Eventually.of_forall fun _ _ => e
  let B : Set (E →L[ℝ] E) := {A | ∀ x, ‖A x‖ = ‖x‖}
  have closed : IsClosed B := by
    simp only [B,ofPred_forall]
    refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    fun_prop
  have bounded : B ⊆ Metric.closedBall 0 1 := by
    intro A h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact A.opNorm_le_bound zero_le_one (fun x => by rw [h,one_mul])
  have compact := (isCompact_closedBall _ _).of_isClosed_subset closed bounded
  have ev : ∀ᶠ Y in 𝓝 X, ∀ A ∈ B, ¬ ∀ i, Y (σ i) = A (Y i) := by
    apply compact.eventually_forall_of_forall_eventually
    intro A hA
    let T : E →ₗᵢ[ℝ] E := ⟨A.toLinearMap,hA⟩
    have s : Function.Surjective T.toLinearMap :=
      LinearMap.injective_iff_surjective.mp (show Function.Injective T.toLinearMap from T.injective)
    have ne : ¬ ∀ i, X (σ i) = A (X i) :=
      fun k => e ⟨LinearIsometryEquiv.ofSurjective T s,k⟩
    push Not at ne
    obtain ⟨i,hi⟩ := ne
    have h : IsClosed {p : Points n × (E →L[ℝ] E) | p.1 (σ i) = p.2 (p.1 i)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    filter_upwards [h.isOpen_compl.mem_nhds (x := (X,A)) hi] with p hp k
    exact hp (k i)
  filter_upwards [ev] with Y h ⟨Q,hQ⟩
  exact (h Q.toContinuousLinearEquiv.toContinuousLinearMap (fun x => Q.norm_map x) hQ).elim

theorem type_near {G L} (c : Configuration X) (f : FullRank X) (h : HasType X G L) :
    ∀ᶠ Y in 𝓝 X, Configuration Y →
      (∀ (Q : O) (σ : Equiv.Perm (Fin n)), (∀ i, X (σ i) = Q (X i)) →
        ∀ i, Y (σ i) = Q (Y i)) → HasType Y G L := by
  filter_upwards [rank_open f,no_new X] with Y fy v cy a
  apply transport c cy _ h
  intro Q σ
  refine ⟨a Q σ,?_⟩
  intro k
  obtain ⟨R,r⟩ := v σ ⟨Q,k⟩
  have u := a R σ r
  have eq : R.toContinuousLinearEquiv.toContinuousLinearMap =
      Q.toContinuousLinearEquiv.toContinuousLinearMap := determined fy fun i => (u i).symm.trans (k i)
  exact fun i => (r i).trans (DFunLike.congr_fun eq (X i))

lemma inj_near (c : Configuration X) :
    ∀ᶠ Y in 𝓝 X, Function.Injective Y := by
  suffices e : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Y i ≠ Y j from
    e.mono fun _ h _ _ eq => by_contra fun v => h _ _ v eq
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases v : i = j
  · exact Eventually.of_forall fun _ u => (u v).elim
  have h : IsClosed {Y : Points n | Y i = Y j} := isClosed_eq (continuous_apply i) (continuous_apply j)
  filter_upwards [h.isOpen_compl.mem_nhds (x := X) (c.1.ne v)] with Y hY _
  exact hY

lemma fixed_type {G L} (c : Configuration X) (f : FullRank X) (h : HasType X G L) :
    ∃ r > 0, ∀ v, fixedSlice X v → ‖v‖ < r → HasType (onSlice X v) G L := by
  have t : Tendsto (onSlice X) (𝓝 0) (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have a := (Lift.point_contDiffAt (X i) (v := 0) (by simp)).continuousAt
    have b := (continuous_apply (A := fun _ : Fin n => E) i).tendsto 0
    simp only [Pi.zero_apply] at b
    simpa [Function.comp_def,Lift.onSlice_eq,Lift.point_zero] using a.tendsto.comp b
  have e : ∀ᶠ v in 𝓝 (0:Points n), fixedSlice X v → HasType (onSlice X v) G L := by
    filter_upwards [t.eventually (inj_near c),t.eventually (type_near c f h)] with v i a hv
    have unit (j) : ‖onSlice X v j‖ = 1 := by
      rw [Lift.onSlice_eq]
      exact Lift.point_norm (c.2 j) (hv.1.1 j)
    apply a ⟨i,unit⟩
    intro Q σ u j
    rw [Lift.onSlice_eq,Lift.onSlice_eq,u,hv.2 Q σ u,Lift.point_map]
  obtain ⟨r,hr,b⟩ := Metric.eventually_nhds_iff.mp e
  exact ⟨r,hr,fun v hv u => b (by rwa [dist_zero_right]) hv⟩

end Stability

end Sphere.Proofs.M549Work
