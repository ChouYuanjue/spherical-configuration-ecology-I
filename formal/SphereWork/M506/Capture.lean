/- Action of a stabilizer pair on the full normal space.
   Adapted from SphereProofs/M501.lean by @ChouYuanjue (PR #726),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M506.Move
import SphereWork.M506.Graph

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n m : ℕ} {X : Points n} {f : ℝ → ℝ}

private lemma act {v : Points n} (nv : normalSlice X v)
    {Q : O} {σ : Equiv.Perm (Fin n)} (m : ∀ i, X (σ i) = Q (X i)) :
    let w := fun i => Q.symm (v (σ i))
    normalSlice X w ∧ ‖w‖ = ‖v‖ ∧
    ∀ i, onSlice X w i = Q.symm (onSlice X v (σ i)) := by
  let w := fun i => Q.symm (v (σ i))
  have qw (i) : Q (w i) = v (σ i) := Q.apply_symm_apply _
  have nw (i) : ‖w i‖ = ‖v (σ i)‖ := Q.symm.norm_map _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    change ⟪X i,w i⟫ = 0
    rw [← Q.inner_map_map,qw,← m,nv.1]
  · rintro z ⟨A,hA,eA⟩
    let B : E →ₗ[ℝ] E :=
      Q.toLinearEquiv.toLinearMap.comp (A.comp Q.symm.toLinearEquiv.toLinearMap)
    have b (x) : B x = Q (A (Q.symm x)) := rfl
    have skewB (x y) : ⟪B x,y⟫ + ⟪x,B y⟫ = 0 := by
      rw [← Q.symm.inner_map_map (B x), ← Q.symm.inner_map_map x,b,b,
        Q.symm_apply_apply,Q.symm_apply_apply,hA]
    have zero := nv.2 (fun i => B (X i)) ⟨B,skewB,fun i => rfl⟩
    rw [← zero,← Equiv.sum_comp σ (fun i => ⟪v i,B (X i)⟫)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change ⟪w i,z i⟫ = ⟪v (σ i),B (X (σ i))⟫
    rw [← Q.inner_map_map (w i),qw,eA,b,m,Q.symm_apply_apply]
  · change ‖w‖ = _
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (nw i).trans_le (norm_le_pi_norm v _)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [← nw]
      exact norm_le_pi_norm _ _
  · intro i
    change onSlice X w i = _
    simp only [onSlice,sphericalPath,nw,m i,map_add,map_smul,Q.symm_apply_apply]
    rfl

private lemma transfer {Y Z : Points n} {g : ℝ → ℝ} (hy : Minimum (dot g) Y)
    (cz : Configuration Z) (e : Energy (dot g) Z = Energy (dot g) Y) :
    Minimum (dot g) Z :=
  ⟨cz,fun A hA => e.trans_le (hy.2 A hA)⟩

theorem capture (hc : Configuration X) {p : Vec m → sectionSpace X}
    (hp : p 0 = 0) (hs : ContDiffAt ℝ 2 p 0)
    (hu : ∀ᶠ z : Vec m × sectionSpace X in 𝓝 0,
      grad (family f X m) z = 0 → z.2 = p z.1) :
    ∃ d > 0, ∀ᶠ w in 𝓝 0,
      (∀ Y, Minimum (dot (withNodes f w)) Y → dist (shape X) (shape Y) < d →
        Minimum (dot (withNodes f w)) (sliceMap X (p w))) ∧
      (Minimum (dot (withNodes f w)) (sliceMap X (p w)) → fixedSlice X (p w).val) := by
  have hn : ∀ᶠ z : Vec m × sectionSpace X in 𝓝 0,
      Configuration (sliceMap X z.2) ∧
      (Minimum (dot (withNodes f z.1)) (sliceMap X z.2) → z.2 = p z.1) := by
    have hv := (slice_config hc).eventually_nhds
    filter_upwards [hu,(continuous_snd.tendsto (0 : Vec m × sectionSpace X)).eventually hv]
      with z hz hvz
    exact ⟨hvz.self_of_nhds,fun h => hz (critical _ _ hvz h)⟩
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨d,hd,halign⟩ := align hc hr
  have hsmall : ∀ᶠ w in 𝓝 0, ‖p w‖ < r :=
    hs.continuousAt.norm.eventually (gt_mem_nhds (by simpa [hp] using hr))
  refine ⟨d,hd,?_⟩
  filter_upwards [ball_mem_nhds (0:Vec m) hr,hsmall] with w hw hw'
  rw [mem_ball,dist_zero_right] at hw
  have uniq (v : sectionSpace X) (hv : ‖v‖ < r) :=
    hr' (y := (w,v)) (by rw [dist_zero_right,Prod.norm_def]; exact max_lt hw hv)
  constructor
  · intro Y hy hnear
    obtain ⟨v,hv,e⟩ := halign Y hy.1 hnear
    have hmin := transfer hy (uniq v hv).1 (e _)
    have eq : v = p w := (uniq v hv).2 hmin
    rwa [← eq]
  · intro hmin
    have nv : normalSlice X (p w).val := (p w).property
    refine ⟨nv,?_⟩
    intro Q σ he i
    obtain ⟨hu,eu,es⟩ := act nv he
    let u : sectionSpace X := ⟨_,hu⟩
    have hnorm : ‖u‖ < r := eu.trans_lt hw'
    have hmov : Minimum (dot (withNodes f w)) (sliceMap X u) :=
      transfer hmin (uniq u hnorm).1 (energy_move _ Q.symm σ es)
    have eq : u = p w := (uniq u hnorm).2 hmov
    have e : Q.symm ((p w).val (σ i)) = (p w).val i :=
      congrArg (fun a : sectionSpace X => a.val i) eq
    exact Q.symm_apply_eq.mp e

end Sphere.Proofs.M506Work
