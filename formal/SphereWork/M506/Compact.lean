/- Compactness of the unit configuration space, used with continuous energies.
   Adapted from SphereProofs/M203.lean by @ChouYuanjue (PR #624),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M506.Closed

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n k m : ℕ} {f : ℝ → ℝ}

lemma distinct_near {X : Points n} (c : Configuration X) :
    ∀ᶠ Y in 𝓝 X, Function.Injective Y := by
  have h : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Y i ≠ Y j := by
    simp only [eventually_all]
    intro i j hij
    have a : Continuous (fun Y : Points n => Y i - Y j) :=
      (continuous_apply i).sub (continuous_apply j)
    have b : X i - X j ≠ 0 := sub_ne_zero.mpr (c.1.ne hij)
    filter_upwards [a.continuousAt.eventually_ne b] with Y hY using sub_ne_zero.mp hY
  filter_upwards [h] with Y hY using fun i j e => by_contra fun h' => hY i j h' e

/-- Compactness is applied on the closed space. Away from the prescribed
neighbourhood each point admits a strict comparison with a configuration.
The competitor may depend on the point. -/
theorem localize (m : ℕ) (h203 : M203) (h204 : M204) (hn : n = 7 ∨ n = 8)
    (hf : Model k f) {A : Set (Points n)}
    (ha : ∀ X, Minimum (dot f) X → A ∈ 𝓝 X) :
    ∀ᶠ w : Vec m in 𝓝 0, ∃ Y ∈ A, Minimum (dot (withNodes f w)) Y := by
  let K := {Z : Points n | UnitPoints Z}
  have hc : IsCompact K := by
    simpa only [K,UnitPoints,mem_sphere_zero_iff_norm] using
      (isCompact_pi_infinite (s := fun _ : Fin n => Metric.sphere (0 : E) 1)
        (fun _ => isCompact_sphere _ _))
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
  have hne : K.Nonempty := ⟨fun _ => x, fun _ => mem_sphere_zero_iff_norm.mp hx⟩
  let E' (z : Vec m × Points n) := Energy (dot (withNodes f z.1)) z.2
  have he : Continuous E' := (energy_smooth hf.smooth).continuous
  let good := A ∩ {X : Points n | Function.Injective X}
  let R := {z : Vec m × Points n | ∀ Y : Points n, Configuration Y →
    E' z ≤ E' (z.1,Y)}
  have hR : IsClosed R := by
    simp only [R, Set.ofPred_forall]
    exact isClosed_iInter fun Y => isClosed_iInter fun _ =>
      isClosed_le he (he.comp (continuous_fst.prodMk continuous_const))
  let W := (Prod.snd ⁻¹' interior good : Set (Vec m × Points n)) ∪ Rᶜ
  have hw : IsOpen W := (isOpen_interior.preimage continuous_snd).union hR.isOpen_compl
  have hsub : ({0} : Set (Vec m)) ×ˢ K ⊆ W := by
    rintro ⟨w,Y⟩ ⟨hw,hY⟩
    change w = 0 at hw
    subst w
    apply or_iff_not_imp_left.mpr
    intro hbad hmin
    have cmp : ∀ Z : Points n, Configuration Z → Energy (dot f) Y ≤ Energy (dot f) Z := by
      intro Z hZ
      simpa only [E',nodes_zero] using hmin Z hZ
    have cy := limit_config h203 h204 hn hf hY cmp
    exact hbad (mem_interior_iff_mem_nhds.mpr (inter_mem (ha Y ⟨cy,cmp⟩) (distinct_near cy)))
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton hc hw hsub
  filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with w hw
  have hcont : Continuous (fun Y => E' (w,Y)) := he.comp (continuous_const.prodMk continuous_id)
  obtain ⟨Y,hY,hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  have cmp : (w,Y) ∈ R := fun Z hZ => isMinOn_iff.mp hmin Z hZ.2
  have hm : Y ∈ interior good := (h (show (w,Y) ∈ U ×ˢ V from ⟨hw,hv hY⟩)).resolve_right
    (fun h' => h' cmp)
  have hp := interior_subset hm
  exact ⟨Y,hp.1,⟨hp.2,hY⟩,cmp⟩

end Sphere.Proofs.M506Work
