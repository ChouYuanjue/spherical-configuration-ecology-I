import SphereWork.M866.Lower

noncomputable section
namespace Sphere.Proofs.M866Work
open Filter Metric Set MeasureTheory Module
open scoped Topology NNReal ENNReal

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Append a projection onto the derivative kernel. Its restriction to
the zero level has a Lipschitz inverse locally, with no constant-rank
assumption away from the level. -/
theorem level_local {F : V → W} {s : Set V} (hz : ∀ y ∈ s, F y = 0)
    {x : V} (hf : ContDiffAt ℝ 1 F x) :
    ∃ U ∈ 𝓝[s] x, dimH U ≤ (finrank ℝ (fderiv ℝ F x).ker : ℝ≥0∞) := by
  let D := fderiv ℝ F x
  let K := D.ker
  obtain ⟨A,ha⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let L := A.toContinuousLinearMap
  let G (v : V) := (F v,L v)
  have hg : ContDiffAt ℝ 1 G x := hf.prodMk L.contDiff.contDiffAt
  have hi : Function.Injective (fderiv ℝ G x) := by
    have d : fderiv ℝ G x = D.prod L :=
      ((hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk L.hasFDerivAt).fderiv
    rw [d]
    have hinj : (D.prod L).toLinearMap.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      have h1 : D v = 0 := congrArg Prod.fst hv
      have h2 : L v = 0 := congrArg Prod.snd hv
      let u : K := ⟨v,LinearMap.mem_ker.mpr h1⟩
      have e : L v = u := DFunLike.congr_fun ha u
      exact congrArg Subtype.val (e.symm.trans h2)
    exact LinearMap.ker_eq_bot.mp hinj
  obtain ⟨d,hd,C,hC⟩ := lower hg hi
  let U := ball x d ∩ s
  refine ⟨U,by rw [show U = s ∩ ball x d from inter_comm _ _]; exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hd),?_⟩
  have hL : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ C * dist (L a) (L b) := by
    intro a ha b hb
    have h := hC a ha.1 b hb.1
    simpa only [G,Prod.dist_eq,hz a ha.2,hz b hb.2,dist_self,max_eq_right dist_nonneg] using h
  exact (dimension_bound hL).trans_eq (Real.dimH_univ_eq_finrank K)

theorem level_bound {F : V → W} {s : Set V} {r : ℕ} (hf : ContDiff ℝ 1 F)
    (hz : ∀ y ∈ s, F y = 0) (hr : ∀ x ∈ s, finrank ℝ (fderiv ℝ F x).ker ≤ r) :
    dimH s ≤ (r : ℝ≥0∞) := by
  have localBound (x : V) (hx : x ∈ s) : ∃ U ∈ 𝓝[s] x, dimH U ≤ (r : ℝ≥0∞) := by
    obtain ⟨U,hu,h⟩ := level_local hz (hf.contDiffAt (x := x))
    exact ⟨U,hu,h.trans (by exact_mod_cast hr x hx)⟩
  choose! U hU hd using localBound
  obtain ⟨t,ht,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  apply (dimH_mono hs).trans
  rw [dimH_bUnion hc]
  exact iSup₂_le fun x hx => hd x (ht hx)

end Sphere.Proofs.M866Work
