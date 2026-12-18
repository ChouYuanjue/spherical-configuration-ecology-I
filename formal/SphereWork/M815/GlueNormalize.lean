import SphereWork.M815.M1.Normalize
import SphereWork.M815.GlueLocSeq

/-!
# M815: normalization bridge from shape convergence to the canonical chart

This file turns `LocSeq`-type shape convergence of restricted minimizers into
a canonical sequence `canon (r n)` with `r n → rawP`, together with the
transfer of `RestrictedMin` and `HasType`.  It is the interface between the
limit theorem (`GlueLocSeq`) and the local uniqueness theorem around `rawP`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

lemma glue_restrictedMin_canon_slotPerm_iff (f : ℝ → ℝ) (a b : ℝ)
    (σ : Equiv.Perm (Fin 3)) (r : V6) :
    RestrictedMin f a b (canon (slotPerm σ r)) ↔ RestrictedMin f a b (canon r) := by
  have hfun : canon (slotPerm σ r) = fun i => canon r (pairPerm7 σ i) :=
    funext (canon_slotPerm σ r)
  rw [hfun]
  exact glue_restrictedMin_perm_iff f a b (canon r) (pairPerm7 σ)

lemma glue_hasType_canon_slotPerm_iff (σ : Equiv.Perm (Fin 3)) (r : V6)
    (G : Set (E → E)) (L : List ℕ) :
    HasType (canon (slotPerm σ r)) G L ↔ HasType (canon r) G L := by
  have hfun : canon (slotPerm σ r) = fun i => canon r (pairPerm7 σ i) :=
    funext (canon_slotPerm σ r)
  rw [hfun]
  exact (glue_hasType_perm_iff (canon r) (pairPerm7 σ) G L).symm

/-- Extract a subsequence of a shape-convergent restricted-minimizer sequence
which is canonical near `rawP`. -/
lemma glue_exists_canon_subseq_of_shape {f : ℝ → ℝ} {a b : ℕ → ℝ}
    {X : ℕ → Points 7}
    (hR : ∀ n, RestrictedMin f (a n) (b n) (X n))
    (hshape : Tendsto (fun n => dist (shape (X n)) (shape Pcfg)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → V6),
      StrictMono φ ∧
      (∀ n, RestrictedMin f (a (φ n)) (b (φ n)) (canon (r n))) ∧
      (∀ n, HasType (X (φ n)) C2v [1, 2, 4] ↔ HasType (canon (r n)) C2v [1, 2, 4]) ∧
      Tendsto r atTop (𝓝 rawP) := by
  classical
  -- canonical representative for each n
  have hnorm : ∀ n, ∃ (Q : O) (σ : Equiv.Perm (Fin 7)) (r : V6),
      ∀ i, Q (X n (σ i)) = canon r i := fun n =>
    mirror_normalize (hR n).1 (hR n).2.1
  choose Q σ r hQs using hnorm
  have hcfg : ∀ n, Configuration (canon (r n)) := by
    intro n
    have hEq : (fun i => Q n (X n (σ n i))) = canon (r n) := funext (hQs n)
    rw [← hEq]
    exact (glue_configuration_orth_iff (fun i => X n (σ n i)) (Q n)).mpr
      ((glue_configuration_perm_iff (X n) (σ n)).mpr (hR n).1)
  have hRc : ∀ n, RestrictedMin f (a n) (b n) (canon (r n)) := by
    intro n
    have hEq : (fun i => Q n (X n (σ n i))) = canon (r n) := funext (hQs n)
    rw [← hEq]
    exact (glue_restrictedMin_orth_iff f (a n) (b n)
      (fun i => X n (σ n i)) (Q n)).mpr
      ((glue_restrictedMin_perm_iff f (a n) (b n) (X n) (σ n)).mpr (hR n))
  have htype : ∀ n, HasType (X n) C2v [1, 2, 4] ↔
      HasType (canon (r n)) C2v [1, 2, 4] := by
    intro n
    have hEq : (fun i => Q n (X n (σ n i))) = canon (r n) := funext (hQs n)
    calc HasType (X n) C2v [1, 2, 4]
        ↔ HasType (fun i => X n (σ n i)) C2v [1, 2, 4] :=
          glue_hasType_perm_iff (X n) (σ n) C2v [1, 2, 4]
      _ ↔ HasType (fun i => Q n (X n (σ n i))) C2v [1, 2, 4] :=
          glue_hasType_orth_iff (fun i => X n (σ n i)) (Q n) C2v [1, 2, 4]
      _ ↔ HasType (canon (r n)) C2v [1, 2, 4] := by rw [hEq]
  -- boundedness of `r n`
  have hbound : ∀ n, PairBound (r n) := fun n => pairBound_of_canon_config (hcfg n)
  have hmemK : ∀ n, r n ∈ Set.univ.pi (fun _ : Fin 6 => Set.Icc (-1 : ℝ) 1) := by
    intro n i _
    exact abs_le.mp (pairBound_abs_le_one (hbound n) i)
  obtain ⟨r0, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi (fun _ : Fin 6 => isCompact_Icc)).tendsto_subseq (x := r) hmemK
  -- shape limit of the canonical subsequence
  have hlimcanon : Tendsto (fun n => canon (r (φ n))) atTop (𝓝 (canon r0)) :=
    canon_tendsto hlim
  have hdist_r0 : Tendsto (fun n => dist (shape (canon (r (φ n)))) (shape (canon r0)))
      atTop (𝓝 0) := by
    have := tendsto_iff_dist_tendsto_zero.mp (glue_shape_tendsto hlimcanon)
    exact this
  have hdist_P : Tendsto (fun n => dist (shape (canon (r (φ n)))) (shape Pcfg))
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => dist (shape (X (φ n))) (shape Pcfg)) atTop (𝓝 0) := by
      have := hshape.comp hφ.tendsto_atTop
      simpa [Function.comp_def] using this
    refine h3.congr' ?_
    filter_upwards with n
    have hsh : shape (canon (r (φ n))) = shape (X (φ n)) := by
      apply (shape_eq_iff (canon (r (φ n))) (X (φ n))).mpr
      refine ⟨Q (φ n), σ (φ n), fun i => ?_⟩
      exact (hQs (φ n) i).symm
    rw [hsh]
  have hs0 : shape (canon r0) = shape Pcfg := by
    have hle : Tendsto (fun n : ℕ => dist (shape (canon r0)) (shape Pcfg)) atTop (𝓝 (0 : ℝ)) := by
      have hsum : Tendsto (fun n => dist (shape (canon r0)) (shape (canon (r (φ n)))) +
          dist (shape (canon (r (φ n)))) (shape Pcfg)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => dist (shape (canon r0)) (shape (canon (r (φ n)))))
            atTop (𝓝 0) := by
          simpa [dist_comm] using hdist_r0
        simpa using h1.add hdist_P
      exact squeeze_zero (fun n => dist_nonneg)
        (fun n => dist_triangle _ _ _) hsum
    have hv : dist (shape (canon r0)) (shape Pcfg) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := dist (shape (canon r0)) (shape Pcfg))) hle
    exact dist_eq_zero.mp hv
  have hshape_canon : Tendsto (fun n => dist (shape (canon (r (φ n)))) (shape Pcfg))
      atTop (𝓝 0) := by
    simpa [hs0] using hdist_r0
  have hcfg0 : Configuration (canon r0) := canon_config_of_shape_Pcfg hs0
  obtain ⟨tau3, htau3⟩ := canon_shape_Pcfg_slot_perm hcfg0 hs0
  -- reorder the slots by `tau3⁻¹`
  refine ⟨φ, fun n => slotPerm tau3.symm (r (φ n)), hφ, ?_, ?_, ?_⟩
  · intro n
    exact (glue_restrictedMin_canon_slotPerm_iff f (a (φ n)) (b (φ n)) tau3.symm
      (r (φ n))).mpr (hRc (φ n))
  · intro n
    exact (htype (φ n)).trans
      (glue_hasType_canon_slotPerm_iff tau3.symm (r (φ n)) C2v [1, 2, 4]).symm
  · have hc : Continuous (slotPerm tau3.symm) := by
      have : slotPerm tau3.symm = fun r k => r (slotEquiv tau3.symm k) := rfl
      rw [this]
      fun_prop
    have hlim' : Tendsto (fun n => r (φ n)) atTop (𝓝 (slotPerm tau3 rawP)) := by
      simpa [htau3, Function.comp_def] using hlim
    have hcont := hc.continuousAt.tendsto.comp hlim'
    simpa [Function.comp_def, slotPerm_symm_slotPerm] using hcont

/-- If, for a fixed `f`, canonical restricted-minimizer sequences converging to
`rawP` eventually have type `C2v [1,2,4]`, then all shape-convergent restricted
minimizer sequences for `f` do. -/
lemma glue_localTypeSeq_of_canon_fixed (f : ℝ → ℝ)
    (hcanon : ∀ (a b : ℕ → ℝ) (r : ℕ → V6),
      Tendsto a atTop atTop → Tendsto b atTop atTop →
      (∀ n, RestrictedMin f (a n) (b n) (canon (r n))) →
      Tendsto r atTop (𝓝 rawP) →
      ∀ᶠ n in atTop, HasType (canon (r n)) C2v [1, 2, 4]) :
    LocalTypeSeq f := by
  intro a b X ha hb hR hshape
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, ¬ HasType (X n) C2v [1, 2, 4] := by
    rw [Filter.not_eventually] at hcon
    exact hcon
  obtain ⟨ns, hns, hnsH⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have ha' : Tendsto (fun n => a (ns n)) atTop atTop := ha.comp hns
  have hb' : Tendsto (fun n => b (ns n)) atTop atTop := hb.comp hns
  have hR' : ∀ n, RestrictedMin f (a (ns n)) (b (ns n)) (X (ns n)) := fun n => hR (ns n)
  have hshape' : Tendsto (fun n => dist (shape (X (ns n))) (shape Pcfg)) atTop (𝓝 0) := by
    have := hshape.comp hns
    simpa [Function.comp_def] using this
  obtain ⟨φ, r, hφ, hRc, htype, hr⟩ := glue_exists_canon_subseq_of_shape hR' hshape'
  have ha'' : Tendsto (fun n => a (ns (φ n))) atTop atTop := ha'.comp hφ.tendsto_atTop
  have hb'' : Tendsto (fun n => b (ns (φ n))) atTop atTop := hb'.comp hφ.tendsto_atTop
  have hev := hcanon (fun n => a (ns (φ n))) (fun n => b (ns (φ n))) r
    ha'' hb'' hRc hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hbad : ¬ HasType (canon (r N)) C2v [1, 2, 4] := by
    intro hgood
    exact hnsH (φ N) ((htype N).mpr hgood)
  exact hbad (hN N le_rfl)

end Sphere.Work.M815
