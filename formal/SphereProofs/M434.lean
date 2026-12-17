import SphereWork.M434.Gap
import SphereWork.M434.Symmetry
namespace Sphere.Proofs
open Sphere.Tasks Sphere.M434Geometry MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
-- Finite-sum/integral interchange adapted from the repo's M415.lean.
private lemma energy_integral {μ : Measure ℝ} (hμ : PosMeasure μ)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t : ℝ, t < 1 → f t = c + Laplace μ t)
    {X : Points 7} (hx : Configuration X) :
    Integrable (fun s => Energy (dot (expPot s)) X) μ ∧
    Energy (dot f) X = (∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c) +
      ∫ s, Energy (dot (expPot s)) X ∂μ := by
  have lt (i j : Fin 7) (hij : i < j) : ⟪X i,X j⟫ < 1 := by
    have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr (hx.1.ne hij.ne))
    rw [norm_sub_sq_real,hx.2 i,hx.2 j] at hp
    linarith
  have edge (i j : Fin 7) (h : j ∈ Finset.univ.filter (fun j => i < j)) :
      Integrable (fun s => expPot s ⟪X i,X j⟫) μ :=
    hμ.2.2 _ (lt i j (Finset.mem_filter.mp h).2)
  have row (i : Fin 7) : Integrable (fun s =>
      ∑ j ∈ Finset.univ.filter (fun j => i < j), expPot s ⟪X i,X j⟫) μ :=
    integrable_finsetSum _ (edge i)
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  unfold Energy dot
  rw [integral_finsetSum _ (fun i _ => row i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (edge i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j h => hf _ (lt i j (Finset.mem_filter.mp h).2)


theorem verifiedM434 (hM433 : M433) (hM407 : M407) (hM201 : M201) : M434 := by
  refine ⟨bipyramid_configuration,M434Symmetry.type bipyramid_configuration,?_⟩
  intro X hx hc f hf
  by_cases he : shape X=shape bipyramid
  · have h := (energy_of_shape_eq f X bipyramid he).symm
    exact ⟨h.le,fun _ => he,fun _ => h⟩
  · obtain ⟨μ,c,hμ,hf'⟩ := (hM201 f).mp hf
    obtain ⟨ix,ex⟩ := energy_integral hμ hf' hx
    obtain ⟨ib,eb⟩ := energy_integral hμ hf' bipyramid_configuration
    let D := fun s => Energy (dot (expPot s)) X - Energy (dot (expPot s)) bipyramid
    have hs : ∀ᵐ s ∂μ, 0<s := by
      rw [ae_iff];simp only [not_lt];exact hμ.2.1
    have hp : ∀ᵐ s ∂μ, 0<D s := hs.mono fun s hs' => by
      have h := M434Gap.fixed hx hc hM433 hM407 hs'
      exact sub_pos.mpr (lt_of_le_of_ne h.1 (fun z => he (h.2 z)))
    have hn : 0 ≤ᵐ[μ] D := hp.mono fun _ h => h.le
    have hpos : 0 < ∫ s,D s ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
      intro eq
      have hz := (integral_eq_zero_iff_of_nonneg_ae hn (ix.sub ib)).mp eq.symm
      have := ae_neBot.mpr hμ.1
      obtain ⟨s,h₁,h₂⟩ := (hp.and hz).exists
      exact h₁.ne' h₂
    unfold D at hpos
    rw [integral_sub ix ib] at hpos
    have h : Energy (dot f) bipyramid < Energy (dot f) X := by linarith
    exact ⟨h.le,fun eq => (h.ne eq).elim,fun z => (he z).elim⟩
end
end Sphere.Proofs
