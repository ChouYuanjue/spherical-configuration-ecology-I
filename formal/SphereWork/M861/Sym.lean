import SphereTasks.Part8C
import Mathlib

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Sphere
open Sphere.Tasks

namespace SphereWork.M861

lemma exists_isometry_of_gram_perm {X : Points 7} (hspan : FullRank X)
    (σ : Equiv.Perm (Fin 7))
    (hG : ∀ i j : Fin 7, ⟪X i, X j⟫ = ⟪X (σ i), X (σ j)⟫) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ i : Fin 7, Q (X i) = X (σ i) := by
  classical
  let s : Set E := Set.range X
  obtain ⟨f, hf_mem, hf_span, hf_li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  let ι := Fin (Module.finrank ℝ (Submodule.span ℝ s))
  have hf_span_top : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [hf_span]
    exact le_of_eq hspan.symm
  let B : Module.Basis ι ℝ E := Module.Basis.mk hf_li hf_span_top
  have hmem : ∀ i : ι, ∃ j : Fin 7, X j = f i := by
    intro i
    simpa [s] using hf_mem i
  choose k hk using hmem
  have hB : ∀ i : ι, B i = X (k i) := by
    intro i
    change (Module.Basis.mk hf_li hf_span_top) i = X (k i)
    rw [Module.Basis.mk_apply]
    exact (hk i).symm
  let Qlin : E →ₗ[ℝ] E := B.constr ℝ (fun i => X (σ (k i)))
  have hQB : ∀ i : ι, Qlin (B i) = X (σ (k i)) := by
    intro i
    change (B.constr ℝ (fun i => X (σ (k i)))) (B i) = X (σ (k i))
    rw [Module.Basis.constr_basis]
  have hinnerB : ∀ i j : ι, ⟪Qlin (B i), Qlin (B j)⟫ = ⟪B i, B j⟫ := by
    intro i j
    rw [hQB i, hQB j, hB i, hB j]
    exact (hG (k i) (k j)).symm
  have hinner : ∀ x y : E, ⟪Qlin x, Qlin y⟫ = ⟪x, y⟫ := by
    intro x y
    calc
      ⟪Qlin x, Qlin y⟫ = ⟪Qlin (∑ i, B.repr x i • B i), Qlin (∑ j, B.repr y j • B j)⟫ := by
        rw [B.sum_repr x, B.sum_repr y]
      _ = ⟪x, y⟫ := by
        have hR : ⟪x, y⟫ = ⟪∑ i, B.repr x i • B i, ∑ j, B.repr y j • B j⟫ := by
          rw [B.sum_repr x, B.sum_repr y]
        rw [hR]
        simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right, hinnerB, smul_eq_mul]
  have hinj : Function.Injective Qlin := by
    intro x y hxy
    have hz : Qlin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : ⟪Qlin (x - y), Qlin (x - y)⟫ = 0 := by rw [hz, inner_zero_left]
    rw [hinner (x - y) (x - y), inner_self_eq_zero] at h0
    exact sub_eq_zero.mp h0
  have hsurj : Function.Surjective Qlin := LinearMap.injective_iff_surjective.mp hinj
  have hbasis_orth : ∀ y : E, (∀ b : ι, ⟪y, B b⟫ = 0) → y = 0 := by
    intro y hy
    have h0 : ⟪y, y⟫ = 0 := by
      have hy' : ⟪y, y⟫ = ⟪y, ∑ b, B.repr y b • B b⟫ := by rw [B.sum_repr y]
      rw [hy', inner_sum]
      simp [real_inner_smul_right, hy]
    exact inner_self_eq_zero.mp h0
  have hQ : ∀ i : Fin 7, Qlin (X i) = X (σ i) := by
    intro i
    let z : E := Qlin (X i) - X (σ i)
    obtain ⟨y, hy⟩ := hsurj z
    have hy0 : y = 0 := by
      apply hbasis_orth
      intro b
      have hz0 : ⟪z, Qlin (B b)⟫ = 0 := by
        dsimp [z]
        rw [inner_sub_left]
        have h1 : ⟪Qlin (X i), Qlin (B b)⟫ = ⟪X i, B b⟫ := hinner (X i) (B b)
        have h2 : ⟪X (σ i), Qlin (B b)⟫ = ⟪X i, B b⟫ := by
          rw [hQB b, hB b]
          exact (hG i (k b)).symm
        rw [h1, h2, sub_self]
      have hz' : Qlin y = z := hy
      rw [← hz', hinner y (B b)] at hz0
      exact hz0
    have hz : z = 0 := by
      rw [← hy, hy0, map_zero]
    exact sub_eq_zero.mp hz
  have hbij : Function.Bijective Qlin := ⟨hinj, hsurj⟩
  let Qeq : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective Qlin hbij
  have hnorm : ∀ x : E, ‖Qlin x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map Qlin).mpr hinner
  let Q : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.mk Qeq (fun x => by
    dsimp [Qeq]
    exact hnorm x)
  refine ⟨Q, ?_⟩
  intro i
  change Qeq (X i) = X (σ i)
  dsimp [Qeq]
  exact hQ i

end SphereWork.M861
