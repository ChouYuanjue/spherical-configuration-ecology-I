import SphereWork.M864.RankBounds

/-! Final linear-algebra step of the `outerRank = 6` exclusion: three columns
which are pointwise pairwise orthogonal and whose values all lie in a fixed
line have total rank at most one. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- A subspace of `Fin 3 → ℝ` in which every vector has at most one nonzero
coordinate has dimension at most one. -/
lemma finrank_le_one_of_coord_mul_zero (W : Submodule ℝ (Fin 3 → ℝ))
    (hW : ∀ w ∈ W, ∀ i j : Fin 3, i ≠ j → w i * w j = 0) :
    Module.finrank ℝ W ≤ 1 := by
  classical
  by_cases hbot : W = ⊥
  · rw [hbot]
    simp
  · obtain ⟨w, hwW, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hwcoord : ∃ k : Fin 3, w k ≠ 0 := by
      by_contra h
      push_neg at h
      exact hwne (funext h)
    obtain ⟨k, hk⟩ := hwcoord
    have hspan : W = Submodule.span ℝ ({w} : Set (Fin 3 → ℝ)) := by
      apply le_antisymm
      · intro y hy
        rw [Submodule.mem_span_singleton]
        let c : ℝ := y k / w k
        have hdiff_mem : y - c • w ∈ W := W.sub_mem hy (W.smul_mem c hwW)
        have hdiff_k : (y - c • w) k = 0 := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
          field_simp [hk]
          ring
        have hdiff_zero : y - c • w = 0 := by
          by_contra hne
          have hcoord : ∃ l : Fin 3, l ≠ k ∧ (y - c • w) l ≠ 0 := by
            by_contra h
            push_neg at h
            apply hne
            funext i
            by_cases hik : i = k
            · subst hik; exact hdiff_k
            · exact h i hik
          obtain ⟨l, hlk, hl⟩ := hcoord
          let z := y - c • w
          have hzk : z k = 0 := hdiff_k
          by_cases hsum : w l + z l = 0
          · have hwl : w l ≠ 0 := by
              intro hwl0
              exact hl (by simp [z, hwl0] at hsum ⊢; linarith)
            have hy2 : w - z ∈ W := W.sub_mem hwW hdiff_mem
            have hprod := hW (w - z) hy2 k l hlk.symm
            have hk0 : (w - z) k = w k := by simp [hzk]
            have hl0 : (w - z) l = w l - z l := rfl
            have hlne : (w - z) l ≠ 0 := by
              rw [hl0]
              have : z l = -w l := by linarith
              rw [this]
              intro h
              exact hwl (by linarith)
            rw [hk0] at hprod
            exact mul_ne_zero hk hlne hprod
          · have hy2 : w + z ∈ W := W.add_mem hwW hdiff_mem
            have hprod := hW (w + z) hy2 k l hlk.symm
            have hk0 : (w + z) k = w k := by simp [hzk]
            have hl0 : (w + z) l = w l + z l := rfl
            rw [hk0] at hprod
            exact mul_ne_zero hk hsum hprod
        exact ⟨c, (sub_eq_zero.mp hdiff_zero).symm⟩
      · rw [Submodule.span_le]
        rintro y hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact hwW
    rw [hspan, finrank_span_singleton hwne]

/-- Three pointwise orthogonal columns with values in one fixed line span a
space of dimension at most one. -/
lemma finrank_colMap_le_one_of_common_line {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (hline : ∃ v0 : E, ∀ i u, ∃ c : ℝ, l i u = c • v0) :
    Module.finrank ℝ (colMap l).range ≤ 1 := by
  obtain ⟨v0, hv0⟩ := hline
  by_cases hvz : v0 = 0
  · have hall : ∀ i u, l i u = 0 := by
      intro i u
      obtain ⟨c, hc⟩ := hv0 i u
      rw [hc, hvz, smul_zero]
    have hbot : (colMap l).range = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨u, rfl⟩ := hy
      rw [Submodule.mem_bot]
      funext i
      exact hall i u
    rw [hbot]
    simp
  · have hpos : 0 < ⟪v0, v0⟫ := by
      rw [real_inner_self_eq_norm_sq]
      have : ‖v0‖ ≠ 0 := norm_ne_zero_iff.mpr hvz
      positivity
    let c : Fin 3 → U →ₗ[ℝ] ℝ := fun i =>
      { toFun := fun u => ⟪l i u, v0⟫ / ⟪v0, v0⟫
        map_add' := by
          intro u z
          rw [map_add, inner_add_left, add_div]
        map_smul' := by
          intro r u
          rw [map_smul, real_inner_smul_left]
          simp only [RingHom.id_apply]
          ring }
    have hlceq : ∀ i u, l i u = c i u • v0 := by
      intro i u
      obtain ⟨d, hd⟩ := hv0 i u
      rw [hd]
      congr 1
      simp only [c, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hd, real_inner_smul_left]
      field_simp [ne_of_gt hpos]
    have hcprod : ∀ i j : Fin 3, i ≠ j → ∀ u, c i u * c j u = 0 := by
      intro i j hij u
      have h := horth i j hij u
      rw [hlceq i u, hlceq j u, inner_smul_left, inner_smul_right] at h
      simp only [conj_trivial] at h
      have h' : (c i u * c j u) * ⟪v0, v0⟫ = 0 := by
        rw [show c i u * c j u * ⟪v0, v0⟫ = c i u * (c j u * ⟪v0, v0⟫) by ring]
        rw [show c i u * (c j u * ⟪v0, v0⟫) = c i u * c j u * ⟪v0, v0⟫ by ring]
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_right (ne_of_gt hpos)
    let C : U →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun u => fun i => c i u
        map_add' := by
          intro u z
          funext i
          exact map_add (c i) u z
        map_smul' := by
          intro r u
          funext i
          exact map_smul (c i) r u }
    have hW : ∀ w ∈ C.range, ∀ i j : Fin 3, i ≠ j → w i * w j = 0 := by
      rintro w ⟨u, rfl⟩ i j hij
      exact hcprod i j hij u
    have hWle : Module.finrank ℝ C.range ≤ 1 :=
      finrank_le_one_of_coord_mul_zero C.range hW
    let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → E) :=
      { toFun := fun w => fun i => w i • v0
        map_add' := by
          intro w z
          funext i
          simp [add_smul]
        map_smul' := by
          intro r w
          funext i
          simp [mul_smul] }
    have hcol : colMap l = T.comp C := by
      apply LinearMap.ext
      intro u
      funext i
      simp [colMap, T, C, hlceq i u]
    rw [hcol, LinearMap.range_comp]
    calc Module.finrank ℝ (Submodule.map T C.range)
        ≤ Module.finrank ℝ C.range := Submodule.finrank_map_le T C.range
      _ ≤ 1 := hWle

end Sphere.Proofs.M864Work
