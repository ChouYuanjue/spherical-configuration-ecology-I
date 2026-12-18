/- Adapted from SphereWork/M538/GroupBase.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #820, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Shared lemmas refer to the local ring geometry. -/
import SphereWork.M549.Sym

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

theorem preserves_of_perm {X : Points 8} (g : E → E) (π : Equiv.Perm (Fin 8))
    (hg : ∀ i, g (X i) = X (π i)) : Preserves X g := by
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨π i, (hg i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X (π.symm i), ⟨π.symm i, rfl⟩, by rw [hg, Equiv.apply_symm_apply]⟩

theorem perm_of_preserves {X : Points 8} (hX : Function.Injective X) (U : O)
    (hp : Preserves X U) : ∃ σ : Equiv.Perm (Fin 8), ∀ i, U (X i) = X (σ i) := by
  have hmem (i : Fin 8) : ∃ j, X j = U (X i) := by
    have : U (X i) ∈ Set.range X := by rw [← hp]; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro i j hij
    have : U (X i) = U (X j) := by rw [← hf, ← hf, hij]
    exact hX (U.injective this)
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun i => (hf i).symm⟩

theorem height_map (U : O) (hU : U (xyz 0 0 1) = xyz 0 0 1) (p : E) : (U p) 2 = p 2 := by
  have h := U.inner_map_map p (xyz 0 0 1)
  rw [hU, ip, ip] at h
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at h
  linarith

theorem lin_ext (U : O) (a b c : E) (h1 : U (xyz 1 0 0) = a) (h2 : U (xyz 0 1 0) = b)
    (h3 : U (xyz 0 0 1) = c) (p : E) : U p = p 0 • a + p 1 • b + p 2 • c := by
  have hdec : xyz (p 0) (p 1) (p 2) = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [xyz_eta p, hdec]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]

/-- 竖轴不动、两水平基向量各自变号时的映射。 -/
theorem eq_diag (U : O) (e d : ℝ) (h3 : U (xyz 0 0 1) = xyz 0 0 1)
    (h1 : U (xyz 1 0 0) = xyz e 0 0) (h2 : U (xyz 0 1 0) = xyz 0 d 0) :
    (U : E → E) = diagFun e d := by
  funext p
  rw [lin_ext U _ _ _ h1 h2 h3 p]
  ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

end Sphere.Proofs.M549Work
