/- Adapted from SphereWork/M538/Orbit.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #820, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Shared lemmas refer to the local ring geometry. -/
import SphereWork.M549.Axis

/-!
# M538：由映射表得到轨道分拆

若 `G` 恰由有限个映射组成，且每个映射在 `X` 上由下标置换实现，则 `X i` 的轨道是
下标像集在 `X` 下的像；轨道大小与分拆都化为有限下标的判定。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

theorem invPerm_apply (f : Fin 8 → Fin 8) (hf : ∀ i, f (f i) = i) (i : Fin 8) :
    invPerm f hf i = f i := rfl

theorem orbit_table {X : Points 8} {m : ℕ} {G : Set (E → E)} (gs : Fin m → E → E)
    (ps : Fin m → Fin 8 → Fin 8) (hG : ∀ g, g ∈ G ↔ ∃ k, g = gs k)
    (hact : ∀ k i, gs k (X i) = X (ps k i)) (i : Fin 8) :
    orbit G (X i) = X '' ↑(Finset.univ.image (fun k => ps k i)) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl⟩ := (hG g).mp hg
    exact ⟨ps k i, by simp, (hact k i).symm⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hj
    obtain ⟨k, rfl⟩ := hj
    exact ⟨gs k, (hG _).mpr ⟨k, rfl⟩, hact k i⟩

theorem orbitSizes_of_table {X : Points 8} (hX : Function.Injective X) {m : ℕ}
    {G : Set (E → E)} (gs : Fin m → E → E) (ps : Fin m → Fin 8 → Fin 8)
    (hG : ∀ g, g ∈ G ↔ ∃ k, g = gs k) (hact : ∀ k i, gs k (X i) = X (ps k i))
    (sizes : List ℕ) (rep : Fin sizes.length → Fin 8)
    (hsize : ∀ t, (Finset.univ.image (fun k => ps k (rep t))).card = sizes.get t)
    (hpart : ∀ x : Fin 8,
      (Finset.univ.filter (fun t => x ∈ Finset.univ.image (fun k => ps k (rep t)))).card = 1) :
    OrbitSizes X G sizes := by
  have hmem (x : Fin 8) (t : Fin sizes.length) :
      X x ∈ orbit G (X (rep t)) ↔ x ∈ Finset.univ.image (fun k => ps k (rep t)) := by
    rw [orbit_table gs ps hG hact, Set.mem_image]
    constructor
    · rintro ⟨j, hj, e⟩; rw [← hX e]; exact hj
    · intro hx; exact ⟨x, hx, rfl⟩
  refine ⟨fun t => X (rep t), fun t => ⟨⟨rep t, rfl⟩, ?_⟩, ?_⟩
  · rw [orbit_table gs ps hG hact, Set.ncard_image_of_injective _ hX, Set.ncard_coe_finset]
    exact hsize t
  · rintro x ⟨k, rfl⟩
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hpart k)
    have hmt : t ∈ Finset.univ.filter
        (fun t => k ∈ Finset.univ.image (fun j => ps j (rep t))) := by rw [ht]; simp
    refine ⟨t, (hmem k t).mpr (Finset.mem_filter.mp hmt).2, fun t' ht' => ?_⟩
    have : t' ∈ Finset.univ.filter
        (fun t => k ∈ Finset.univ.image (fun j => ps j (rep t))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem k t').mp ht'⟩
    rw [ht] at this
    simpa using this

/-- 保持点集的变换的复合。 -/
theorem preserves_comp {X : Points 8} {f g : E → E} (hf : Preserves X f) (hg : Preserves X g) :
    Preserves X (f ∘ g) := by
  unfold Preserves at *
  rw [Set.image_comp, hg, hf]

end Sphere.Proofs.M549Work
