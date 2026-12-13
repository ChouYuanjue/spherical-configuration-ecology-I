import SphereTasks.Part1A

namespace Sphere.Proofs
open Sphere.Tasks

namespace M102Work

private lemma preserves_of_range_eq {n : ℕ} {X Y : Points n}
    (h : Set.range X = Set.range Y) : FullGroup X = FullGroup Y := by
  ext g
  simp [FullGroup, Preserves, h]

private lemma range_eq_image_of_perm {n : ℕ} (X Y : Points n) (Q : O)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, X i = Q (Y (σ i))) :
    Set.range X = Q '' Set.range Y := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Y (σ i), ⟨σ i, rfl⟩, (h i).symm⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨σ.symm j, by rw [h (σ.symm j), σ.apply_symm_apply]⟩

private lemma orbit_image_eq {n : ℕ} (X Y : Points n) (Q : O)
    (hrange : Set.range X = Q '' Set.range Y) (y : E) :
    orbit (FullGroup X) (Q y) = Q '' orbit (FullGroup Y) y := by
  ext z
  constructor
  · rintro ⟨g, ⟨⟨U, rfl⟩, hpres⟩, rfl⟩
    let V : O := Q.trans (U.trans Q.symm)
    have hVpres : Preserves Y V := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hQu : Q u ∈ Set.range X := by rw [hrange]; exact ⟨u, hu, rfl⟩
        have hUQu : U (Q u) ∈ Set.range X := by
          rw [← hpres]; exact ⟨Q u, hQu, rfl⟩
        rw [hrange] at hUQu
        obtain ⟨v, hv, hQv⟩ := hUQu
        have : V u = v := by
          change Q.symm (U (Q u)) = v
          rw [← hQv, Q.symm_apply_apply]
        rwa [this]
      · intro hw
        have hQw : Q w ∈ Set.range X := by rw [hrange]; exact ⟨w, hw, rfl⟩
        rw [← hpres, hrange] at hQw
        obtain ⟨x, ⟨u, hu, rfl⟩, hUx⟩ := hQw
        refine ⟨u, hu, ?_⟩
        change Q.symm (U (Q u)) = w
        rw [hUx, Q.symm_apply_apply]
    refine ⟨V y, ⟨V, ⟨⟨V, rfl⟩, hVpres⟩, rfl⟩, ?_⟩
    change Q (Q.symm (U (Q y))) = U (Q y)
    exact Q.apply_symm_apply (U (Q y))
  · rintro ⟨w, ⟨g, ⟨⟨V, rfl⟩, hpres⟩, rfl⟩, rfl⟩
    let U : O := Q.symm.trans (V.trans Q)
    have hUpres : Preserves X U := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [hrange] at ha ⊢
        obtain ⟨u, hu, rfl⟩ := ha
        refine ⟨V u, ?_, ?_⟩
        · rw [← hpres]; exact ⟨u, hu, rfl⟩
        · simp [U]
      · intro hx
        rw [hrange] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [← hpres] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        refine ⟨Q u, ?_, ?_⟩
        · rw [hrange]; exact ⟨u, hu, rfl⟩
        · simp [U]
    refine ⟨U, ⟨⟨U, rfl⟩, hUpres⟩, ?_⟩
    simp [U]

private lemma hasType_of_shape_eq {n : ℕ} (X Y : Points n) (hxy : shape X = shape Y)
    (G : Set (E → E)) (L : List ℕ) (h : HasType X G L) : HasType Y G L := by
  obtain ⟨Q, σ, hperm⟩ := (Sphere.shape_eq_iff X Y).mp hxy
  have hrange : Set.range X = Q '' Set.range Y := range_eq_image_of_perm X Y Q σ hperm
  obtain ⟨⟨R, hR⟩, ⟨p, hp1, hp2⟩⟩ := h
  constructor
  · refine ⟨Q.trans R, ?_⟩
    rw [← hR]
    symm
    apply preserves_of_range_eq
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨σ i, ?_⟩
      change R (Q (Y (σ i))) = R (X i)
      rw [← hperm i]
    · rintro ⟨i, rfl⟩
      refine ⟨σ.symm i, ?_⟩
      change R (X (σ.symm i)) = R (Q (Y i))
      rw [hperm (σ.symm i), σ.apply_symm_apply]
  · refine ⟨fun i => Q.symm (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hmem, hcard⟩ := hp1 i
      constructor
      · rw [hrange] at hmem
        obtain ⟨y, hy, hyq⟩ := hmem
        simpa [← hyq] using hy
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        rw [← hcard, horb, Set.ncard_image_of_injective _ Q.injective]
    · intro y hy
      have hQy : Q y ∈ Set.range X := by rw [hrange]; exact ⟨y, hy, rfl⟩
      obtain ⟨i, hi, huniq⟩ := hp2 (Q y) hQy
      refine ⟨i, ?_, ?_⟩
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        have hQmem : Q y ∈ Q '' orbit (FullGroup Y) (Q.symm (p i)) := horb ▸ hi
        exact (Q.injective.mem_set_image).mp hQmem
      · intro j hj
        have horb : orbit (FullGroup X) (p j) = Q '' orbit (FullGroup Y) (Q.symm (p j)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p j))
        apply huniq j
        rw [horb]
        exact ⟨y, hj, rfl⟩

end M102Work
open M102Work

theorem verifiedM102 : M102 := by
  constructor
  · intro n X Y hxy G L
    exact ⟨hasType_of_shape_eq X Y hxy G L, hasType_of_shape_eq Y X hxy.symm G L⟩
  · intro n X hfull A B hAB
    have hle : (⊤ : Submodule ℝ E) ≤ LinearMap.eqLocus A.toLinearMap B.toLinearMap := by
      rw [← hfull, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hAB i
    exact LinearIsometryEquiv.ext fun x => hle trivial

end Sphere.Proofs
