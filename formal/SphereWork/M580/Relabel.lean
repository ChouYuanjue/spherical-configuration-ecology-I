import SphereWork.M580.KernelRank

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks Module
open scoped BigOperators RealInnerProductSpace

noncomputable section

def moveVelocity (Q : O) (σ : Equiv.Perm (Fin 8)) : Points 8 ≃ₗ[ℝ] Points 8 where
  toFun v i := Q (v (σ i))
  invFun v i := Q.symm (v (σ.symm i))
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp

@[simp] theorem moveVelocity_apply (Q : O) (σ : Equiv.Perm (Fin 8)) (v : Points 8)
    (i : Fin 8) : moveVelocity Q σ v i = Q (v (σ i)) := rfl

theorem tangent_move {X Y : Points 8} {Q : O} {σ : Equiv.Perm (Fin 8)}
    (hY : ∀ i, Y i = Q (X (σ i))) (v : Points 8) :
    Tangent Y (moveVelocity Q σ v) ↔ Tangent X v := by
  simp only [Tangent,moveVelocity_apply,hY,LinearIsometryEquiv.inner_map_map]
  constructor
  · intro h i
    simpa only [σ.apply_symm_apply] using h (σ.symm i)
  · intro h i
    exact h (σ i)

theorem center_move (Q : O) (σ : Equiv.Perm (Fin 8)) (v : Points 8) :
    Centered (moveVelocity Q σ v) ↔ Centered v := by
  change (∑ i : Fin 8, Q (v (σ i))) = 0 ↔ (∑ i : Fin 8, v i) = 0
  have hmap : (∑ i : Fin 8, Q (v (σ i))) = Q (∑ i : Fin 8, v i) := by
    rw [← map_sum,Equiv.sum_comp σ v]
  rw [hmap]
  constructor
  · intro h
    apply Q.injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

def orderedPair (σ : Equiv.Perm (Fin 8)) (p : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (min (σ p.1) (σ p.2),max (σ p.1) (σ p.2))

theorem ordered_lt (σ : Equiv.Perm (Fin 8)) {p : Fin 8 × Fin 8}
    (h : p.1 < p.2) : (orderedPair σ p).1 < (orderedPair σ p).2 := by
  rcases lt_or_gt_of_ne (fun e => h.ne (σ.injective e)) with hl|hl
  · simpa [orderedPair,min_eq_left hl.le,max_eq_right hl.le] using hl
  · simpa [orderedPair,min_eq_right hl.le,max_eq_left hl.le] using hl

theorem ordered_inverse (σ : Equiv.Perm (Fin 8)) {p : Fin 8 × Fin 8}
    (h : p.1 < p.2) : orderedPair σ.symm (orderedPair σ p) = p := by
  rcases lt_or_gt_of_ne (fun e => h.ne (σ.injective e)) with hl|hl
  · simp [orderedPair,min_eq_left hl.le,max_eq_right hl.le,
      min_eq_left h.le,max_eq_right h.le]
  · simp [orderedPair,min_eq_right hl.le,max_eq_left hl.le,
      min_eq_right h.le,max_eq_left h.le]

theorem ordered_inner {X Y : Points 8} {Q : O} {σ : Equiv.Perm (Fin 8)}
    (hY : ∀ i, Y i = Q (X (σ i))) (p : Fin 8 × Fin 8) :
    ⟪X (orderedPair σ p).1,X (orderedPair σ p).2⟫ = ⟪Y p.1,Y p.2⟫ := by
  by_cases h : σ p.1 ≤ σ p.2
  · simp [orderedPair,min_eq_left h,max_eq_right h,hY,LinearIsometryEquiv.inner_map_map]
  · have hr : σ p.2 ≤ σ p.1 := le_of_lt (lt_of_not_ge h)
    simp only [orderedPair,min_eq_right hr,max_eq_left hr,hY,
      LinearIsometryEquiv.inner_map_map]
    exact real_inner_comm (X (σ p.1)) (X (σ p.2))

def edgeRelabel {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (hY : ∀ i, Y i = Q (X (σ i))) (q : ℝ) : activeAt Y q ≃ activeAt X q where
  toFun p := ⟨orderedPair σ p.val, ordered_lt σ p.property.1,
    (ordered_inner hY p.val).trans p.property.2⟩
  invFun p := by
    have hX (i : Fin 8) : X i = Q.symm (Y (σ.symm i)) := by
      rw [hY,σ.apply_symm_apply,Q.symm_apply_apply]
    exact ⟨orderedPair σ.symm p.val,ordered_lt σ.symm p.property.1,
      (ordered_inner hX p.val).trans p.property.2⟩
  left_inv p := Subtype.ext (ordered_inverse σ p.property.1)
  right_inv p := by
    apply Subtype.ext
    change orderedPair σ (orderedPair σ.symm p.val) = p.val
    simpa only [Equiv.symm_symm] using (ordered_inverse σ.symm p.property.1)

theorem edgeD_flip (X v : Points 8) (i j : Fin 8) : edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  calc
    ⟪v i,X j⟫+⟪X i,v j⟫ = ⟪X j,v i⟫+⟪v j,X i⟫ :=
      congrArg₂ (·+·) (real_inner_comm (X j) (v i)) (real_inner_comm (v j) (X i))
    _ = _ := add_comm _ _

theorem ordered_edgeD {X Y : Points 8} {Q : O} {σ : Equiv.Perm (Fin 8)}
    (hY : ∀ i, Y i = Q (X (σ i))) (v : Points 8) (p : Fin 8 × Fin 8) :
    edgeD Y (moveVelocity Q σ v) p.1 p.2 =
      edgeD X v (orderedPair σ p).1 (orderedPair σ p).2 := by
  have he : edgeD Y (moveVelocity Q σ v) p.1 p.2 = edgeD X v (σ p.1) (σ p.2) := by
    simp only [edgeD,hY,moveVelocity_apply,LinearIsometryEquiv.inner_map_map]
  rw [he]
  by_cases h : σ p.1 ≤ σ p.2
  · simp [orderedPair,min_eq_left h,max_eq_right h]
  · have hr : σ p.2 ≤ σ p.1 := le_of_lt (lt_of_not_ge h)
    simpa only [orderedPair,min_eq_right hr,max_eq_left hr] using
      edgeD_flip X v (σ p.1) (σ p.2)

def allowedRelabel {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (hY : ∀ i, Y i = Q (X (σ i))) :
    {v : Points 8 // Tangent X v ∧ Centered v} ≃ {v : Points 8 // Tangent Y v ∧ Centered v} where
  toFun v := ⟨moveVelocity Q σ v.val,
    (tangent_move hY v.val).mpr v.property.1,(center_move Q σ v.val).mpr v.property.2⟩
  invFun v := by
    let w := (moveVelocity Q σ).symm v.val
    have h : moveVelocity Q σ w = v.val := (moveVelocity Q σ).apply_symm_apply v.val
    exact ⟨w, (tangent_move hY w).mp (h.symm ▸ v.property.1),
      (center_move Q σ w).mp (h.symm ▸ v.property.2)⟩
  left_inv v := Subtype.ext ((moveVelocity Q σ).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((moveVelocity Q σ).apply_symm_apply v.val)

theorem rank_relabel {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (hY : ∀ i, Y i = Q (X (σ i))) (q : ℝ) :
    centeredContactRank Y q = centeredContactRank X q := by
  classical
  let EAct := edgeRelabel Q σ hY q
  let EVel := allowedRelabel Q σ hY
  let rowsY := fun e : activeAt Y q => fun v : {w : Points 8 // Tangent Y w ∧ Centered w} =>
    edgeD Y v.val e.val.1 e.val.2
  let rowsX := fun e : activeAt X q => fun v : {w : Points 8 // Tangent X w ∧ Centered w} =>
    edgeD X v.val e.val.1 e.val.2
  let L := precompose EVel
  have hrow (p : activeAt Y q) : L (rowsY p) = rowsX (EAct p) := by
    funext v
    exact ordered_edgeD hY v.val p.val
  have hmap : (Submodule.span ℝ (Set.range rowsY)).map L.toLinearMap =
      Submodule.span ℝ (Set.range rowsX) := by
    rw [Submodule.map_span]
    congr 1
    ext f
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨EAct i,(hrow i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨rowsY (EAct.symm i),⟨EAct.symm i,rfl⟩,
        (hrow (EAct.symm i)).trans (congrArg rowsX (EAct.apply_symm_apply i))⟩
  have he := (Submodule.equivMapOfInjective L.toLinearMap L.injective
    (Submodule.span ℝ (Set.range rowsY))).finrank_eq
  change finrank ℝ (Submodule.span ℝ (Set.range rowsY)) =
    finrank ℝ (Submodule.span ℝ (Set.range rowsX))
  rwa [hmap] at he

theorem active_ncard_relabel {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (hY : ∀ i, Y i = Q (X (σ i))) (q : ℝ) :
    (activeAt Y q).ncard = (activeAt X q).ncard := by
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (edgeRelabel Q σ hY q)

end

end Sphere.Proofs.M580Work
