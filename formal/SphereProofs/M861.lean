import SphereTasks.Part8C
import SphereWork.M861.Final

namespace Sphere.Proofs
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Finite (mkEdge)

lemma mkEdge_eq_self (e : ChordIndex 7) (h : e.1.1 ≠ e.1.2) :
    mkEdge e.1.1 e.1.2 h = e := by
  apply Subtype.ext
  unfold mkEdge
  rw [dif_pos e.2]

lemma gramEdges_mkEdge (X : Points 7) (i j : Fin 7) (hij : i ≠ j) :
    gramEdges X (mkEdge i j hij) = ⟪X i, X j⟫ := by
  unfold mkEdge
  by_cases hlt : i < j
  · simp [hlt, gramEdges]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
    simp [hlt, gramEdges, real_inner_comm]

theorem verifiedM861 (hM852 : M852) (hM855 : M855) : M861 := by
  intro X hsmall hpers hrepr
  by_contra hno
  classical
  have hcard : ∀ e : ChordIndex 7, (gramFiber X e).card ≤ 2 :=
    card_gramFiber_le_two_of_no_triple hno
  have hG : Sphere.Proofs.M861.GoodConfig X :=
    Sphere.Proofs.M861.goodConfig_of_smallSeven hM855 hsmall
  obtain ⟨m, U, Y, f, a, hfam, hstab, hXY⟩ := hpers
  have hpresY : preservesClasses (Y a) (edgeClasses (Y a)) :=
    (hM852 7 m U Y f hfam a hstab).1
  have hpres : preservesClasses X (edgeClasses X) := by
    rw [hXY]
    exact hpresY
  let p := edgePerm X hcard
  have hAdjPres : ∀ e f : ChordIndex 7,
      Recovery.Adj (p e) (p f) ↔ Recovery.Adj e f :=
    edgePerm_preserves_Adj hG hpres hcard
  have adj_iff_fin : ∀ e f : ChordIndex 7,
      SphereWork.M861.Finite.Adj e f ↔ Recovery.Adj e f := by
    intro e f
    simp only [SphereWork.M861.Finite.Adj, Recovery.Adj,
      SphereWork.M861.Finite.incident, Recovery.incident, eq_comm]
  have hAdjFin : ∀ e f : SphereWork.M861.Finite.E7,
      SphereWork.M861.Finite.Adj (p e) (p f) ↔
        SphereWork.M861.Finite.Adj e f := by
    intro e f
    rw [adj_iff_fin (p e) (p f), hAdjPres e f, adj_iff_fin e f]
  obtain ⟨σ, hσ⟩ :=
    SphereWork.M861.Finite.exists_vertexPerm_of_adj_preserving p hAdjFin
  -- p is nontrivial because some class has two edges
  have hp_ne_id : p ≠ Equiv.refl (ChordIndex 7) := by
    obtain ⟨e0, he0⟩ := hrepr
    rcases he0 with ⟨h0, hne, hsame⟩
    have hp_e0 : p e0 = h0 := by
      simpa [p, edgePerm_apply] using
        partner_eq_of_same_ne (X := X) hcard (Ne.symm hne) hsame.symm
    have hne_p : p e0 ≠ e0 := by rw [hp_e0]; exact Ne.symm hne
    intro hpid
    apply hne_p
    have := congrArg (fun q : Equiv.Perm (ChordIndex 7) => q e0) hpid
    simpa using this
  have hσ_ne_one : σ ≠ 1 := by
    intro hσ1
    apply hp_ne_id
    apply Equiv.ext
    intro e
    have h := hσ e
    rw [hσ1] at h
    simp only [Equiv.Perm.one_apply, id_eq] at h
    rw [h]
    exact mkEdge_eq_self e _
  have hex_move : ∃ i : Fin 7, σ i ≠ i := by
    by_contra h
    push Not at h
    apply hσ_ne_one
    ext i
    simp [h i]
  -- p fixes the Gram vector
  have hswap_fix : swapOp (X := X) hcard (gramEdges X) = gramEdges X := by
    rw [← refl_edgeClasses_eq_swap (X := X) hcard (gramEdges X)]
    exact refl_gramEdges X
  have hgfix : ∀ e : ChordIndex 7, gramEdges X (p e) = gramEdges X e := by
    intro e
    have := congrFun hswap_fix e
    simpa [p, swapOp_apply] using this
  have hGram : ∀ i j : Fin 7, ⟪X i, X j⟫ = ⟪X (σ i), X (σ j)⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hni := hsmall.1.2 i
      have hnσ := hsmall.1.2 (σ i)
      simp [real_inner_self_eq_norm_sq, hni, hnσ]
    · let eij : ChordIndex 7 := mkEdge i j hij
      have hpe := hσ eij
      have hg := hgfix eij
      have he1 : eij.1.1 = i ∨ eij.1.1 = j := mkEdge_first_eq i j hij
      have he2 : eij.1.2 = i ∨ eij.1.2 = j := mkEdge_second_eq i j hij
      have hg' : ⟪X (σ i), X (σ j)⟫ = ⟪X i, X j⟫ := by
        have h1 := hg
        rw [hpe] at h1
        rw [gramEdges_mkEdge X (σ eij.1.1) (σ eij.1.2)
          (σ.injective.ne (ne_of_lt eij.2))] at h1
        rw [gramEdges_mkEdge X i j hij] at h1
        rcases he1 with h1a | h1a <;> rcases he2 with h2a | h2a
        · exfalso
          exact (ne_of_lt eij.2) (h1a.trans h2a.symm)
        · rw [h1a, h2a] at h1
          exact h1
        · rw [h1a, h2a] at h1
          rw [real_inner_comm (X (σ j)) (X (σ i))]
          exact h1
        · exfalso
          exact (ne_of_lt eij.2) (h1a.trans h2a.symm)
      exact hg'.symm
  have hfull : FullRank X := Sphere.Proofs.M861.fullRank_of_goodConfig hG
  obtain ⟨Q, hQ⟩ := SphereWork.M861.exists_isometry_of_gram_perm hfull σ hGram
  have hQpres : Preserves X (Q : E → E) := by
    rw [Preserves]
    ext y
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, (hQ i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨X (σ.symm j), ⟨σ.symm j, rfl⟩, by simp [hQ]⟩
  have hQne : (Q : E → E) ≠ id := by
    intro hQid
    obtain ⟨i, hi⟩ := hex_move
    have hEq : Q (X i) = X i := by
      have := congrFun hQid (X i)
      simpa using this
    rw [hQ i] at hEq
    exact hi (hsmall.1.1 hEq)
  have hQin : (Q : E → E) ∈ FullGroup X := ⟨⟨Q, rfl⟩, hQpres⟩
  have hQmem : (Q : E → E) ∈ ({id} : Set (E → E)) := by
    rw [← hsmall.2.2]
    exact hQin
  exact hQne (by simpa using hQmem)

end Sphere.Proofs
