import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Data.Sym.Card

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem permOfPreserves {n : ℕ} {X : Points n} (hx : Function.Injective X)
    (Q : O) (hQ : Preserves X Q) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, X (σ i) = Q (X i) := by
  classical
  have h (i : Fin n) : Q (X i) ∈ Set.range X := by
    rw [← hQ]
    exact ⟨X i, ⟨i,rfl⟩, rfl⟩
  choose σ hσ using h
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp
    (fun i j hij => hx (Q.injective (by rw [← hσ, ← hσ, hij])))), hσ⟩

private theorem rankOfOrbits {n d : ℕ} {X : Points n} (hx : Configuration X)
    (hr : FullRank X) (hM129 : M129) (hg : groupedByOrbits X) (v : Fin d → Points n)
    (hv : ∀ i, fixedSlice X (v i)) (hli : LinearIndependent ℝ v) : EdgeRank X d := by
  classical
  refine ⟨v, fun i => (hv i).1.1, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc
  let w : Points n := ∑ i, c i • v i
  have hw (j) : w j = ∑ i, c i • v i j := by simp [w, Finset.sum_apply]
  have ht : Tangent X w := by
    intro j
    rw [hw, inner_sum]
    simp [real_inner_smul_right, fun i => (hv i).1.1 j]
  have hn : normalSlice X w := by
    refine ⟨ht, fun u hu => ?_⟩
    simp only [hw, sum_inner, real_inner_smul_left]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, fun i => (hv i).1.2 u hu]
  have hfix (Q : O) (σ : Equiv.Perm (Fin n)) (hσ : ∀ j, X (σ j) = Q (X j)) (j) :
      w (σ j) = Q (w j) := by
    simp [hw, map_sum, map_smul, fun i => (hv i).2 Q σ hσ j]
  have he (i j) : edgeD X w i j = ∑ l, c l * edgeD X (v l) i j := by
    simp [edgeD, hw, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_add, Finset.sum_add_distrib]
  have hz (t) : groupedD X w t = 0 := by
    have HH := congrFun hc t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at HH
    simp only [groupedD, Finset.mul_sum] at HH
    rw [Finset.sum_comm] at HH
    simpa only [groupedD, he, Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))] using HH
  have hzero (i j) (hij : i < j) : edgeD X w i j = 0 := by
    let t := ⟪X i,X j⟫
    have hsame (a b) (hab : a < b) (heq : ⟪X a,X b⟫ = t) :
        edgeD X w a b = edgeD X w i j := by
      obtain ⟨g, ⟨⟨Q,rfl⟩, hQ⟩, h⟩ := hg a b i j hab hij heq
      obtain ⟨σ,hσ⟩ := permOfPreserves hx.1 Q hQ
      have hinv : edgeD X w (σ a) (σ b) = edgeD X w a b := by
        simp [edgeD, hσ, hfix Q σ hσ]
      rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [hx.1 ((hσ a).trans ha), hx.1 ((hσ b).trans hb)] at hinv
        exact hinv.symm
      · rw [hx.1 ((hσ a).trans ha), hx.1 ((hσ b).trans hb)] at hinv
        rw [← hinv]
        simp [edgeD, real_inner_comm, add_comm]
    let S (a : Fin n) := Finset.univ.filter (fun b => a < b ∧ ⟪X a,X b⟫ = t)
    have hrow (a) : (∑ b ∈ S a, edgeD X w a b) = (S a).card * edgeD X w i j := by
      rw [Finset.sum_congr rfl (fun b hb => hsame a b
        (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2)]
      simp
    have hcount : 0 < (∑ a, ((S a).card : ℝ)) :=
      Finset.sum_pos' (fun _ _ => by positivity)
        ⟨i, Finset.mem_univ _, Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, rfl⟩⟩)⟩
    have hz' := hz t
    change (∑ a, ∑ b ∈ S a, edgeD X w a b) = 0 at hz'
    simp only [hrow, ← Finset.sum_mul] at hz'
    exact (mul_eq_zero.mp hz').resolve_left hcount.ne'
  have hrot := (hM129 n X w hx hr ht).mp hzero
  have hw0 : w = 0 := by
    have HH := hn.2 w hrot
    exact funext fun i => inner_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => real_inner_self_nonneg)).mp HH
        i (Finset.mem_univ _))
  exact Fintype.linearIndependent_iff.mp hli c hw0

theorem verifiedM503 (hM129 : M129) (hM130 : M130) : M503 := by
  classical
  intro n X hx hr
  refine ⟨fun h _ => rankOfOrbits hx hr hM129 h, ?_⟩
  intro hc
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let e (p : P) : {a : Sym2 (Fin n) // ¬ a.IsDiag} :=
    ⟨s(p.val.1, p.val.2), fun h => p.property.ne (Sym2.mk_isDiag_iff.mp h)⟩
  have he : Function.Injective e := by
    intro p q hpq
    have H := Sym2.eq_iff.mp (congrArg Subtype.val hpq)
    rcases H with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · have hp := p.property
      have hq := q.property
      exact (lt_asymm hp (h2 ▸ h1 ▸ hq)).elim
  let D (p : P) : ℝ := ⟪X p.val.1,X p.val.2⟫
  have hd : Set.range D = InnerValues X := by
    ext t
    exact ⟨by rintro ⟨⟨⟨i,j⟩,hij⟩,rfl⟩; exact ⟨i,j,hij,rfl⟩,
      by rintro ⟨i,j,hij,rfl⟩; exact ⟨⟨(i,j),hij⟩,rfl⟩⟩
  have hle : Nat.card P ≤ n.choose 2 := by
    rw [Nat.card_eq_fintype_card]
    have H := Fintype.card_le_of_injective e he
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin] at H
    exact H
  have hD : Function.Injective D := by
    have hcard : (D '' Set.univ).ncard = (Set.univ : Set P).ncard := by
      rw [Set.image_univ, hd, hc, Set.ncard_univ]
      exact le_antisymm (by simpa [Set.image_univ, hd, hc] using (Set.ncard_image_le (f := D) (s := Set.univ))) hle
    exact fun _ _ h => Set.injOn_of_ncard_image_eq hcard Set.finite_univ trivial trivial h
  have same (i j a b : Fin n) (hij : i < j) (hab : a < b)
      (h : ⟪X i,X j⟫ = ⟪X a,X b⟫) : i = a ∧ j = b := by
    have H := congrArg Subtype.val (hD (a₁ := ⟨(i,j),hij⟩) (a₂ := ⟨(a,b),hab⟩) h)
    exact ⟨congrArg Prod.fst H, congrArg Prod.snd H⟩
  have hid : id ∈ FullGroup X := ⟨⟨LinearIsometryEquiv.refl ℝ E, rfl⟩, Set.image_id _⟩
  have htr : Trivial X := by
    ext g
    constructor
    · rintro ⟨⟨Q,rfl⟩,hQ⟩
      obtain ⟨σ,hσ⟩ := permOfPreserves hx.1 Q hQ
      have pair (i j : Fin n) (hne : i ≠ j) : σ i = i ∨ σ i = j := by
        have hdot : ⟪X (σ i),X (σ j)⟫ = ⟪X i,X j⟫ := by simp [hσ]
        rcases lt_or_gt_of_ne hne with h | h <;>
          rcases lt_or_gt_of_ne (fun he => hne (σ.injective he)) with h' | h'
        · exact Or.inl (same _ _ _ _ h' h hdot).1
        · exact Or.inr (same _ _ _ _ h' h (by rwa [real_inner_comm])).2
        · exact Or.inr (same _ _ _ _ h' h (hdot.trans (real_inner_comm _ _))).1
        · exact Or.inl (same _ _ _ _ h' h (by rw [real_inner_comm, hdot, real_inner_comm])).2
      have hdim : 3 ≤ n := by
        have H := finrank_span_le_card (R := ℝ) (Set.range X)
        rw [hr, finrank_top] at H
        exact (by simpa using H : 3 ≤ (Finset.univ.image X).card).trans (Finset.card_image_le.trans_eq (Fintype.card_fin n))
      have hσid (i : Fin n) : σ i = i := by
        by_contra h
        let j : Fin n := ⟨if i.val = 0 ∨ (σ i).val = 0 then
          (if i.val = 1 ∨ (σ i).val = 1 then 2 else 1) else 0, by split <;> (try split) <;> omega⟩
        have hji : j ≠ i := by
          intro H
          have H' := congrArg Fin.val H
          dsimp [j] at H'
          split at H' <;> (try split at H') <;> omega
        have hjσ : j ≠ σ i := by
          intro H
          have H' := congrArg Fin.val H
          dsimp [j] at H'
          split at H' <;> (try split at H') <;> omega
        exact (pair i j hji.symm).elim h (fun H => hjσ H.symm)
      have hspan : Set.EqOn Q.toLinearEquiv.toLinearMap (LinearMap.id : E →ₗ[ℝ] E) (Set.range X) := by
        rintro _ ⟨i,rfl⟩
        exact ((hσid i) ▸ hσ i).symm
      refine Set.mem_singleton_iff.mpr (funext fun x => LinearMap.eqOn_span hspan ?_)
      rw [hr]
      trivial
    · rintro (rfl : g = id)
      exact hid
  refine ⟨htr, ?_⟩
  obtain ⟨L,r,δ,hL,hrange,_⟩ := hM130 n X hx hr
  let v (i : Fin (2*n-3)) : Points n := L (Pi.single i 1)
  refine rankOfOrbits hx hr hM129 (fun i j a b hij hab h => ?_) v (fun i => ?_) ?_
  · obtain ⟨rfl,rfl⟩ := same i j a b hij hab h
    exact ⟨id, hid, Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨?_, fun Q σ hσ j => ?_⟩
    · have H : v i ∈ Set.range L := ⟨Pi.single i 1, rfl⟩
      rwa [hrange] at H
    have HQ : (Q : E → E) ∈ FullGroup X := by
      refine ⟨⟨Q,rfl⟩, ?_⟩
      ext x
      constructor
      · rintro ⟨_,⟨k,rfl⟩,rfl⟩
        exact ⟨σ k, hσ k⟩
      · rintro ⟨k,rfl⟩
        exact ⟨X (σ.symm k), ⟨_,rfl⟩, by rw [← hσ, σ.apply_symm_apply]⟩
    have hQ : (Q : E → E) = id := by rwa [htr, Set.mem_singleton_iff] at HQ
    have hσj : σ j = j := hx.1 (by simpa [hQ] using hσ j)
    change v i (σ j) = (Q : E → E) (v i j)
    rw [hQ, hσj]
    rfl
  · simpa [v, Function.comp_def, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin (2*n-3))).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL)

end Sphere.Proofs
