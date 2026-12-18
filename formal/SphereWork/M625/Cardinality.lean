import SphereWork.M625.Labels

/-! # Twenty-one distinct inner products and rigidity of labels -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


private def upper : Finset (I × I) := Finset.univ.filter fun p => p.1 < p.2

private theorem upper_count : (upper : Set (I × I)).ncard = 21 := by
  rw [Set.ncard_coe_finset]
  decide

private def pairValue (X : V) (p : I × I) := ⟪X p.1,X p.2⟫

private theorem upper_image (X : V) :
    InnerValues X = pairValue X '' (upper : Set (I × I)) := by
  ext x
  constructor
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨(i,j),by simpa [upper],rfl⟩
  · rintro ⟨⟨i,j⟩,h,rfl⟩
    exact ⟨i,j,by simpa [upper] using h,rfl⟩

private theorem ends_ne (e : Label) : (ends e).1 ≠ (ends e).2 := by
  rcases e with _ | (⟨p,i⟩|⟨p,i⟩)
  · decide
  · simp only [ends]
    intro h
    have he := congrArg Fin.val h
    simp only [pentRingIndex] at he
    omega
  · fin_cases p <;> fin_cases i <;> decide

theorem full_card {W : Family} (hw : Reduced W) (hr : RingSeparation W) :
    ∀ᶠ x in 𝓝 (0:Param), 0 < x.2 → (InnerValues (ray (W x.1) x.2)).ncard = 21 := by
  filter_upwards [joint_injective (entry W) (separated_entries hw hr)] with x hx hp
  let X := ray (W x.1) x.2
  have hsub : range (fun e => entry W e x) ⊆ InnerValues X := by
    rintro _ ⟨e,rfl⟩
    rcases (ends_ne e).lt_or_gt with h | h
    · exact ⟨_,_,h,rfl⟩
    · exact ⟨_,_,h,real_inner_comm _ _⟩
  have hfin : (InnerValues X).Finite := by rw [upper_image]; exact (Finset.finite_toSet _).image _
  apply le_antisymm
  · rw [upper_image,← upper_count]
    exact ncard_image_le
  · have h := ncard_le_ncard hsub hfin
    rw [ncard_range_of_injective (hx hp),Nat.card_eq_fintype_card] at h
    exact h

private theorem pair_end {X : V} (hc : (InnerValues X).ncard = 21)
    {a b c d : I} (hab : a ≠ b) (hcd : c ≠ d) (he : ⟪X a,X b⟫ = ⟪X c,X d⟫) :
    a = c ∨ a = d := by
  have hj : InjOn (pairValue X) (upper : Set (I × I)) := by
    refine injOn_of_ncard_image_eq ?_ upper.finite_toSet
    rw [← upper_image,hc,upper_count]
  have hu {i j : I} (h : i < j) : (i,j) ∈ (upper : Set (I × I)) := by simpa [upper]
  rcases hab.lt_or_gt with h | h <;> rcases hcd.lt_or_gt with k | k
  · exact Or.inl (congrArg Prod.fst (hj (hu h) (hu k) he))
  · exact Or.inr (congrArg Prod.fst (hj (hu h) (hu k) (he.trans (real_inner_comm _ _))))
  · exact Or.inr (congrArg Prod.snd (hj (hu h) (hu k) ((real_inner_comm _ _).trans he)))
  · exact Or.inl (congrArg Prod.snd (hj (hu h) (hu k)
      ((real_inner_comm _ _).trans (he.trans (real_inner_comm _ _)))))

theorem label_rigid {X : V} (hc : (InnerValues X).ncard = 21)
    {Q R : O} {σ τ : Equiv.Perm I} (he : diagonalAction Q σ X = diagonalAction R τ X) :
    σ = τ := by
  refine Equiv.ext fun i => ?_
  have h (j : I) (hij : i ≠ j) : σ i = τ i ∨ σ i = τ j := by
    apply pair_end hc (σ.injective.ne hij) (τ.injective.ne hij)
    rw [← Q.inner_map_map,← R.inner_map_map (X (τ i)) (X (τ j))]
    exact congrArg₂ (fun v w : E => ⟪v,w⟫) (congrFun he i) (congrFun he j)
  by_contra hn
  have hx (j : I) (hij : i ≠ j) := (h j hij).resolve_left hn
  have hy (j k : I) (hj : i ≠ j) (hk : i ≠ k) : j = k :=
    τ.injective ((hx j hj).symm.trans (hx k hk))
  by_cases h0 : i = 0
  · subst i
    exact (by decide : (1:I) ≠ 2) (hy 1 2 (by decide) (by decide))
  by_cases h1 : i = 1
  · subst i
    exact (by decide : (0:I) ≠ 2) (hy 0 2 h0 (by decide))
  exact (by decide : (0:I) ≠ 1) (hy 0 1 h0 h1)

end
end Sphere.Proofs.M625
