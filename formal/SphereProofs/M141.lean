import SphereTasks.Part1B

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M141Work

variable {X Y : Points 4} {q : ℝ}

/-- A negative minimum of the first three coefficients forces a positive
    pairing against the vector at that same index. -/
private lemma nonneg (h : separatedBlocks X Y q) (w : Vec 3)
    (hw : ∀ j : Fin 3, ⟪∑ i : Fin 3, w i • X i.castSucc,Y j.castSucc⟫ ≤ 0) :
    ∀ i, 0 ≤ w i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have h0 : 0 ≤ w j := by
    by_contra! hn
    have off (i : Fin 3) (hi : i ∈ Finset.univ.erase j) :
        w j * q ≤ w i * ⟪X i.castSucc,Y j.castSucc⟫ := by
      have hij : i.castSucc ≠ j.castSucc :=
        fun e => (Finset.mem_erase.mp hi).1 (Fin.castSucc_injective _ e)
      obtain ⟨hp,hu⟩ := h.2.2 _ _ hij
      exact (mul_le_mul_of_nonpos_left hu hn.le).trans
        (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) hp.le)
    have s := Finset.sum_le_sum off
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_fin,show 3-1 = (2 : ℕ) by rfl,two_smul] at s
    have t := hw j
    simp only [sum_inner,inner_smul_left,conj_trivial] at t
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at t
    linarith only [s,t,mul_lt_mul_of_neg_left (h.2.1 j.castSucc) hn]
  exact fun i => h0.trans (hj i (Finset.mem_univ _))

private lemma side (h : separatedBlocks X Y q) :
    FullRank X ∧ ∃ u, baryCenter X u := by
  let x : Points 3 := fun i => X i.castSucc
  have li : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have hp := nonneg h w (by intro j; change ⟪∑ i, w i • x i,Y j.castSucc⟫ ≤ 0; simp [hw]) i
    have hn := nonneg h (fun i => -w i) (by
      intro j
      change ⟪∑ i, (-w i) • x i,Y j.castSucc⟫ ≤ 0
      simp [neg_smul, Finset.sum_neg_distrib, hw]) i
    exact le_antisymm (neg_nonneg.mp hn) hp
  have span : Submodule.span ℝ (Set.range x) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by simp)
  constructor
  · apply top_unique
    rw [← span]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i.castSucc,rfl⟩)
  let z := X (Fin.last 3)
  let B := Module.Basis.mk li span.ge
  let w : Vec 3 := fun i => B.repr (-z) i
  have eq : ∑ i : Fin 3, w i • X i.castSucc = -z := by
    simpa [B,w,Module.Basis.mk_apply,x] using B.sum_repr (-z)
  have strict (j : Fin 3) : ⟪∑ i : Fin 3, w i • X i.castSucc,Y j.castSucc⟫ < 0 := by
    rw [eq,inner_neg_left]
    exact neg_neg_of_pos (h.2.2 (Fin.last 3) j.castSucc (Fin.castSucc_ne_last j).symm).1
  have hw := nonneg h w (fun j => (strict j).le)
  have pos (j : Fin 3) : 0 < w j := by
    by_contra! hn
    have hj := le_antisymm hn (hw j)
    apply (strict j).not_ge
    rw [sum_inner]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases e : i = j
    · simp [e,hj]
    · rw [inner_smul_left,conj_trivial]
      exact mul_nonneg (hw i)
        (h.2.2 _ _ (fun eq => e (Fin.castSucc_injective _ eq))).1.le
  let u : Vec 4 := Fin.snoc (α := fun _ : Fin 4 => ℝ) w 1
  have hu (i : Fin 4) : 0 < u i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [u, Fin.snoc_last]; exact zero_lt_one
    · simpa [u] using pos j
  have total : 0 < ∑ i, u i :=
    Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have cancel : ∑ i, u i • X i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [u,Fin.snoc_castSucc,Fin.snoc_last,one_smul,eq,z,neg_add_cancel]
  refine ⟨fun i => (∑ j, u j)⁻¹ * u i, fun i => mul_pos (inv_pos.mpr total) (hu i), ?_, ?_⟩
  · rw [← Finset.mul_sum,inv_mul_cancel₀ total.ne']
  · simp only [mul_smul,← Finset.smul_sum,cancel,smul_zero]

end M141Work

theorem verifiedM141 : M141 := by
  intro X Y q h
  have h' : separatedBlocks Y X q := by
    refine ⟨h.1,fun i => ?_,fun i j hij => ?_⟩
    · rw [real_inner_comm]; exact h.2.1 i
    · rw [real_inner_comm]; exact h.2.2 j i hij.symm
  obtain ⟨hx,u,hu⟩ := M141Work.side h
  obtain ⟨hy,v,hv⟩ := M141Work.side h'
  exact ⟨hx,hy,u,v,hu,hv⟩

end Sphere.Proofs
