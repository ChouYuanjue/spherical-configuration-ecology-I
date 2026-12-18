import SphereWork.M575.Change

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

private def axes (i : Fin 3) : Change where
  Q := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 2).symm
  σ := ![(Equiv.swap 1 3).trans (Equiv.swap 5 7),
    (Equiv.swap 2 3).trans (Equiv.swap 6 7),Equiv.refl _] i
  τ := Equiv.swap i 2
  κ := Equiv.refl _
  π := ![Equiv.swap 1 3,Equiv.swap 2 3,Equiv.refl _] i
  s := 1
  sqs := one_pow _
  coord v a := by rw [one_mul]; rfl
  labels k j := by fin_cases i <;> fin_cases k <;> fin_cases j <;> rfl
  signs j a := by
    rw [one_mul]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> rfl

private def negate : Change where
  Q := LinearIsometryEquiv.neg ℝ
  σ := ((Equiv.swap 0 4).trans (Equiv.swap 1 5)).trans
    ((Equiv.swap 2 6).trans (Equiv.swap 3 7))
  τ := Equiv.refl _
  κ := Equiv.swap 0 1
  π := Equiv.refl _
  s := -1
  sqs := by norm_num
  coord v a := by rw [neg_one_mul]; rfl
  labels k j := by fin_cases k <;> fin_cases j <;> rfl
  signs j a := by
    fin_cases j <;> fin_cases a <;> norm_num [cubeSigns,Equiv.swap_apply_def]

private lemma negate_D (Y : Points 8) (a : Fin 3) :
    cubeD (negate.act Y) a = -cubeD Y a := by
  rw [cubeD,negate.parity_act,negate.parity_act]
  change paritySq Y 1 a - paritySq Y 0 a = -(paritySq Y 0 a - paritySq Y 1 a)
  ring

/-- Normalize the labels before taking limits. It suffices to put any
nonnegative entry of A last, then choose the sign of the last difference. -/
lemma orient {r : ℝ} (Y : Points 8) (ε : ℝ) (h : Regular Y) (hy : nearCube Y r) :
    ∃ Z, shape Y = shape Z ∧ Regular Z ∧ nearCube Z r ∧ offset Z ≤ offset Y ∧
      radius (scaledA ε Z) = radius (scaledA ε Y) ∧ 0 ≤ cubeA Z 2 ∧ 0 ≤ cubeD Z 2 := by
  have pos : ∃ i, 0 ≤ cubeA Y i := by
    by_contra! hn
    have h₀ := h.sum_A
    rw [Fin.sum_univ_three] at h₀
    linarith [hn 0,hn 1,hn 2]
  obtain ⟨i,hi⟩ := pos
  let T := axes i
  let W := T.act Y
  have aw : 0 ≤ cubeA W 2 := by
    rw [show cubeA W 2 = cubeA Y (Equiv.swap i 2 2) from T.axis Y 2,Equiv.swap_apply_right]
    exact hi
  rcases le_total 0 (cubeD W 2) with hd|hd
  · exact ⟨W,T.orbit Y,T.regular h,T.near hy,T.offset_le Y,T.rad Y ε,aw,hd⟩
  refine ⟨negate.act W,(T.orbit Y).trans (negate.orbit W),negate.regular (T.regular h),
    negate.near (T.near hy),(negate.offset_le W).trans (T.offset_le Y),
    (negate.rad W ε).trans (T.rad Y ε),?_,?_⟩
  · rw [negate.axis]
    exact aw
  · rw [negate_D]
    exact neg_nonneg.mpr hd

end Sphere.Proofs.M575Work
