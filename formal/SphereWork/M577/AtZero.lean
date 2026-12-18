import SphereWork.M577.Signed

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {u v : Vec 3} {q : ℝ}

private lemma all_signs (e : Fin 3 → ℝ) (h : ∀ i, Sign (e i)) : ∃ j, cubeSigns j = e := by
  rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c
  · use 0; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 7; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 6; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 1; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 5; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 2; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 3; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]
  · use 4; funext i; fin_cases i <;> simp [cubeSigns,a,b,c]

private lemma sign_product (i : Fin 8) :
    ∏ a, cubeSigns i a = if side i = 0 then 1 else -1 := by
  fin_cases i <;> norm_num [cubeSigns,side,Fin.prod_univ_three]

private lemma signed_range (u v : Vec 3) :
    range (signed u v) = signedGroup u 1 ∪ signedGroup v (-1) := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    have s (a) : Sign (cubeSigns i a) := by
      fin_cases i <;> fin_cases a <;> norm_num [cubeSigns,Sign]
    by_cases k : side i = 0
    · exact Or.inl ⟨cubeSigns i,s,by simpa [k] using sign_product i,
        fun a => by simp [signed_coord,select,k]⟩
    · exact Or.inr ⟨cubeSigns i,s,by simpa [k] using sign_product i,
        fun a => by simp [signed_coord,select,k]⟩
  · rintro (⟨e,s,prod,h⟩|⟨e,s,prod,h⟩)
    · obtain ⟨i,rfl⟩ := all_signs e s
      have k : side i = 0 := by
        by_contra ne
        rw [sign_product] at prod
        norm_num [ne] at prod
      refine ⟨i,?_⟩
      ext a
      rw [h,signed_coord]
      simp [select,k]
    · obtain ⟨i,rfl⟩ := all_signs e s
      have k : side i ≠ 0 := by
        intro eq
        rw [sign_product] at prod
        norm_num [eq] at prod
      refine ⟨i,?_⟩
      ext a
      rw [h,signed_coord]
      simp [select,k]

private lemma symmetric_axes (u : Vec 3) (hu : ∑ i, u i = 1) (e : u 0 = u 1) :
    u = ![(1-u 2)/2,(1-u 2)/2,u 2] := by
  rw [Fin.sum_univ_three] at hu
  funext i
  fin_cases i <;> simp <;> linarith

private lemma Pair.asZ (h : Pair u v q) (e : u 0 = u 1) (f : v 0 = v 1)
    (le : v 2 ≤ u 2) : AsZ (signed u v) q := by
  have a := (h.up 2).1
  have b := (h.vp 2).1
  refine ⟨LinearIsometryEquiv.refl ℝ E,Real.sqrt (u 2),Real.sqrt (v 2),
    Real.sqrt_le_sqrt le,Real.sqrt_pos.mpr b,?_,?_,?_⟩
  · rw [← Real.sqrt_mul a.le,h.uv,Real.sqrt_sq h.qp.le]
  · rw [Real.sq_sqrt a.le,Real.sq_sqrt b.le]
    have c := h.uv 0
    have u₀ : u 0 = (1-u 2)/2 := congrFun (symmetric_axes _ h.su e) 0
    have v₀ : v 0 = (1-v 2)/2 := congrFun (symmetric_axes _ h.sv f) 0
    rw [u₀,v₀] at c
    linarith only [c,h.uv 2]
  · rw [Real.sq_sqrt a.le,Real.sq_sqrt b.le,← symmetric_axes _ h.su e,← symmetric_axes _ h.sv f]
    exact signed_range _ _

lemma Branch.at_zero (B : Branch) {x : ℝ} (hx : 0 < x)
    (h : Pair (B.U (x,0)) (B.V (x,0)) (cap x)) : AsZ (B.curve (x,0)) (cap x) := by
  have e : dir 0 0 = dir 0 1 := by simp [dir]
  have d : B.D (x,0) 0 = B.D (x,0) 1 := by simp only [D,Pi.smul_apply,e]
  have s : sumCoord (x,0) (B.w (x,0)) 0 = sumCoord (x,0) (B.w (x,0)) 1 := by
    simp only [sumCoord,e]
  refine h.asZ (by rw [U,U,d,s]) (by rw [V,V,d,s]) ?_
  apply sub_nonneg.mp
  rw [B.diff]
  have pos : 0 ≤ dir 0 2 := by norm_num [dir]
  exact mul_nonneg (mul_nonneg hx.le (Real.sqrt_nonneg _)) pos

end Sphere.Proofs.M577Work
