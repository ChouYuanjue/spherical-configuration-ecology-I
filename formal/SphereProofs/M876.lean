import SphereTasks.Part8C

namespace Sphere.Proofs
open Sphere.Tasks

private def blockPad {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  (Matrix.fromBlocks A 0 0 0).submatrix
    (finSumFinEquiv.symm) (finSumFinEquiv.symm)

private theorem blockPad_pos {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (blockPad A : Matrix (Fin (n + m)) (Fin (n + m)) ℝ).PosSemidef := by
  apply Matrix.PosSemidef.submatrix
  have hA' := Matrix.posSemidef_iff_dotProduct_mulVec.mp hA
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · apply (Matrix.IsHermitian.fromBlocks₁₁ 0 0 hA.1).mpr
    simp
  · intro x
    have hx := hA'.2 (fun i => x (Sum.inl i))
    simpa [Matrix.fromBlocks, Matrix.mulVec, dotProduct] using hx

private theorem cPoly_zero_to_two {p : ℝ → ℝ} (hp : cPoly 0 p) : cPoly 2 p := by
  rcases hp with ⟨c, hc⟩
  refine ⟨(fun i : Fin 3 => if i.val = 0 then c 0 else 0), ?_⟩
  intro t
  rw [hc t]
  simp

private def reindexedPad {n m N : ℕ} (h : n + m = N)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.reindex (Equiv.cast (congrArg Fin h)) (Equiv.cast (congrArg Fin h)) (blockPad A)

private theorem reindexedPad_pos {n m N : ℕ} (h : n + m = N)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (reindexedPad h A).PosSemidef := by
  rw [reindexedPad, Matrix.reindex_apply]
  exact (blockPad_pos hA).submatrix _

private theorem low_cert_lift {d : ℕ} (hd : d ≤ 1)
    (hc : cCertificate d (16787 / 2500)) : cCertificate 2 (16787 / 2500) := by
  interval_cases d
  · rcases hc with ⟨C, β, p, q, hC, hp, hq, hineq⟩
    let C₂ : (k : Fin 3) → Matrix (Fin (2 - k.val + 1)) (Fin (2 - k.val + 1)) ℝ :=
      fun k => if hk : k.val ≤ 0 then
        reindexedPad (n := 0 - k.val + 1) (m := 2) (N := 2 - k.val + 1) (by omega)
          (C ⟨k.val, by omega⟩) else 0
    let β₂ : Fin 5 → ℝ := fun j => if hj : j.val < 1 then β ⟨j.val, by omega⟩ else 0
    refine ⟨C₂, β₂, p, q, ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change (reindexedPad (n := 1) (m := 2) (N := 3) (by norm_num) (C 0)).PosSemidef
        exact reindexedPad_pos (by norm_num) (hC 0)
      · change (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef
        exact Matrix.PosSemidef.zero
      · change (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef
        exact Matrix.PosSemidef.zero
    · simpa [cWeight] using And.intro (cPoly_zero_to_two hp.1) hp.2
    · simpa [cWeight] using And.intro (cPoly_zero_to_two hq.1) hq.2
    · intro a b c hdom
      have := hineq a b c hdom
      simpa [C₂, β₂, blockPad, reindexedPad, Matrix.reindex_apply,
        finSumFinEquiv, Fin.addCases, Matrix.fromBlocks, Fin.sum_univ_succ] using this
  · rcases hc with ⟨C, β, p, q, hC, hp, hq, hineq⟩
    let C₂ : (k : Fin 3) → Matrix (Fin (2 - k.val + 1)) (Fin (2 - k.val + 1)) ℝ :=
      fun k => if hk : k.val ≤ 1 then
        reindexedPad (n := 1 - k.val + 1) (m := 1) (N := 2 - k.val + 1) (by omega)
          (C ⟨k.val, by omega⟩) else 0
    let β₂ : Fin 5 → ℝ := fun j => if hj : j.val < 3 then β ⟨j.val, by omega⟩ else 0
    refine ⟨C₂, β₂, p, q, ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change (reindexedPad (n := 2) (m := 1) (N := 3) (by norm_num) (C 0)).PosSemidef
        exact reindexedPad_pos (by norm_num) (hC 0)
      · change (reindexedPad (n := 1) (m := 1) (N := 2) (by norm_num) (C 1)).PosSemidef
        exact reindexedPad_pos (by norm_num) (hC 1)
      · change (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef
        exact Matrix.PosSemidef.zero
    · simpa [cWeight] using And.intro (cPoly_zero_to_two hp.1) hp.2
    · simpa [cWeight] using And.intro (cPoly_zero_to_two hq.1) hq.2
    · intro a b c hdom
      have := hineq a b c hdom
      simpa [C₂, β₂, blockPad, reindexedPad, Matrix.reindex_apply,
        finSumFinEquiv, Fin.addCases, Matrix.fromBlocks, Fin.sum_univ_succ] using this

theorem verifiedM876 (hM874 : M874) (hM875 : M875) : M876 := by
  intro d hd
  by_cases h2 : 2 ≤ d
  · by_cases h5 : 5 ≤ d
    · exact hM875 d h5 hd
    · exact hM874 d h2 (by omega)
  · intro hc
    exact hM874 2 (by norm_num) (by norm_num) (low_cert_lift (by omega) hc)

end Sphere.Proofs
