import SphereTasks.Part1B
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

open scoped BigOperators
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma adj_positive_implies_kernel_and_rank (d k : ℕ) (D : Matrix (Fin d) (Fin (k+1)) ℝ)
    (hdet : (D.transpose * D).det = 0)
    (hpositive : ∀ i j, 0 < (D.transpose * D).adjugate i j) :
    D.rank + 1 = k+1 ∧ ∃ x : Vec (k+1), (∀ i, 0 < x i) ∧ D.mulVec x = 0 := by
  classical
  let G := D.transpose * D
  let z : Fin (k+1) := 0
  let x : Vec (k+1) := fun i => G.adjugate i z
  have hxpos : ∀ i, 0 < x i := fun i => hpositive i z
  have hxne : x ≠ 0 := by
    intro h
    have hh := congrArg (fun w : Vec (k+1) => w z) h
    have hp := hxpos z
    simp at hh
    linarith
  have hxG : G.mulVec x = 0 := by
    funext i
    have hh := congrArg (fun M : GramMat (k+1) => M i z) (Matrix.mul_adjugate G)
    have hgdet : G.det = 0 := hdet
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, x, hgdet] using hh
  have hxD : D.mulVec x = 0 := by
    have hh : x ∈ (D.transpose * D).mulVecLin.ker := hxG
    rw [Matrix.ker_mulVecLin_transpose_mul_self] at hh
    exact hh
  have hminor : (G.submatrix z.succAbove z.succAbove).det ≠ 0 := by
    have ha := hpositive z z
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at ha
    simpa [z] using ne_of_gt ha
  have hlow : k ≤ G.rank := by
    have hh := Matrix.rank_submatrix_le G z.succAbove z.succAbove
    rw [Matrix.rank_of_det_ne_zero hminor] at hh
    simpa using hh
  have hkerne : D.mulVecLin.ker ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x, hxD, hxne⟩
  have hkerpos : 0 < Module.finrank ℝ D.mulVecLin.ker := by
    have hh : Nontrivial D.mulVecLin.ker := (Submodule.nontrivial_iff_ne_bot).mpr hkerne
    letI := hh
    exact Module.finrank_pos
  have hdim := D.mulVecLin.finrank_range_add_finrank_ker
  have hdim' : D.rank + Module.finrank ℝ D.mulVecLin.ker = k+1 := by
    simpa [Matrix.rank, Module.finrank_pi] using hdim
  have hR : G.rank = D.rank := Matrix.rank_transpose_mul_self D
  refine ⟨?_, x, hxpos, hxD⟩
  omega

private lemma kernel_scalar (d k : ℕ) (D : Matrix (Fin d) (Fin (k+1)) ℝ)
    (hrank : D.rank + 1 = k+1) (x : Vec (k+1)) (hx : D.mulVec x = 0) (hxne : x ≠ 0) :
    ∀ y : Vec (k+1), D.mulVec y = 0 → ∃ c : ℝ, y = c • x := by
  let U := D.mulVecLin.ker
  have hdim := D.mulVecLin.finrank_range_add_finrank_ker
  have hdim' : D.rank + Module.finrank ℝ U = k+1 := by
    simpa [U, Matrix.rank, Module.finrank_pi] using hdim
  have hU : Module.finrank ℝ U = 1 := by omega
  let xU : U := ⟨x,hx⟩
  have hxU : xU ≠ 0 := by
    intro h
    apply hxne
    exact congrArg Subtype.val h
  have hh := (finrank_eq_one_iff_of_ne_zero' xU hxU).mp hU
  intro y hy
  obtain ⟨c,hc⟩ := hh ⟨y,hy⟩
  exact ⟨c,(congrArg Subtype.val hc).symm⟩

private lemma positive_principal_minor (d k : ℕ) (D : Matrix (Fin d) (Fin (k+1)) ℝ)
    (hrank : D.rank + 1 = k+1) (x : Vec (k+1)) (hx : D.mulVec x = 0)
    (hxpos : ∀ i, 0 < x i) :
    0 < ((D.transpose * D).submatrix (Fin.succ : Fin k → Fin (k+1)) Fin.succ).det := by
  classical
  have hxne : x ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Vec (k+1) => z 0) h
    have hp := hxpos 0
    simp at hh
    linarith
  have hscalar := kernel_scalar d k D hrank x hx hxne
  let E : Matrix (Fin d) (Fin k) ℝ := D.submatrix id Fin.succ
  have hEkernel : ∀ z : Vec k, E.mulVec z = 0 → z = 0 := by
    intro z hz
    let w : Vec (k+1) := Fin.cons 0 z
    have hw : D.mulVec w = 0 := by
      funext i
      have hi := congrArg (fun t : Fin d → ℝ => t i) hz
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, E, Matrix.submatrix_apply, id_eq] at hi ⊢
      rw [Fin.sum_univ_succ]
      simpa [w, Fin.cons_zero, Fin.cons_succ] using hi
    obtain ⟨c,hc⟩ := hscalar w hw
    have hc0 : c = 0 := by
      have hh := congrArg (fun z : Vec (k+1) => z 0) hc
      simp [w, Fin.cons_zero] at hh
      exact hh.resolve_right (ne_of_gt (hxpos 0))
    have hw0 : w = 0 := by rw [hc, hc0]; simp
    funext i
    have hh := congrArg (fun v : Vec (k+1) => v i.succ) hw0
    simpa [w, Fin.cons_succ] using hh
  have heq : (D.transpose * D).submatrix (Fin.succ : Fin k → Fin (k+1)) Fin.succ = E.transpose * E := by
    ext i j
    change (∑ m, D m i.succ * D m j.succ) = ∑ m, D m i.succ * D m j.succ
    rfl
  have hdetne : (E.transpose * E).det ≠ 0 := by
    intro hz
    obtain ⟨z,hzne,hzker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hzE : E.mulVec z = 0 := by
      have hh : z ∈ (E.transpose * E).mulVecLin.ker := hzker
      rw [Matrix.ker_mulVecLin_transpose_mul_self] at hh
      exact hh
    exact hzne (hEkernel z hzE)
  have hpsd : (E.transpose * E).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self E
    have he : E.conjTranspose = E.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, star_trivial]
    rw [he] at hh
    exact hh
  rw [heq]
  exact lt_of_le_of_ne hpsd.det_nonneg (Ne.symm hdetne)

private lemma positive_kernel_implies_adj (d k : ℕ) (D : Matrix (Fin d) (Fin (k+1)) ℝ)
    (hrank : D.rank + 1 = k+1) (x : Vec (k+1)) (hx : D.mulVec x = 0)
    (hxpos : ∀ i, 0 < x i) :
    (D.transpose * D).det = 0 ∧ ∀ i j, 0 < (D.transpose * D).adjugate i j := by
  classical
  let G := D.transpose * D
  have hxne : x ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Vec (k+1) => z 0) h
    have hp := hxpos 0
    simp at hh
    linarith
  have hxG : G.mulVec x = 0 := by
    change (D.transpose * D).mulVec x = 0
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hdet : G.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hxne,hxG⟩
  have hscalar := kernel_scalar d k D hrank x hx hxne
  have hcol (j : Fin (k+1)) : ∃ c : ℝ, ∀ i, G.adjugate i j = c * x i := by
    let z : Vec (k+1) := fun i => G.adjugate i j
    have hzG : G.mulVec z = 0 := by
      funext i
      have hh := congrArg (fun M : GramMat (k+1) => M i j) (Matrix.mul_adjugate G)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, z, hdet] using hh
    have hzD : D.mulVec z = 0 := by
      have hh : z ∈ (D.transpose * D).mulVecLin.ker := hzG
      rw [Matrix.ker_mulVecLin_transpose_mul_self] at hh
      exact hh
    obtain ⟨c,hc⟩ := hscalar z hzD
    refine ⟨c, ?_⟩
    intro i
    have hh := congrArg (fun w : Vec (k+1) => w i) hc
    simpa [z] using hh
  choose c hc using hcol
  have hdiag : 0 < G.adjugate 0 0 := by
    have hh := positive_principal_minor d k D hrank x hx hxpos
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simpa [G, Fin.zero_succAbove] using hh
  have hc0 : 0 < c 0 := by
    rw [hc 0 0] at hdiag
    exact pos_of_mul_pos_left hdiag (le_of_lt (hxpos 0))
  have hsym : G.IsSymm := by
    change G.transpose = G
    simp [G, Matrix.transpose_mul]
  have hadj : G.adjugate.IsSymm := hsym.adjugate
  have hcoeff (j : Fin (k+1)) : 0 < c j := by
    have hs : G.adjugate 0 j = G.adjugate j 0 := by
      have hh := congrArg (fun M : GramMat (k+1) => M 0 j) hadj
      simpa using hh.symm
    rw [hc j 0, hc 0 j] at hs
    have hp : 0 < c j * x 0 := by rw [hs]; exact mul_pos hc0 (hxpos j)
    exact pos_of_mul_pos_left hp (le_of_lt (hxpos 0))
  refine ⟨hdet, ?_⟩
  intro i j
  rw [hc j i]
  exact mul_pos (hcoeff j) (hxpos i)

theorem verifiedM147 (hM138 : M138) : M147 := by
  intro d k D hk
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
  constructor
  · rintro ⟨hrank,x,hxpos,hx⟩
    exact positive_kernel_implies_adj d k D hrank x hx hxpos
  · rintro ⟨hdet,hpos⟩
    exact adj_positive_implies_kernel_and_rank d k D hdet hpos

end Sphere.Proofs
