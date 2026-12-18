import SphereWork.M577.Branch
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {u v : Vec 3} {q : ℝ}

def select (u v : Vec 3) (k : Fin 2) := if k = 0 then u else v
def side (i : Fin 8) : Fin 2 := if i.val < 4 then 0 else 1
def index (k : Fin 2) (j : Fin 4) : Fin 8 := ⟨4*k.val+j.val,by omega⟩

def signed (u v : Vec 3) : Points 8 := fun i =>
  let c := fun a => cubeSigns i a * Real.sqrt (select u v (side i) a)
  xyz (c 0) (c 1) (c 2)

lemma signed_coord (u v : Vec 3) (i a) :
    signed u v i a = cubeSigns i a * Real.sqrt (select u v (side i) a) := by
  fin_cases a <;> rfl

lemma side_index (k j) : side (index k j) = k := by
  fin_cases k <;> simp [side,index]

lemma sign_sq (i : Fin 8) (a) : cubeSigns i a ^ 2 = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma Pair.sum_select (h : Pair u v q) (k) : ∑ a, select u v k a = 1 := by
  fin_cases k
  · exact h.su
  · exact h.sv

lemma Pair.bounds (h : Pair u v q) (k a) :
    0 < select u v k a ∧ select u v k a < 1/2 := by
  fin_cases k
  · exact h.up a
  · exact h.vp a

lemma Pair.parity (h : Pair u v q) (k a) :
    paritySq (signed u v) k a = select u v k a := by
  let m (b : Fin 3) := ∑ j, cubeSigns (index k j) b * signed u v (index k j) b
  have e (b) : m b ^ 2 = 16 * select u v k b := by
    have each (j) : cubeSigns (index k j) b * signed u v (index k j) b =
        Real.sqrt (select u v k b) := by
      rw [signed_coord,side_index,← mul_assoc,← sq,sign_sq,one_mul]
    simp only [m,each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_pow,Real.sq_sqrt (h.bounds k b).1.le]
    norm_num
  change m a ^ 2 / (∑ b, m b ^ 2) = _
  simp only [e,← Finset.mul_sum,h.sum_select]
  ring

lemma Pair.projected (h : Pair u v q) : signed u v = parityProjection (signed u v) := by
  ext i a
  have e : parityProjection (signed u v) i a =
      cubeSigns i a * Real.sqrt (paritySq (signed u v) (side i) a) := by
    fin_cases a <;> rfl
  rw [e,signed_coord,h.parity]

lemma Pair.unit (h : Pair u v q) : UnitPoints (signed u v) := by
  intro i
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,one_pow]
  simp only [Real.norm_eq_abs,sq_abs,signed_coord,mul_pow,sign_sq,one_mul,
    Real.sq_sqrt (h.bounds _ _).1.le,h.sum_select]

lemma centered (u v : Vec 3) : Centered (signed u v) := by
  unfold Centered
  rw [Fin.sum_univ_eight]
  ext a
  fin_cases a <;> norm_num [signed_coord,cubeSigns,side]

namespace Branch
variable (B : Branch)

def curve (p : Param) : Points 8 := signed (B.U p) (B.V p)

lemma curve_smooth : ContDiffAt ℝ 2 B.curve 0 := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_euclidean.mpr
  intro a
  simp only [curve,signed_coord]
  have c : ContDiffAt ℝ 2 (fun p => select (B.U p) (B.V p) (side i) a) 0 := by
    by_cases k : side i = 0
    · simpa [select,k] using B.U_smooth a
    · simpa [select,k] using B.V_smooth a
  exact contDiffAt_const.mul (c.sqrt (B.pair.self_of_nhds.bounds (side i) a).1.ne')

lemma curve_direction (p : Param) (h : Pair (B.U p) (B.V p) (cap p.1)) :
    cubeD (B.curve p) = B.D p := by
  funext a
  rw [cubeD,curve,h.parity,h.parity]
  exact B.diff p a

end Branch

end Sphere.Proofs.M577Work
