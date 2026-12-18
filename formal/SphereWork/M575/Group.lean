import SphereTasks.Part5
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

/-- Strip the fixed signs from each parity class. -/
def idx (k : Fin 2) (j : Fin 4) : Fin 8 := ⟨4*k.val+j.val,by omega⟩
def row (Y : Points 8) (k : Fin 2) (j : Fin 4) (a : Fin 3) : ℝ :=
  cubeSigns (idx k j) a * Y (idx k j) a
def total (Y : Points 8) (k : Fin 2) (a : Fin 3) : ℝ := ∑ j, row Y k j a
def mass (Y : Points 8) (k : Fin 2) := ∑ a, (total Y k a)^2
def mag (Y : Points 8) (k : Fin 2) (a : Fin 3) := Real.sqrt (paritySq Y k a)

def Regular (Y : Points 8) : Prop :=
  ∀ k a, 0 < total Y k a ∧ paritySq Y k a ≤ 1/2

lemma split_eight (f : Fin 8 → ℝ) : ∑ i, f i = ∑ k, ∑ j, f (idx k j) := by
  rw [Fin.sum_univ_eight,Fin.sum_univ_two,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [idx]
  ring

lemma sign_sq (i : Fin 8) (a : Fin 3) : cubeSigns i a ^ 2 = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma row_sq (Y : Points 8) (k j a) : row Y k j a ^ 2 = (Y (idx k j) a)^2 := by
  rw [row,mul_pow,sign_sq,one_mul]

lemma parity_def (Y : Points 8) (k a) : paritySq Y k a = total Y k a ^ 2 / mass Y k := rfl

private lemma total_cube (k : Fin 2) (a : Fin 3) :
    total cubeRep k a = 4 / Real.sqrt 3 := by
  have h (j : Fin 4) : row cubeRep k j a = 1 / Real.sqrt 3 := by
    have val (i : Fin 8) : cubeRep i a = 1 / Real.sqrt 3 * cubeSigns i a := by
      fin_cases a <;> rfl
    rw [row,val,mul_left_comm,← sq,sign_sq,mul_one]
  simp only [total,h,Fin.sum_univ_four]
  ring

private lemma mass_cube (k : Fin 2) : mass cubeRep k = 16 := by
  rw [mass,Fin.sum_univ_three,total_cube,total_cube,total_cube]
  norm_num [div_pow,Real.sq_sqrt]

lemma regular_near : ∃ δ : ℝ, 0 < δ ∧ ∀ {Y : Points 8}, dist Y cubeRep < δ → Regular Y := by
  apply Metric.eventually_nhds_iff.mp
  unfold Regular
  apply eventually_all.mpr
  intro k
  apply eventually_all.mpr
  intro a
  have ct (i : Fin 3) : Continuous (fun Y => total Y k i) := by
    unfold total row
    fun_prop
  have cm : Continuous (fun Y => mass Y k) :=
    continuous_finsetSum _ (fun i _ => (ct i).pow 2)
  have cp : ContinuousAt (fun Y => paritySq Y k a) cubeRep :=
    ((ct a).pow 2).continuousAt.div cm.continuousAt
      (show mass cubeRep k ≠ 0 by rw [mass_cube]; norm_num)
  have ht : 0 < total cubeRep k a := by rw [total_cube]; positivity
  have hp : paritySq cubeRep k a < 1/2 := by
    rw [parity_def,total_cube,mass_cube]
    norm_num [div_pow,Real.sq_sqrt]
  filter_upwards [((ct a).tendsto _).eventually (lt_mem_nhds ht),
    cp.eventually (gt_mem_nhds hp)] with Y hy hy'
  exact ⟨hy,le_of_lt hy'⟩

lemma parity_nonneg (Y : Points 8) (k a) : 0 ≤ paritySq Y k a := by
  rw [parity_def,mass]
  positivity

lemma mag_sq (Y : Points 8) (k a) : mag Y k a ^ 2 = paritySq Y k a :=
  Real.sq_sqrt (parity_nonneg _ _ _)

lemma Regular.mass_pos (h : Regular Y) (k) : 0 < mass Y k := by
  have t := (h k 0).1
  rw [mass,Fin.sum_univ_three]
  positivity

lemma Regular.parity_sum (h : Regular Y) (k) : ∑ a, paritySq Y k a = 1 := by
  simp only [parity_def,← Finset.sum_div]
  exact div_self (h.mass_pos k).ne'

lemma Regular.mag_le (h : Regular Y) (k a) : |mag Y k a| ≤ 1 := by
  nlinarith [sq_abs (mag Y k a),mag_sq Y k a,(h k a).2]

lemma Regular.total_eq (h : Regular Y) (k a) :
    total Y k a = Real.sqrt (mass Y k) * mag Y k a := by
  rw [mag,parity_def,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (h k a).1.le,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (h.mass_pos _)).ne']

lemma Regular.sum_A (h : Regular Y) : ∑ a, cubeA Y a = 0 := by
  simp only [cubeA,Finset.sum_sub_distrib,Finset.sum_add_distrib,h.parity_sum]
  norm_num

lemma Regular.sum_D (h : Regular Y) : ∑ a, cubeD Y a = 0 := by
  simp only [cubeD,Finset.sum_sub_distrib,h.parity_sum,sub_self]

lemma projected_coord (Y : Points 8) (k j a) :
    parityProjection Y (idx k j) a = cubeSigns (idx k j) a * mag Y k a := by
  have val (i : Fin 8) : parityProjection Y i a =
      cubeSigns i a * mag Y (if i.val < 4 then 0 else 1) a := by
    fin_cases a <;> rfl
  rw [val]
  have e : (if (idx k j).val < 4 then (0 : Fin 2) else 1) = k := by
    fin_cases k <;> simp [idx]
  rw [e]

lemma row_error (Y : Points 8) (k j a) :
    |row Y k j a - mag Y k a| ≤ dist Y (parityProjection Y) := by
  let i := idx k j
  have h : dist (Y i) (parityProjection Y i) ≤ dist Y (parityProjection Y) :=
    (dist_pi_le_iff dist_nonneg).mp le_rfl i
  rw [dist_eq_norm] at h
  have hi := (PiLp.norm_apply_le (Y i - parityProjection Y i) a).trans h
  rw [Real.norm_eq_abs,PiLp.sub_apply] at hi
  have hs : |cubeSigns i a| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,sign_sq,one_pow])
  have e : row Y k j a - mag Y k a = cubeSigns i a * (Y i a - parityProjection Y i a) := by
    unfold i
    rw [projected_coord,row,mul_sub,← mul_assoc,← sq,sign_sq,one_mul]
  rw [e,abs_mul,hs,one_mul]
  exact hi

end Sphere.Proofs.M575Work
