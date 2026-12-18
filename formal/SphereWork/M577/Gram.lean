import SphereWork.M577.Signed

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {u v : Vec 3} {q : ℝ}

/-- The unique unchanged sign for two distinct labels in one class. -/
def common (i j : Fin 4) : Fin 3 :=
  ![![0,0,1,2], ![0,0,2,1], ![1,2,0,0], ![2,1,0,0]] i j

def label (i : Fin 8) : Fin 4 := ⟨i.val % 4,by omega⟩
private def tint (k : Fin 2) : ℝ := if k = 0 then 1 else -1

private lemma signs (i : Fin 8) (a : Fin 3) :
    cubeSigns i a = tint (side i) * cubeSigns (index 0 (label i)) a := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns,tint,side,index,label]

private lemma signs_dot (w : Vec 3) (i j : Fin 4) :
    (∑ a, cubeSigns (index 0 i) a * cubeSigns (index 0 j) a * w a) =
      if i = j then ∑ a, w a else 2 * w (common i j) - ∑ a, w a := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three,cubeSigns,index,common] <;> ring

private lemma raw (w : Vec 3) (i j : Fin 8) :
    (∑ a, cubeSigns i a * cubeSigns j a * w a) =
      (if side i = side j then (1:ℝ) else -1) *
      (if label i = label j then ∑ a, w a else 2 * w (common (label i) (label j)) - ∑ a, w a) := by
  have col (k l) : tint k * tint l = if k = l then 1 else -1 := by
    fin_cases k <;> fin_cases l <;> norm_num [tint]
  rw [← signs_dot w,← col,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [signs i,signs j]
  ring

private lemma Pair.product (h : Pair u v q) (k l a) :
    Real.sqrt (select u v k a) * Real.sqrt (select u v l a) =
      if k = l then select u v k a else q := by
  have e : Real.sqrt (u a) * Real.sqrt (v a) = q := by
    rw [← Real.sqrt_mul (h.up a).1.le,h.uv,Real.sqrt_sq h.qp.le]
  fin_cases k <;> fin_cases l <;>
    simp [select,e,mul_comm (Real.sqrt (v a)) (Real.sqrt (u a)),
      Real.mul_self_sqrt (h.up a).1.le,Real.mul_self_sqrt (h.vp a).1.le]

def gram (u v : Vec 3) (q : ℝ) (i j : Fin 8) : ℝ :=
  if side i = side j then
    if label i = label j then 1 else 2 * select u v (side i) (common (label i) (label j)) - 1
  else if label i = label j then -3*q else q

lemma Pair.inner (h : Pair u v q) (i j : Fin 8) :
    ⟪signed u v i,signed u v j⟫ = gram u v q i j := by
  let w := fun a => if side i = side j then select u v (side i) a else q
  have e : ⟪signed u v i,signed u v j⟫ = ∑ a, cubeSigns i a * cubeSigns j a * w a := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [RCLike.inner_apply,conj_trivial,signed_coord]
    change _ = cubeSigns i a * cubeSigns j a *
      (if side i = side j then select u v (side i) a else q)
    rw [← h.product]
    ring
  rw [e,raw,gram]
  by_cases hs : side i = side j
  · simp only [w,hs,ite_true,one_mul,h.sum_select]
  · by_cases hl : label i = label j <;> simp [w,hs,hl]
    ring

private def uniform : Vec 3 := fun _ => 1/3

private lemma cube_inner (i j : Fin 8) :
    ⟪cubeRep i,cubeRep j⟫ = gram uniform uniform (1/3) i j := by
  have h : Pair uniform uniform (1/3) := by
    constructor <;> norm_num [uniform,Fin.sum_univ_three]
  have eq : cubeRep = signed uniform uniform := by
    ext r a
    rw [signed_coord]
    have u : select uniform uniform (side r) a = 1/3 := by simp [select,uniform]
    rw [u,Real.sqrt_div (by norm_num),Real.sqrt_one,mul_comm]
    fin_cases a <;> rfl
  rw [eq,h.inner]

lemma Pair.contacts (h : Pair u v q) : allCubeContacts (signed u v) q := by
  refine ⟨h.projected,?_⟩
  intro i j e
  rw [cube_inner,gram] at e
  rw [h.inner,gram]
  have val (k a) : select uniform uniform k a = 1/3 := by simp [select,uniform]
  split_ifs at e ⊢ <;> norm_num [val] at *

lemma Pair.feasible (h : Pair u v q) : centerCap q (signed u v) := by
  have max : ∀ i j, i ≠ j → ⟪signed u v i,signed u v j⟫ ≤ q := by
    intro i j ne
    rw [h.inner,gram]
    split
    next hs =>
      split
      next he =>
        have inv (k) : index (side k) (label k) = k := by fin_cases k <;> rfl
        exact (ne (by rw [← inv i,hs,he,inv])).elim
      next =>
        linarith [(h.bounds (side i) (common (label i) (label j))).2,h.qp]
    next =>
      split <;> linarith [h.qp]
  refine ⟨⟨?_,h.unit⟩,centered _ _,fun i j ij => max i j ij.ne⟩
  intro i j e
  by_contra ne
  have b := max i j ne
  rw [e,real_inner_self_eq_norm_sq,h.unit,one_pow] at b
  exact h.ql.not_ge b

end Sphere.Proofs.M577Work
