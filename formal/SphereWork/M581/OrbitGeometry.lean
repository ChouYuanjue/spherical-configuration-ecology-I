import SphereWork.M581.MultiplierAlgebra

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

structure ShapeRoots (q x y : ℝ) : Prop where
  qlow : (8:ℝ)/25 < q
  qhigh : q < 1/3
  x₀ : 0 < x
  y₀ : 0 < y
  ordered : y ≤ x
  sum : x+y = 1-3*q^2
  prod : x*y = q^2

theorem ShapeRoots.xupper {q x y : ℝ} (h : ShapeRoots q x y) : x < 1 := by
  nlinarith [h.x₀,h.y₀,h.sum,sq_nonneg q]

theorem ShapeRoots.yupper {q x y : ℝ} (h : ShapeRoots q x y) : y < 1 :=
  h.ordered.trans_lt h.xupper

theorem ShapeRoots.qpos {q x y : ℝ} (h : ShapeRoots q x y) : 0 < q := by linarith [h.qlow]

theorem ShapeRoots.flats {q x y : ℝ} (h : ShapeRoots q x y) : flatSq x * flatSq y = q^2 := by
  unfold flatSq
  nlinarith only [h.sum,h.prod]

theorem ShapeRoots.eq_roots {q x y u v : ℝ}
    (h : ShapeRoots q x y) (h' : ShapeRoots q u v) : x=u ∧ y=v := by
  have hh : (x-y)^2=(u-v)^2 := by
    calc
      _ = (x+y)^2-4*(x*y) := by ring
      _ = (u+v)^2-4*(u*v) := by rw [h.sum,h.prod,h'.sum,h'.prod]
      _ = _ := by ring
  have hd := (sq_eq_sq₀ (sub_nonneg.mpr h.ordered) (sub_nonneg.mpr h'.ordered)).mp hh
  exact ⟨by linarith [h.sum,h'.sum],by linarith [h.sum,h'.sum]⟩

def orbitHeight (x y : ℝ) (i : Fin 8) : ℝ :=
  if i.val < 4 then x else y

def cubeTag (i j : Fin 8) : ℕ :=
  if i.val % 4 = j.val % 4 then 0
  else if (i.val+j.val) % 2 = 0 then 2
  else if (i.val+j.val) % 4 = 1 then 1 else 3

def amplitudes (x : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (flatSq x), Real.sqrt (flatSq x), Real.sqrt x]

def orbitPoints (x y : ℝ) : Points 8 := fun i =>
  WithLp.toLp 2 (fun k => cubeSigns i k * amplitudes (orbitHeight x y i) k)

@[simp] theorem orbitPoints_apply (x y : ℝ) (i : Fin 8) (k : Fin 3) :
    orbitPoints x y i k = cubeSigns i k * amplitudes (orbitHeight x y i) k := rfl

theorem innerCoords (a b : E) : ⟪a,b⟫ = ∑ k : Fin 3, a k*b k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private theorem sqrt_mul_pair {a b q : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hab : a*b=q^2) : Real.sqrt a * Real.sqrt b = q := by
  rw [← Real.sqrt_mul ha,hab,Real.sqrt_sq_eq_abs,abs_of_pos hq]

def orbitGram (q x y : ℝ) (i j : Fin 8) : ℝ :=
  if i = j then 1 else
  if i.val / 4 = j.val / 4 then
    if cubeTag i j = 3 then 2*orbitHeight x y i-1 else -orbitHeight x y i
  else
    if cubeTag i j = 0 then -3*q else q

set_option maxHeartbeats 1500000 in
theorem orbit_gram (q x y : ℝ) (h : ShapeRoots q x y) (i j : Fin 8) :
    ⟪orbitPoints x y i,orbitPoints x y j⟫ = orbitGram q x y i j := by
  have ha : 0 ≤ flatSq x := by unfold flatSq; linarith [h.xupper]
  have hb : 0 ≤ flatSq y := by unfold flatSq; linarith [h.yupper]
  have hp := sqrt_mul_pair ha h.qpos h.flats
  have ht := sqrt_mul_pair h.x₀.le h.qpos h.prod
  have hp' := Real.sq_sqrt ha
  have hr' := Real.sq_sqrt hb
  have hx' := Real.sq_sqrt h.x₀.le
  have hy' := Real.sq_sqrt h.y₀.le
  rw [innerCoords, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [orbitGram,cubeTag,orbitPoints_apply,orbitHeight,cubeSigns,amplitudes] <;>
    linarith only [hp,ht,hp',hr',hx',hy',
      show flatSq x = (1-x)/2 from rfl,show flatSq y = (1-y)/2 from rfl]

theorem orbit_configuration {q x y : ℝ} (h : ShapeRoots q x y) :
    Configuration (orbitPoints x y) := by
  have hn : UnitPoints (orbitPoints x y) := by
    intro i
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [← real_inner_self_eq_norm_sq, orbit_gram _ _ _ h, orbitGram, ite_eq_left rfl, one_pow]
  refine ⟨?_,hn⟩
  intro i j he
  by_contra hn'
  have h1 : ⟪orbitPoints x y i,orbitPoints x y j⟫ = 1 := by
    rw [he,real_inner_self_eq_norm_sq,hn j,one_pow]
  rw [orbit_gram _ _ _ h,orbitGram,ite_eq_right hn'] at h1
  have hh : 0 < orbitHeight x y i ∧ orbitHeight x y i < 1 := by
    unfold orbitHeight
    split_ifs
    · exact ⟨h.x₀,h.xupper⟩
    · exact ⟨h.y₀,h.yupper⟩
  split_ifs at h1 <;> linarith [hh.1,hh.2,h.qhigh,h.qpos]

theorem orbit_active {q x y : ℝ} (h : ShapeRoots q x y) (i j : Fin 8) :
    i < j ∧ ⟪orbitPoints x y i,orbitPoints x y j⟫ = q ↔
      i.val < 4 ∧ 4 ≤ j.val ∧ cubeTag i j ≠ 0 := by
  rw [orbit_gram _ _ _ h]
  have hUx : 2*x-1 < q := by
    have hh : x < (3:ℝ)/5 := by
      by_contra! hx
      have s : x * (1-3*q^2-x) = q^2 := by rw [show 1-3*q^2-x=y by linarith [h.sum],h.prod]
      have ht : 1-3*q^2-x < (1:ℝ)/10 := by nlinarith only [hx,h.qlow,sq_nonneg (q-(8:ℝ)/25)]
      have ht' := mul_lt_mul_of_pos_left ht h.x₀
      nlinarith only [s,ht',h.xupper,h.qlow,sq_nonneg (q-(8:ℝ)/25)]
    linarith [h.qlow]
  constructor
  · rintro ⟨hil,hg⟩
    rw [orbitGram,ite_eq_right hil.ne] at hg
    by_cases hL : i.val / 4 = j.val / 4
    · rw [ite_eq_left hL,orbitHeight] at hg
      split_ifs at hg <;> (exfalso; linarith [hUx,h.ordered,h.x₀,h.y₀,h.qpos])
    · rw [ite_eq_right hL] at hg
      have hσ : cubeTag i j ≠ 0 := by
        intro hz
        rw [ite_eq_left hz] at hg
        linarith [h.qpos]
      change i.val < j.val at hil
      exact ⟨by omega,by omega,hσ⟩
  · rintro ⟨hi,hj,ht⟩
    have hij : i < j := by change i.val < j.val; omega
    have hL : i.val / 4 ≠ j.val / 4 := by omega
    exact ⟨hij,by simp only [orbitGram,ite_eq_right hij.ne,ite_eq_right hL,ite_eq_right ht]⟩

end
end Sphere.Proofs.M581Work
