import SphereWork.M581.OrbitAlignment
import SphereWork.M581.ContactForce

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

def rate (x a : ℝ) : Fin 3 → ℝ :=
  ![-a/(4*flatSq x),-a/(4*flatSq x),a/(2*x)]

def orbitVelocity (x y a b : ℝ) : Points 8 := fun i =>
  WithLp.toLp 2 (fun k => orbitPoints x y i k * rate (orbitHeight x y i) (orbitHeight a b i) k)

@[simp] theorem velocity_apply (x y a b : ℝ) (i : Fin 8) (k : Fin 3) :
    orbitVelocity x y a b i k = orbitPoints x y i k *
      rate (orbitHeight x y i) (orbitHeight a b i) k := rfl

theorem flat_pos {x : ℝ} (hx : x < 1) : 0 < flatSq x := by unfold flatSq; linarith

theorem velocity_tangent {q x y : ℝ} (h : ShapeRoots q x y) (a b : ℝ) :
    Tangent (orbitPoints x y) (orbitVelocity x y a b) := by
  intro i
  let c := orbitHeight x y i
  have hc : 0 < c ∧ c < 1 := by
    unfold c orbitHeight
    split_ifs
    · exact ⟨h.x₀,h.xupper⟩
    · exact ⟨h.y₀,h.yupper⟩
  have he (k : Fin 3) : orbitPoints x y i k * orbitVelocity x y a b i k =
      amplitudes c k ^ 2 * rate c (orbitHeight a b i) k := by
    rw [velocity_apply,orbitPoints_apply]
    change _ * (_ * rate c _ k) = _
    unfold c
    rcases cubeSign_isSign i k with he|he <;> rw [he] <;> ring
  rw [innerCoords]
  simp only [he,Fin.sum_univ_three]
  have hf := flat_pos hc.2
  simp [amplitudes,rate,Real.sq_sqrt hf.le,Real.sq_sqrt hc.1.le]
  field_simp [hc.1.ne',hf.ne']
  ring

set_option maxHeartbeats 1200000 in
theorem velocity_centered (x y a b : ℝ) : Centered (orbitVelocity x y a b) := by
  apply PiLp.ext
  intro k
  rw [sum_coord]
  fin_cases k <;> simp [Fin.sum_univ_succ,velocity_apply,orbitHeight,cubeSigns]

set_option maxHeartbeats 1600000 in
theorem cross_signs (i j : Fin 8) (hi : i.val < 4) (hj : 4 ≤ j.val)
    (ht : cubeTag i j ≠ 0) :
    (cubeSigns i 0 * cubeSigns j 0 + cubeSigns i 1 * cubeSigns j 1 =
      if cubeTag i j = 3 then 2 else 0) ∧
    (cubeSigns i 2 * cubeSigns j 2 = if cubeTag i j = 3 then -1 else 1) := by
  revert hi hj ht
  fin_cases i <;> fin_cases j <;> norm_num [cubeSigns,cubeTag]

private theorem amp_prod {q x y : ℝ} (h : ShapeRoots q x y) (k : Fin 3) :
    amplitudes x k * amplitudes y k = q := by
  have h1 : Real.sqrt x * Real.sqrt y = q := by
    rw [← Real.sqrt_mul h.x₀.le,h.prod,Real.sqrt_sq_eq_abs,abs_of_pos h.qpos]
  have h2 : Real.sqrt (flatSq x) * Real.sqrt (flatSq y) = q := by
    rw [← Real.sqrt_mul (flat_pos h.xupper).le,h.flats,Real.sqrt_sq_eq_abs,abs_of_pos h.qpos]
  fin_cases k
  · exact h2
  · exact h2
  · exact h1

theorem velocity_contact {q x y : ℝ} (h : ShapeRoots q x y) (a b : ℝ) (i j : Fin 8)
    (hi : i.val < 4) (hj : 4 ≤ j.val) (ht : cubeTag i j ≠ 0) :
    edgeD (orbitPoints x y) (orbitVelocity x y a b) i j =
      if cubeTag i j = 3 then -(q/2)*(a/flatSq x+b/flatSq y) - (q/2)*(a/x+b/y) else (q/2)*(a/x+b/y) := by
  have he (k : Fin 3) : orbitVelocity x y a b i k * orbitPoints x y j k +
      orbitPoints x y i k * orbitVelocity x y a b j k =
      cubeSigns i k * cubeSigns j k * q * (rate x a k + rate y b k) := by
    simp only [velocity_apply,orbitPoints_apply,orbitHeight,ite_eq_left hi,ite_eq_right (not_lt.mpr hj)]
    rw [← amp_prod h k]
    ring
  rw [edgeD,innerCoords,innerCoords,← Finset.sum_add_distrib,Fin.sum_univ_three,he,he,he]
  obtain ⟨h₁,h₂⟩ := cross_signs i j hi hj ht
  have e₁ : rate x a 1 = rate x a 0 := rfl
  have e₂ : rate y b 1 = rate y b 0 := rfl
  rw [e₁,e₂,← add_mul,← add_mul,h₁,h₂]
  split_ifs <;> simp [rate] <;> ring

def weight (X : Points 8) (q : ℝ) (y : Points 8) (i j : Fin 8) : ℝ :=
  if ⟪X i,X j⟫ = q then Real.exp (edgeD X y i j) else 0

theorem weight_symm (X : Points 8) (q : ℝ) (y : Points 8) (i j : Fin 8) :
    weight X q y j i = weight X q y i j := by
  unfold weight edgeD
  rw [real_inner_comm (X j) (X i),real_inner_comm (y j) (X i),real_inner_comm (X j) (y i),
    add_comm]

/- The vertical contact derivative is the sum of the horizontal-coordinate
   contribution and the negative of the horizontal contact derivative.
   Prescribing log m + log l for the first contribution therefore gives
   log m on vertical edges and log l on the other eight edges. -/
theorem log_witness {q x y : ℝ} (h : ShapeRoots q x y) (hxy : x ≠ y)
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    ∃ u, Tangent (orbitPoints x y) u ∧ Centered u ∧
      ∀ i j, weight (orbitPoints x y) q u i j = orbitWeight l m i j := by
  obtain ⟨a,b,hs,ht⟩ := solve_contact_derivatives q x y (Real.log m + Real.log l) (Real.log l)
    h.qpos.ne' hxy h.x₀.ne' h.y₀.ne' (flat_pos h.xupper).ne' (flat_pos h.yupper).ne'
  let u := orbitVelocity x y a b
  refine ⟨u,velocity_tangent h a b,velocity_centered x y a b,?_⟩
  have upper (i j : Fin 8) (hij : i < j) :
      weight (orbitPoints x y) q u i j = orbitWeight l m i j := by
    by_cases he : ⟪orbitPoints x y i,orbitPoints x y j⟫ = q
    · obtain ⟨hi,hj,hh⟩ := (orbit_active h i j).mp ⟨hij,he⟩
      have hd : i.val/4 ≠ j.val/4 := by omega
      simp only [weight,ite_eq_left he,u,velocity_contact h a b i j hi hj hh,orbitWeight,
        ite_eq_right (not_or.mpr ⟨hd,hh⟩),hs,ht,add_sub_cancel_right]
      split_ifs <;> simp [Real.exp_log hl,Real.exp_log hm]
    · have hh : i.val / 4 = j.val / 4 ∨ cubeTag i j = 0 := by
        by_contra! hb
        exact he ((orbit_active h i j).mpr ⟨by omega,by omega,hb.2⟩).2
      simp only [weight,ite_eq_right he,orbitWeight,ite_eq_left hh]
  intro i j
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · exact upper i j hlt
  · have hu := (orbit_configuration h).2 i
    have hq : (1:ℝ) ≠ q := by linarith [h.qhigh]
    simp [weight,orbitWeight,hu,hq]
  · rw [weight_symm _ _ _ j i,orbitWeight_symm _ _ j i]
    exact upper j i hgt

end
end Sphere.Proofs.M581Work
