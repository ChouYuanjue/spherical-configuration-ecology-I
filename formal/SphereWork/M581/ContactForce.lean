import SphereWork.M581.OrbitGeometry
import SphereWork.M581.PositiveWeights

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def sumEdges {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j

private theorem flip_upper_sum {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f j i = f i j) :
    (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) = sumEdges f := by
  rw [Finset.sum_comm]
  unfold sumEdges
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]

theorem twice_sumEdges {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f j i = f i j) :
    2*sumEdges f = ∑ i : Fin n, ∑ j : Fin n, if i=j then 0 else f i j := by
  have h := flip_upper_sum f hs
  calc
    _ = sumEdges f + (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by rw [h]; ring
    _ = _ := by
      unfold sumEdges
      simp_rw [Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h'|rfl|h'
      · simp [h', h'.ne, not_lt_of_ge h'.le]
      · simp
      · simp [h', h'.ne.symm, not_lt_of_ge h'.le]

def coordinateLM (k : Fin 3) : E →ₗ[ℝ] ℝ where
  toFun a := a k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_coord {ι : Type*} (s : Finset ι) (f : ι → E) (k : Fin 3) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k :=
  map_sum (coordinateLM k) f s

def force {n : ℕ} (X : Points n) (d : Fin n → Fin n → ℝ) (i : Fin n) : E :=
  ∑ j : Fin n, (if i = j then 0 else d i j) • X j

theorem force_balance {n : ℕ} (X v : Points n) (d : Fin n → Fin n → ℝ)
    (hs : ∀ i j, d j i = d i j) :
    sumEdges (fun i j => d i j * edgeD X v i j) = ∑ i, ⟪v i,force X d i⟫ := by
  have he (i j : Fin n) : edgeD X v j i = edgeD X v i j := by
    unfold edgeD
    rw [real_inner_comm (v j) (X i),real_inner_comm (X j) (v i),add_comm]
  have h := twice_sumEdges (fun i j => d i j * edgeD X v i j) (fun i j => by rw [hs i j,he])
  have hF (i : Fin n) : ⟪v i,force X d i⟫ =
      ∑ j : Fin n, (if i=j then 0 else d i j) * ⟪v i,X j⟫ := by
    unfold force
    simp only [inner_sum,real_inner_smul_right]
  simp_rw [hF]
  have hr :
      (∑ i : Fin n, ∑ j : Fin n, (if i=j then 0 else d i j)*⟪X i,v j⟫) =
        ∑ i : Fin n, ∑ j : Fin n, (if i=j then 0 else d i j)*⟪v i,X j⟫ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (X j) (v i),hs i j]
    simp only [eq_comm (a := j) (b := i)]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, if i=j then 0 else d i j * edgeD X v i j) =
        (∑ i : Fin n, ∑ j : Fin n, (if i=j then 0 else d i j)*⟪v i,X j⟫) +
        (∑ i : Fin n, ∑ j : Fin n, (if i=j then 0 else d i j)*⟪X i,v j⟫) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases ht : i=j <;> simp [ht,edgeD,mul_add]
  rw [hsum,hr] at h
  linarith only [h]

def orbitWeight (a b : ℝ) (i j : Fin 8) : ℝ :=
  if i.val / 4 = j.val / 4 ∨ cubeTag i j = 0 then 0 else
    if cubeTag i j = 3 then b else a

theorem cubeTag_comm (i j : Fin 8) : cubeTag i j = cubeTag j i := by
  unfold cubeTag
  simp only [eq_comm (a := i.val % 4) (b := j.val % 4),add_comm i.val j.val]

theorem orbitWeight_symm (a b : ℝ) (i j : Fin 8) :
    orbitWeight a b j i = orbitWeight a b i j := by
  unfold orbitWeight
  simp only [cubeTag_comm j i,eq_comm (a := j.val/4) (b := i.val/4)]

def orbitForce (q x y : ℝ) (f' : ℝ → ℝ) (a b : ℝ) (i : Fin 8) : E :=
  force (orbitPoints x y) (fun i j => f' (orbitGram q x y i j) + orbitWeight a b i j) i

set_option maxHeartbeats 1500000 in
theorem orbit_force_coord (q x y : ℝ) (f' : ℝ → ℝ) (a b : ℝ) (i : Fin 8) (k : Fin 3) :
    orbitForce q x y f' a b i k =
      cubeSigns i k *
        ((if k=2 then f' (2*orbitHeight x y i-1) - 2*f' (-orbitHeight x y i)
            else -f' (2*orbitHeight x y i-1)) * amplitudes (orbitHeight x y i) k +
         (if k=2 then f' q - f' (-3*q) + 2*a-b else f' q - f' (-3*q)+b) *
           amplitudes (if i.val < 4 then y else x) k) := by
  unfold orbitForce force
  rw [sum_coord]
  fin_cases i <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ,PiLp.smul_apply,orbitGram,orbitWeight,cubeTag,
      orbitPoints_apply,orbitHeight,cubeSigns,amplitudes] <;> ring

private theorem combined_response (q c P T L H : ℝ)
    (hq : q ≠ 0) (hc : c ≠ 0) (hb : flatSq c ≠ 0)
    (he : c*P-flatSq c*T = sourceTerm q c (H-L)) :
    H-2*L+T*q/c = -H+P*q/flatSq c := by
  have hh : T*q/c-P*q/flatSq c =
      -(q/(flatSq c*c))*(c*P-flatSq c*T) := by field_simp [hc,hb]; ring
  rw [he,sourceTerm] at hh
  have hs : -(q/(flatSq c*c))*(2/q*flatSq c*c*(H-L)) = -2*(H-L) := by
    field_simp [hq,hc,hb]
  rw [hs] at hh
  linarith only [hh]

private theorem convert_amplitude {x y q : ℝ} (hx : 0 < x)
    (hq : 0 < q) (h : x*y=q^2) (t : ℝ) :
    t*Real.sqrt y = (t*q/x)*Real.sqrt x := by
  have hp : Real.sqrt x * Real.sqrt y = q := by
    rw [← Real.sqrt_mul hx.le,h,Real.sqrt_sq_eq_abs,abs_of_pos hq]
  have hxx := Real.sq_sqrt hx.le
  field_simp [hx.ne']; linear_combination (t*Real.sqrt x)*hp - (t*Real.sqrt y)*hxx

theorem orbit_force_radial {q x y : ℝ} (h : ShapeRoots q x y) (hxy : x ≠ y) (s : ℝ)
    (i : Fin 8) :
    let a := weightFlat q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
    let b := weightTall q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
    ∃ r : ℝ, orbitForce q x y (atomDeriv s) a b i = r • orbitPoints x y i := by
  intro a b
  let p := coeffXY q x y (orbitDiff s x) (orbitDiff s y)
  let t := coeffZ q x y (orbitDiff s x) (orbitDiff s y)
  let c := orbitHeight x y i
  let c' := if i.val < 4 then y else x
  have hmain := coeff_equations q x y (orbitDiff s x) (orbitDiff s y) hxy
  have hcc : c*p-flatSq c*t = sourceTerm q c (orbitDiff s c) := by
    dsimp only [c,orbitHeight,p,t]
    split_ifs
    · exact hmain.1
    · exact hmain.2
  have hc : 0 < c := by dsimp only [c,orbitHeight]; split_ifs <;> first | exact h.x₀ | exact h.y₀
  have hbc : 0 < flatSq c := by
    unfold flatSq
    dsimp only [c,orbitHeight]
    split_ifs <;> linarith [h.xupper,h.yupper]
  have hpair : c*c' = q^2 := by
    dsimp only [c,c',orbitHeight]
    split_ifs <;> simpa only [mul_comm] using h.prod
  have hpair' : flatSq c * flatSq c' = q^2 := by
    dsimp only [c,c',orbitHeight]
    split_ifs <;> simpa only [mul_comm] using h.flats
  have hd := contact_coeffs q x y (orbitDiff s x) (orbitDiff s y) (edgeDiff s q)
  change edgeDiff s q + b = p ∧ edgeDiff s q + 2*a-b=t at hd
  have he := combined_response q c p t (atomDeriv s (-c)) (atomDeriv s (2*c-1))
    h.qpos.ne' hc.ne' hbc.ne' hcc
  refine ⟨-atomDeriv s (2*c-1)+p*q/flatSq c,?_⟩
  apply PiLp.ext
  intro k
  rw [orbit_force_coord]
  change cubeSigns i k*((if k=2 then atomDeriv s (2*c-1)-2*atomDeriv s (-c)
      else -atomDeriv s (2*c-1)) * amplitudes c k +
    (if k=2 then edgeDiff s q + 2*a-b else edgeDiff s q+b)*amplitudes c' k) =
      (-atomDeriv s (2*c-1)+p*q/flatSq c) * (cubeSigns i k*amplitudes c k)
  rw [hd.1,hd.2]
  fin_cases k <;> norm_num [amplitudes]
  · rw [convert_amplitude hbc h.qpos hpair' p]; ring
  · rw [convert_amplitude hbc h.qpos hpair' p]; ring
  · rw [convert_amplitude hc h.qpos hpair t]
    rw [show cubeSigns i 2 * ((atomDeriv s (2*c-1)-2*atomDeriv s (-c))*Real.sqrt c +
      t*q/c*Real.sqrt c) = cubeSigns i 2 *
        ((atomDeriv s (2*c-1)-2*atomDeriv s (-c)+t*q/c)*Real.sqrt c) by ring,he]
    ring

end
end Sphere.Proofs.M581Work
