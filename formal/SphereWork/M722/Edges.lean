import SphereTasks.Part7

namespace Sphere.Work.M722
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
noncomputable section

lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁*x₂+y₁*y₂+z₁*z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, xyz]
  <;> ring

lemma rim_sq {a : ℝ} (ha : a^2 ≤ 1) : rimRadius a ^ 2 = 1-a^2 :=
  Real.sq_sqrt (sub_nonneg.mpr ha)

def L0 (a b : ℝ) := rimRadius a * rimRadius b - a*b
def R0 (u v : ℝ) := L0 u v
def P0 (a u : ℝ) := a*u
def Q0 (b v : ℝ) := b*v
def L (a b z : ℝ) := rimRadius a * rimRadius b - a*b*Real.cos z
def R (u v x y : ℝ) := R0 u v * Real.cos (y-x)
def P (a u x : ℝ) := P0 a u * Real.cos x
def Q (b v y z : ℝ) := Q0 b v * Real.cos (z-y)
def Rdev (u v x y : ℝ) := (u*rimRadius v+v*rimRadius u)*Real.sin (y-x)
def Pdev (a u x : ℝ) := a*rimRadius u*Real.sin x
def Qdev (b v y z : ℝ) := b*rimRadius v*Real.sin (z-y)

def edgeVals (a b u v x y z : ℝ) : Fin 12 → ℝ :=
  ![L a b z, L a b z, R u v x y - Rdev u v x y, R u v x y + Rdev u v x y,
    P a u x - Pdev a u x, P a u x - Pdev a u x, P a u x + Pdev a u x,
    P a u x + Pdev a u x, Q b v y z - Qdev b v y z, Q b v y z - Qdev b v y z,
    Q b v y z + Qdev b v y z, Q b v y z + Qdev b v y z]

private def edgeFrom : Fin 12 → Fin 8 := ![0,1,4,5,0,1,0,1,2,3,2,3]
private def edgeTo : Fin 12 → Fin 8 := ![2,3,6,7,4,4,5,5,6,6,7,7]

def explicitCube (a b u v x y z : ℝ) : Points 8 :=
  ![xyz a 0 (rimRadius a), xyz a 0 (-rimRadius a),
    xyz (-b*Real.cos z) (-b*Real.sin z) (rimRadius b),
    xyz (-b*Real.cos z) (-b*Real.sin z) (-rimRadius b),
    xyz (u*Real.cos x-rimRadius u*Real.sin x) (u*Real.sin x+rimRadius u*Real.cos x) 0,
    xyz (u*Real.cos x+rimRadius u*Real.sin x) (u*Real.sin x-rimRadius u*Real.cos x) 0,
    xyz (-v*Real.cos y-rimRadius v*Real.sin y) (-v*Real.sin y+rimRadius v*Real.cos y) 0,
    xyz (-v*Real.cos y+rimRadius v*Real.sin y) (-v*Real.sin y-rimRadius v*Real.cos y) 0]

lemma fourFixed_explicit (a b u v x y z : ℝ) :
    fourFixed a b u v x y z = explicitCube a b u v x y z := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [fourFixed, explicitCube, turn, xyz] <;> ring

set_option maxHeartbeats 1500000 in
private theorem actual_edge (a b u v x y z : ℝ) (i : Fin 12) :
    edgeVals a b u v x y z i =
      ⟪fourFixed a b u v x y z (edgeFrom i), fourFixed a b u v x y z (edgeTo i)⟫ := by
  rw [fourFixed_explicit]
  fin_cases i <;>
    simp [edgeVals, edgeFrom, edgeTo, explicitCube, inner_xyz, L,R,R0,L0,P,P0,Q,Q0,Rdev,Pdev,Qdev,
      Real.sin_sub, Real.cos_sub] <;> ring

lemma unit_fourFixed (a b u v x y z : ℝ)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) (i : Fin 8) :
    ‖fourFixed a b u v x y z i‖ = 1 := by
  have ha' := rim_sq ha
  have hb' := rim_sq hb
  have hu' := rim_sq hu
  have hv' := rim_sq hv
  have hx : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq x]
  have hy : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq y]
  have hz : Real.cos z ^ 2 + Real.sin z ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq z]
  have hs : ‖fourFixed a b u v x y z i‖ ^ 2 = 1 := by
    rw [fourFixed_explicit, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [explicitCube, xyz, mul_pow, sq_abs] <;>
      first
      | linear_combination ha'
      | linear_combination b^2 * hz + hb'
      | linear_combination (u^2 + rimRadius u^2)*hx + hu'
      | linear_combination (v^2 + rimRadius v^2)*hy + hv'
  nlinarith [norm_nonneg (fourFixed a b u v x y z i)]

lemma edge_nonnegative {X : Points 8} (hX : ∀ i, ‖X i‖ = 1) (i j : Fin 8) :
    0 ≤ 1 + ⟪X i, X j⟫ := by
  have h := abs_real_inner_le_norm (X i) (X j)
  rw [hX i,hX j,one_mul] at h
  linarith [(abs_le.mp h).1]

lemma edgeVals_nonnegative (a b u v x y z : ℝ)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) (i : Fin 12) :
    0 ≤ 1 + edgeVals a b u v x y z i := by
  rw [actual_edge]
  exact edge_nonnegative (unit_fourFixed a b u v x y z ha hb hu hv) _ _

-- Pair enumeration is adapted from our M540 (84719c7dbe9b1ec280ba72785d98768743e6dfb7).
private lemma sum_pairs_eight (F : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) = F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 1 7 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7 + F 3 4 + F 3 5 + F 3 6 + F 3 7 + F 4 5 + F 4 6 + F 4 7 + F 5 6 + F 5 7 + F 6 7 := by
  simp only [Fin.sum_univ_eight,Finset.sum_filter,Fin.lt_def,Fin.isValue,
    Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl,show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl,show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num; ring

set_option maxHeartbeats 3000000 in
theorem edgeVals_sum_le (a b u v x y z : ℝ)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) (n : ℕ) :
    (∑ i, (1 + edgeVals a b u v x y z i)^n) ≤ shiftSum (fourFixed a b u v x y z) n := by
  let X := fourFixed a b u v x y z
  let F : Fin 8 → Fin 8 → ℝ := fun i j => (1 + ⟪X i,X j⟫)^n
  have hF (i j : Fin 8) : 0 ≤ F i j :=
    pow_nonneg (edge_nonnegative (unit_fourFixed a b u v x y z ha hb hu hv) i j) n
  have hs : (∑ i, (1 + edgeVals a b u v x y z i)^n) =
      F 0 2 + F 1 3 + F 4 6 + F 5 7 + F 0 4 + F 1 4 + F 0 5 + F 1 5 +
        F 2 6 + F 3 6 + F 2 7 + F 3 7 := by
    norm_num [actual_edge, X, F, Fin.sum_univ_succ, edgeFrom, edgeTo] <;> ring
  rw [hs]
  change _ ≤ ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j
  rw [sum_pairs_eight]
  linarith [hF 0 1, hF 0 3, hF 0 6, hF 0 7, hF 1 2, hF 1 6, hF 1 7, hF 2 3,
    hF 2 4, hF 2 5, hF 3 4, hF 3 5, hF 4 5, hF 4 7, hF 5 6, hF 6 7]

def ell (a b : ℝ) := a^2+b^2-2/3
def nprime (b u v x y z : ℝ) :=
  ell u v + (1-2*u^2)*Real.sin x^2 + (1-2*v^2)*Real.sin y^2-b^2*Real.sin z^2
def heightLin (a b u v x y z : ℝ) := 1/3 - (ell a b + nprime b u v x y z)/4

private def diag (X : Points 8) (j : Fin 3) : ℝ := ∑ i, X i j * X i j

private theorem cube_diagonal (a b u v x y z : ℝ)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) :
    let X := fourFixed a b u v x y z
    diag X 0 = 8/3+2*(ell a b+nprime b u v x y z) ∧
    diag X 1 = 8/3-2*nprime b u v x y z ∧ diag X 2 = 8/3-2*ell a b := by
  dsimp only
  rw [fourFixed_explicit]
  have hc (t : ℝ) : Real.cos t^2 = 1 - Real.sin t^2 := by linarith [Real.sin_sq_add_cos_sq t]
  have hu' := rim_sq hu
  have hv' := rim_sq hv
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = 2*a^2+2*b^2*Real.cos z^2+2*u^2*Real.cos x^2+2*v^2*Real.cos y^2+
            2*rimRadius u^2*Real.sin x^2+2*rimRadius v^2*Real.sin y^2 := by
        simp [diag, explicitCube, xyz, Fin.sum_univ_eight] <;> ring
      _ = _ := by rw [hc z,hc x,hc y,hu',hv']; unfold nprime ell; ring
  · calc
      _ = 2*b^2*Real.sin z^2+2*u^2*Real.sin x^2+2*v^2*Real.sin y^2+
            2*rimRadius u^2*Real.cos x^2+2*rimRadius v^2*Real.cos y^2 := by
        simp [diag, explicitCube, xyz, Fin.sum_univ_eight] <;> ring
      _ = _ := by rw [hc x,hc y,hu',hv']; unfold nprime ell; ring
  · have hzz : diag (explicitCube a b u v x y z) 2 = 2*rimRadius a^2+2*rimRadius b^2 := by
      simp [diag, explicitCube, xyz, Fin.sum_univ_eight] <;> ring
    rw [hzz, rim_sq ha, rim_sq hb]
    unfold ell
    ring

private theorem frame_diag_bound (X : Points 8) (p q : ℝ)
    (h₀ : diag X 0 = 8/3+2*(p+q)) (h₁ : diag X 1 = 8/3-2*q)
    (h₂ : diag X 2 = 8/3-2*p) : 6*(p+q)^2 ≤ frameError X := by
  let A (i j : Fin 3) : ℝ :=
    (∑ k, X k i * X k j) - (if i=j then (8:ℝ)/3 else 0)
  change 6*(p+q)^2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2
  have d₀ : A 0 0 = 2*(p+q) := by simpa [A,diag] using sub_eq_iff_eq_add.mpr (by linarith [h₀] : diag X 0 = 2*(p+q)+8/3)
  have d₁ : A 1 1 = -2*q := by simpa [A,diag] using sub_eq_iff_eq_add.mpr (by linarith [h₁] : diag X 1 = -2*q+8/3)
  have d₂ : A 2 2 = -2*p := by simpa [A,diag] using sub_eq_iff_eq_add.mpr (by linarith [h₂] : diag X 2 = -2*p+8/3)
  simp only [Fin.sum_univ_three, d₀,d₁,d₂]
  nlinarith [sq_nonneg (p-q), sq_nonneg (A 0 1), sq_nonneg (A 0 2),
    sq_nonneg (A 1 0), sq_nonneg (A 1 2), sq_nonneg (A 2 0), sq_nonneg (A 2 1)]

theorem innerHeight_le_heightLin (a b u v x y z : ℝ)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) :
    innerHeight (fourFixed a b u v x y z) ≤ heightLin a b u v x y z := by
  obtain ⟨h₀,h₁,h₂⟩ := cube_diagonal a b u v x y z ha hb hu hv
  have hf := frame_diag_bound _ _ _ h₀ h₁ h₂
  let s := ell a b + nprime b u v x y z
  let X := fourFixed a b u v x y z
  change 6*s^2 ≤ frameError X at hf
  have he : (s/4)^2 ≤ (‖∑ i, X i‖^2 + frameError X)/96 := by
    nlinarith [sq_nonneg ‖∑ i, X i‖]
  have hs := Real.le_sqrt_of_sq_le he
  change 1/3-Real.sqrt ((‖∑ i, X i‖^2+frameError X)/96) ≤ 1/3-s/4
  linarith

end
end Sphere.Work.M722
