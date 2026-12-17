import SphereTasks.Part1A
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks

open MeasureTheory
namespace M107Work
open Real
noncomputable section

private def point (t a : ℝ) : E := xyz (sin t*cos a) (sin t*sin a) (cos t)
private theorem sphere_coords {x : E} (h : ‖x‖ = 1) :
    x = point (arccos (x 2)) (Complex.arg ⟨x 0,x 1⟩) := by
  have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h' := EuclideanSpace.norm_sq_eq x
    rw [h] at h'
    simp [Fin.sum_univ_succ] at h'
    linarith
  have hz : cos (arccos (x 2)) = x 2 :=
    cos_arccos (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])
      (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])
  let z : ℂ := ⟨x 0,x 1⟩
  have hs : sin (arccos (x 2)) = ‖z‖ := by
    rw [sin_arccos,Complex.norm_def,Complex.normSq_apply]
    congr 1
    change 1 - x 2 ^ 2 = x 0 * x 0 + x 1 * x 1
    nlinarith
  unfold point
  rw [hz,hs]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm
  · rfl

private theorem point_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t a : V → ℝ} (ht : Differentiable ℝ t) (ha : Differentiable ℝ a) :
    Differentiable ℝ (fun x => point (t x) (a x)) := by
  apply (differentiable_piLp 2).mpr
  intro i
  fin_cases i <;> simp [point,xyz] <;> fun_prop

private theorem shape_lipschitz {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)


private def spin (c s : ℝ) : E →ₗ[ℝ] E where
  toFun p := xyz (c*p 0 - s*p 1) (s*p 0 + c*p 1) (p 2)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

private theorem frame (c s : ℝ) (h : c^2+s^2=1) :
    ∃ Q : O, ∀ x y z, Q (xyz x y z) = xyz (c*x-s*y) (s*x+c*y) z := by
  have isom : ∀ x : E, ‖spin c s x‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [spin,xyz,Fin.sum_univ_succ]
    linear_combination (x 0 ^ 2+x 1 ^ 2)*h
  let R : E →ₗᵢ[ℝ] E := ⟨spin c s,isom⟩
  exact ⟨R.toLinearIsometryEquiv rfl,fun _ _ _ => rfl⟩


/-- In the mirror case switch the last two coordinates first. The two groups
    then both commute with every horizontal rotation. -/
private def swap : E →ₗ[ℝ] E where
  toFun x := xyz (x 0) (x 2) (x 1)
  map_add' x y := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_smul' a x := by apply PiLp.ext; intro i; fin_cases i <;> rfl

private def swapIso : O :=
  let U : E →ₗᵢ[ℝ] E := ⟨swap,fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [swap,xyz,Fin.sum_univ_succ,add_comm]⟩
  U.toLinearIsometryEquiv rfl

private def group (m : Bool) := if m then Cs else C2
private def base (m : Bool) : O := if m then swapIso else LinearIsometryEquiv.refl ℝ E

private def flip (m : Bool) (x : E) :=
  if m then xyz (x 0) (x 1) (-x 2) else xyz (-x 0) (-x 1) (x 2)

private lemma coords (x : E) : x = xyz (x 0) (x 1) (x 2) := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

private lemma actions (m : Bool) (x : E) :
    ∀ y ∈ orbit (group m) x, base m y = base m x ∨ base m y = flip m (base m x) := by
  cases m
  · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    fin_cases j
    · left; simpa [turn,base] using (coords x).symm
    · right; simp [turn,base,flip]
  · rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    rcases hs with rfl|rfl
    · left; exact congrArg (base true) (by simpa [turn] using (coords x).symm)
    · right
      change swap (turn 0 (-1) 1 x) = flip true (swap x)
      simp [swap,turn,flip,xyz]

private lemma fixed (m : Bool) (x : E) (h : (orbit (group m) x).ncard = 1) :
    flip m (base m x) = base m x := by
  obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp h
  have same (f g : E → E) (hf : f ∈ group m) (hg : g ∈ group m) : f x = g x := by
    have h₁ : f x ∈ orbit (group m) x := ⟨f,hf,rfl⟩
    have h₂ : g x ∈ orbit (group m) x := ⟨g,hg,rfl⟩
    rw [hz,Set.mem_singleton_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  cases m
  · have e := same (turn π 1 1) (turn 0 1 1)
      ⟨(1:Fin 2),by simp⟩ ⟨(0:Fin 2),by simp⟩
    simpa [turn,flip,base,(coords x).symm] using e
  · have e := congrArg (fun y : E => y 1) (same (turn 0 (-1) 1) (turn 0 1 1)
      ⟨-1,Or.inr rfl,rfl⟩ ⟨1,Or.inl rfl,rfl⟩)
    simp [turn,xyz] at e
    change flip true (swap x) = swap x
    simp [flip,swap,xyz,e]

private lemma normalize (m : Bool) (a : ℝ) :
    ∃ Q : O, (∀ u b, Q (point u b) = point u (b-a)) ∧
      (∀ x, Q (flip m x) = flip m (Q x)) := by
  obtain ⟨Q,hQ⟩ := frame (cos a) (-sin a) (by rw [neg_sq,cos_sq_add_sin_sq])
  refine ⟨Q,?_,?_⟩
  · intro u b
    rw [point,point,hQ,cos_sub,sin_sub]
    congr 1 <;> ring
  · intro x
    have e : Q x = xyz (cos a*x 0 - -sin a*x 1) (-sin a*x 0+cos a*x 1) (x 2) :=
      (congrArg Q (coords x)).trans (hQ _ _ _)
    cases m <;> simp only [flip,Bool.false_eq_true,↓reduceIte,hQ,e] <;>
      simp [xyz]; constructor <;> ring

private abbrev Ang (m : Bool) (L : List ℕ) (o : Fin L.length) :=
  {i : Fin L.length // i ≠ o ∧ (m = true ∨ L.get i ≠ 1)}
private abbrev Lat (L : List ℕ) := {i : Fin L.length // L.get i ≠ 1}
private abbrev Params (m : Bool) (L : List ℕ) (o : Fin L.length) :=
  (Ang m L o → ℝ) × (Lat L → ℝ)

variable {m : Bool} {L : List ℕ} {o : Fin L.length}

private def az (i : Fin L.length) (p : Params m L o) :=
  if h : i ≠ o ∧ (m = true ∨ L.get i ≠ 1) then p.1 ⟨i,h⟩ else 0

private def chart (i : Fin L.length) (b : Bool) (p : Params m L o) : E :=
  if h : L.get i = 1 then
    if m then point (π/2) (az i p) else xyz 0 0 (if b then 1 else -1)
  else point (p.2 ⟨i,h⟩) (az i p)

private def emit (j : Fin L.length × Bool × Bool) (p : Params m L o) :=
  if j.2.2 then flip m (chart j.1 j.2.1 p) else chart j.1 j.2.1 p

private lemma chart_diff (i : Fin L.length) (b : Bool) :
    Differentiable ℝ (fun p : Params m L o => chart i b p) := by
  have hd : Differentiable ℝ (fun p : Params m L o => az i p) := by
    unfold az
    split_ifs <;> fun_prop
  unfold chart
  split_ifs <;> first | apply point_diff _ hd; fun_prop | exact differentiable_const _

private lemma emit_diff (j : Fin L.length × Bool × Bool) :
    Differentiable ℝ (fun p : Params m L o => emit j p) := by
  have hd : Differentiable ℝ (fun p : Params m L o => chart j.1 j.2.1 p) := chart_diff _ _
  have hf : Differentiable ℝ (flip m) := by
    apply (differentiable_piLp 2).mpr
    intro i
    have aux (k : Fin 3) : Differentiable ℝ (fun v : E => v k) :=
      (differentiable_piLp 2).mp (show Differentiable ℝ (fun v : E => v) from
        differentiable_id) k
    cases m <;> fin_cases i <;> simp [flip,xyz] <;>
      first | exact aux _ | exact (aux _).neg
  unfold emit
  split_ifs
  · exact hf.comp hd
  · exact hd

private def bearing (x : E) := Complex.arg ⟨x 0,x 1⟩

private lemma represent (m : Bool) (L : List ℕ) (o : Fin L.length) (P : Fin L.length → E)
    (hu : ∀ i, ‖P i‖ = 1) (hc : ∀ i, (orbit (group m) (P i)).ncard = L.get i) :
    ∃ (Q : O) (p : Params m L o), ∀ i, ∀ y ∈ orbit (group m) (P i),
      ∃ j : Fin L.length × Bool × Bool, Q y = emit j p := by
  let Z := fun i => base m (P i)
  let a := bearing (Z o)
  obtain ⟨Q,hQ,hf⟩ := normalize m a
  let p : Params m L o := (fun i => bearing (Z i.val)-a,fun i => arccos (Z i.val 2))
  have azimuth (i : Fin L.length) (h : m = true ∨ L.get i ≠ 1) :
      az i p = bearing (Z i)-a := by
    by_cases hi : i = o
    · subst i; simp [az,a]
    · rw [az,dite_eq_left ⟨hi,h⟩]
  have eq (i : Fin L.length) : Q (Z i) = point (arccos (Z i 2)) (bearing (Z i)-a) :=
    (congrArg Q (sphere_coords (x := Z i) (((base m).norm_map _).trans (hu i)))).trans
      (hQ _ _)
  have choice (i : Fin L.length) : ∃ b, Q (Z i) = chart i b p := by
    by_cases hi : L.get i = 1
    · have fix : flip m (Z i) = Z i := fixed m _ ((hc i).trans hi)
      have fix' : flip m (Q (Z i)) = Q (Z i) := by rw [←hf,fix]
      cases m
      · let x := Q (Z i)
        have hx : ‖x‖ = 1 := (Q.norm_map _).trans (((base false).norm_map _).trans (hu i))
        have hx₀ : x 0 = 0 := by
          have e : -x 0 = x 0 := congrArg (fun y : E => y 0) fix'
          linarith
        have hx₁ : x 1 = 0 := by
          have e : -x 1 = x 1 := congrArg (fun y : E => y 1) fix'
          linarith
        have hc := EuclideanSpace.norm_sq_eq x
        rw [hx] at hc
        simp [Fin.sum_univ_three,hx₀,hx₁] at hc
        have he : (x 2-1)*(x 2+1) = 0 := by nlinarith
        have z := coords x
        rw [hx₀,hx₁] at z
        rcases mul_eq_zero.mp he with h|h
        · refine ⟨true,?_⟩
          rw [sub_eq_zero.mp h] at z
          rw [chart,dite_eq_left hi]
          exact z
        · refine ⟨false,?_⟩
          rw [show x 2 = -1 by linarith] at z
          rw [chart,dite_eq_left hi]
          exact z
      · have hz : Z i 2 = 0 := by
          have e : -Z i 2 = Z i 2 := congrArg (fun y : E => y 2) fix
          linarith
        refine ⟨true,?_⟩
        rw [chart,dite_eq_left hi,ite_eq_left rfl,azimuth i (Or.inl rfl),eq,hz,arccos_zero]
    · refine ⟨false,?_⟩
      rw [chart,dite_eq_right hi,azimuth i (Or.inr hi),eq]
  refine ⟨(base m).trans Q,p,fun i y hy => ?_⟩
  obtain ⟨b,hb⟩ := choice i
  rw [LinearIsometryEquiv.trans_apply]
  rcases actions m _ y hy with e|e
  · exact ⟨(i,b,false),by rw [e]; exact hb⟩
  · refine ⟨(i,b,true),?_⟩
    rw [e,hf]
    exact congrArg (flip m) hb

/-- The free angles are one per non-axial representative, less the
    common spin; in addition each pair has a free latitude. -/
private lemma upper (hM102 : M102) (n : ℕ) (m : Bool) (L : List ℕ) (o : Fin L.length)
    (d : ℕ) (hd : Fintype.card (Ang m L o) + Fintype.card (Lat L) = d) :
    UpperDim n (group m) L d := by
  let J := Fin n → Fin L.length × Bool × Bool
  let D := fun j : J => fun p : Params m L o => fun i => emit (j i) p
  have cover : Shapes (fun X : Points n => HasType X (group m) L) ⊆
      ⋃ j : J, shape '' Set.range (D j) := by
    rintro _ ⟨X,hx,ht,rfl⟩
    obtain ⟨Q,hQ⟩ := ht.1
    let Y : Points n := fun i => Q (X i)
    have sh : shape Y = shape X :=
      (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩
    have ho := ((hM102.1 n X Y sh.symm (group m) L).mp ht).2
    change FullGroup Y = group m at hQ
    rw [hQ] at ho
    obtain ⟨P,hP,all⟩ := ho
    have hp (i) : ‖P i‖ = 1 := by
      obtain ⟨j,hj⟩ := (hP i).1
      rw [←hj]
      exact (Q.norm_map _).trans (hx.2 j)
    obtain ⟨R,p,hR⟩ := represent m L o P hp (fun i => (hP i).2)
    have pick (i : Fin n) : ∃ j, (Q.trans R) (X i) = emit j p := by
      obtain ⟨j,hj,_⟩ := all (Y i) ⟨i,rfl⟩
      exact hR j _ hj
    choose j hj using pick
    refine Set.mem_iUnion.mpr ⟨j,D j p,⟨p,rfl⟩,?_⟩
    exact (shape_eq_iff _ _).mpr ⟨Q.trans R,Equiv.refl _,fun i => (hj i).symm⟩
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro j
  have diff : Differentiable ℝ (D j) := differentiable_pi.mpr fun i => emit_diff (j i)
  refine (shape_lipschitz.dimH_image_le _).trans (diff.dimH_range_le.trans ?_)
  simp only [Params,Module.finrank_prod,Module.finrank_pi,hd,le_refl]

end
end M107Work

theorem verifiedM107 (hM102 : M102) : M107 := by
  refine ⟨M107Work.upper hM102 7 true [1,1,1,2,2] ⟨0,by decide⟩ 6 ?_,
    M107Work.upper hM102 7 false [1,2,2,2] ⟨1,by decide⟩ 5 ?_,
    M107Work.upper hM102 8 false [2,2,2,2] ⟨0,by decide⟩ 7 ?_,
    M107Work.upper hM102 7 true [1,2,2,2] ⟨0,by decide⟩ 6 ?_,
    M107Work.upper hM102 8 true [1,1,2,2,2] ⟨0,by decide⟩ 7 ?_,
    M107Work.upper hM102 8 true [1,1,1,1,2,2] ⟨0,by decide⟩ 7 ?_⟩ <;>
    decide

end Sphere.Proofs
