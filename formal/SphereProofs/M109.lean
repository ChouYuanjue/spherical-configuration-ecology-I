import SphereTasks.Part1A
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory

namespace M109
open Real
noncomputable section

private def angle {m : ℕ} (j : Fin m) : ℝ := j.val * (2*π / m)

private theorem angle_range {m : ℕ} (j : Fin m) : angle j ∈ Set.Ico 0 (2*π) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold angle
  constructor
  · positivity
  · rw [← mul_div_assoc, div_lt_iff₀ hm, mul_comm (j.val : ℝ)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast j.isLt) (by positivity)

private theorem rot_inj {m : ℕ} (x : E) (h : Fin m → ℝ)
    (hne : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    Function.Injective (fun j : Fin m => turn (angle j) 1 (h j) x) := by
  intro i j heq
  have e₁ := congrArg (fun y : E => y 0) heq
  have e₂ := congrArg (fun y : E => y 1) heq
  simp [turn,xyz] at e₁ e₂
  have positive : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases not_and_or.mp hne with a|b
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  have ec : cos (angle i) = cos (angle j) := by
    apply mul_right_cancel₀ positive.ne'
    linear_combination x 0 * e₁ + x 1 * e₂
  have es : sin (angle i) = sin (angle j) := by
    apply mul_right_cancel₀ positive.ne'
    linear_combination x 0 * e₂ - x 1 * e₁
  have ai := angle_range i
  have aj := angle_range j
  have ea : angle i - angle j = 0 := by
    apply (cos_eq_one_iff_of_lt_of_lt (by linarith [ai.1,aj.2])
      (by linarith [ai.2,aj.1])).mp
    rw [cos_sub,ec,es]
    nlinarith only [cos_sq_add_sin_sq (angle j)]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have ij : (i.val : ℝ) = j.val :=
    mul_right_cancel₀ (by positivity : 2*π / m ≠ 0) (sub_eq_zero.mp ea)
  exact Fin.ext (by exact_mod_cast ij)

private theorem orbit_exhaust {m : ℕ} {G : Set (E → E)} {x : E}
    (h : Fin m → ℝ) (rot : ∀ j, turn (angle j) 1 (h j) ∈ G)
    (hne : ¬ (x 0 = 0 ∧ x 1 = 0))
    (hc : (orbit G x).ncard ≤ m) (hf : (orbit G x).Finite) :
    Set.range (fun j : Fin m => turn (angle j) 1 (h j) x) = orbit G x := by
  apply Set.eq_of_subset_of_ncard_le _ _ hf
  · rintro _ ⟨j,rfl⟩
    exact ⟨_,rot j,rfl⟩
  · rw [Set.ncard_range_of_injective (rot_inj x h hne), Nat.card_fin]
    exact hc

private theorem coords (x : E) : x = xyz (x 0) (x 1) (x 2) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem unit_sq {x : E} (h : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h' := EuclideanSpace.norm_sq_eq x
  rw [h] at h'
  simp [Fin.sum_univ_succ] at h'
  linarith

private theorem axis {m : ℕ} {G : Set (E → E)} {x : E}
    (h : Fin m → ℝ) (rot : ∀ j, turn (angle j) 1 (h j) ∈ G)
    (hx : ‖x‖ = 1) (hc : (orbit G x).ncard < m) (hf : (orbit G x).Finite) :
    x = xyz 0 0 1 ∨ x = xyz 0 0 (-1) := by
  have ha : x 0 = 0 ∧ x 1 = 0 := by
    by_contra hne
    rw [← orbit_exhaust h rot hne hc.le hf,
      Set.ncard_range_of_injective (rot_inj x h hne),Nat.card_fin] at hc
    exact (lt_irrefl _) hc
  have e := unit_sq hx
  rw [ha.1,ha.2] at e
  have h2 : x 2 = 1 ∨ x 2 = -1 := by
    have : (x 2 - 1)*(x 2+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with hz|hz
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have c := coords x
  rw [ha.1,ha.2] at c
  rcases h2 with h2|h2
  · left; rwa [h2] at c
  · right; rwa [h2] at c
private def strip {m : ℕ} (j : Fin m) (t : ℝ) :=
  xyz (cos (angle j/2) * cos t) (-sin (angle j/2) * cos t) (sin t)

private theorem strip_diff {m : ℕ} (j : Fin m) : Differentiable ℝ (strip j) := by
  apply (differentiable_piLp 2).mpr
  intro i
  fin_cases i <;> simp [strip,xyz]

private theorem line_of_mirror (x : E) (a h : ℝ)
    (hx : turn (2*a) 1 h x = turn 0 (-1) 1 x) :
    sin a*x 0 + cos a*x 1 = 0 := by
  have e₁ := congrArg (fun y : E => y 0) hx
  have e₂ := congrArg (fun y : E => y 1) hx
  simp [turn,xyz,sin_two_mul,cos_two_mul] at e₁ e₂
  have hsq := sin_sq_add_cos_sq a
  linear_combination cos a/2 * e₂ - sin a/2 * e₁ - cos a*x 1 * hsq

private theorem strip_cover {m : ℕ} (j : Fin m) (x : E) (hx : ‖x‖ = 1)
    (hline : sin (angle j/2)*x 0 + cos (angle j/2)*x 1 = 0) :
    ∃ t, strip j t = x := by
  let a := angle j/2
  let r := cos a*x 0 - sin a*x 1
  change sin a*x 0 + cos a*x 1 = 0 at hline
  have e0 : cos a*r = x 0 := by
    dsimp [r]
    linear_combination x 0*(sin_sq_add_cos_sq a) - sin a*hline
  have e1 : -sin a*r = x 1 := by
    dsimp [r]
    linear_combination x 1*(sin_sq_add_cos_sq a) - cos a*hline
  let z : ℂ := ⟨r,x 2⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change r*r + x 2 * x 2 = _
    have h := unit_sq hx
    rw [← e0,← e1] at h
    linear_combination h - r^2*(sin_sq_add_cos_sq a)
  have hc : cos z.arg = r := by simpa [hz] using Complex.norm_mul_cos_arg z
  have hs : sin z.arg = x 2 := by simpa [hz] using Complex.norm_mul_sin_arg z
  refine ⟨z.arg,?_⟩
  change xyz (cos a * cos z.arg) (-sin a * cos z.arg) (sin z.arg) = x
  rw [hc,hs,e0,e1]
  exact (coords x).symm

private theorem orbit_strip {m : ℕ} {G : Set (E → E)} {x : E}
    (h : Fin m → ℝ) (rot : ∀ j, turn (angle j) 1 (h j) ∈ G)
    (mir : turn 0 (-1) 1 ∈ G) (hm : 0 < m)
    (hx : ‖x‖ = 1) (hc : (orbit G x).ncard = m) :
    ∃ (j : Fin m) (t : ℝ), strip j t = x := by
  by_cases ax : x 0 = 0 ∧ x 1 = 0
  · refine ⟨⟨0,hm⟩, strip_cover _ x hx ?_⟩
    simp [ax.1,ax.2]
  have hy : turn 0 (-1) 1 x ∈ orbit G x := ⟨_,mir,rfl⟩
  rw [← orbit_exhaust h rot ax hc.le (Set.finite_of_ncard_ne_zero (by omega))] at hy
  obtain ⟨j,hj⟩ := hy
  refine ⟨j,strip_cover j x hx (line_of_mirror x _ (h j) ?_)⟩
  rwa [show 2 * (angle j/2) = angle j by ring]
private theorem shape_lipschitz {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

/-- Orbit representatives in countably many smooth charts suffice: all
choices of group elements and all labellings form a countable family. -/
private theorem charts (hM102 : M102) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n d : ℕ} {G : Set (E → E)} {L : List ℕ}
    (hd : Module.finrank ℝ V = d) (hg : G.Countable)
    (A : Set (V → E)) (hA : A.Countable) (hD : ∀ u ∈ A, Differentiable ℝ u)
    (rep : ∀ (P : Fin L.length → E), (∀ i, ‖P i‖ = 1) →
      (∀ i, (orbit G (P i)).ncard = L.get i) →
        ∃ t : V, ∀ i, ∃ u ∈ A, u t = P i) :
    UpperDim n G L d := by
  let B := (fun a : (E → E) × (V → E) => a.1 ∘ a.2) '' (G ×ˢ A)
  let C := {u ∈ B | Differentiable ℝ u}
  have hC : C.Countable := ((hg.prod hA).image _).mono (fun _ h => h.1)
  let J := {F : Fin n → V → E | ∀ i, F i ∈ C}
  have hJ : J.Countable := Set.countable_pi (s:=fun _ : Fin n => C) (fun _ => hC)
  let _ : Countable J := hJ.to_subtype
  let F := fun j : J => fun p : V => fun i => j.val i p
  have cover : Shapes (fun X : Points n => HasType X G L) ⊆
      ⋃ j : J, shape '' Set.range (F j) := by
    rintro _ ⟨X,hx,ht,rfl⟩
    obtain ⟨Q,hQ⟩ := ht.1
    let Y : Points n := fun i => Q (X i)
    have sh : shape Y = shape X :=
      (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩
    have ho := ((hM102.1 n X Y sh.symm G L).mp ht).2
    change FullGroup Y = G at hQ
    rw [hQ] at ho
    obtain ⟨P,hP,all⟩ := ho
    have hp (i) : ‖P i‖ = 1 := by
      obtain ⟨j,hj⟩ := (hP i).1
      rw [← hj]
      exact (Q.norm_map _).trans (hx.2 j)
    obtain ⟨t,ht'⟩ := rep P hp (fun i => (hP i).2)
    have assigned (j : Fin n) : ∃ u ∈ C, u t = Y j := by
      obtain ⟨i,⟨g,hg',he⟩,_⟩ := all (Y j) ⟨j,rfl⟩
      obtain ⟨u,hu,hu'⟩ := ht' i
      refine ⟨g ∘ u,⟨⟨(g,u),⟨hg',hu⟩,rfl⟩,?_⟩,by rw [Function.comp_apply,hu',he]⟩
      have gm : g ∈ FullGroup Y := hQ.symm ▸ hg'
      obtain ⟨R,rfl⟩ := gm.1
      exact R.differentiable.comp (hD u hu)
    choose β hβ hval using assigned
    exact Set.mem_iUnion.mpr ⟨⟨β,hβ⟩,Y,⟨t,funext hval⟩,sh⟩
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro j
  have diff : Differentiable ℝ (F j) := differentiable_pi.mpr fun i => (j.property i).2
  exact (shape_lipschitz.dimH_image_le _).trans (diff.dimH_range_le.trans_eq (congrArg _ hd))
private theorem c3_count : C3v.Countable := by
  let f := fun z : Fin 3 × Bool =>
    turn (angle z.1) (if z.2 then 1 else -1) 1
  apply (Set.countable_range f).mono
  rintro _ ⟨j,s,hs,rfl⟩
  rcases hs with rfl|rfl
  · exact ⟨(j,true),by norm_num [f,angle]⟩
  · exact ⟨(j,false),by norm_num [f,angle]⟩

private theorem d4_count : D4d.Countable := by
  let f := fun z : Fin 8 × Bool =>
    turn (z.1.val * (π/4)) (if z.2 then 1 else -1) ((-1)^z.1.val)
  apply (Set.countable_range f).mono
  rintro _ ⟨j,s,hs,rfl⟩
  rcases hs with rfl|rfl
  · exact ⟨(j,true),rfl⟩
  · exact ⟨(j,false),rfl⟩

private theorem c3_upper (hM102 : M102) : UpperDim 7 C3v [1,3,3] 2 := by
  let a := fun j : Fin 3 => fun p : ℝ × ℝ => strip j p.1
  let b := fun j : Fin 3 => fun p : ℝ × ℝ => strip j p.2
  let N := fun _ : ℝ × ℝ => xyz 0 0 1
  let S := fun _ : ℝ × ℝ => xyz 0 0 (-1)
  let A := Set.range a ∪ Set.range b ∪ ({N,S} : Set (ℝ × ℝ → E))
  refine charts hM102 (by simp [Module.finrank_prod,Module.finrank_self])
    c3_count A ?_ ?_ ?_
  · exact ((Set.countable_range a).union (Set.countable_range b)).union
      ((Set.countable_singleton _).insert _)
  · rintro _ ((⟨j,rfl⟩|⟨j,rfl⟩)|(rfl|h))
    · exact (strip_diff j).comp differentiable_fst
    · exact (strip_diff j).comp differentiable_snd
    · exact differentiable_const _
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact differentiable_const _
  · intro P hp hc
    have rot (j : Fin 3) : turn (angle j) 1 1 ∈ C3v :=
      ⟨j,1,Or.inl rfl,by norm_num [angle]⟩
    have mir : turn 0 (-1) 1 ∈ C3v := ⟨0,-1,Or.inr rfl,by simp⟩
    have card0 : (orbit C3v (P 0)).ncard = 1 := hc 0
    have ax := axis (fun _ : Fin 3 => 1) rot (hp 0) (by omega)
      (Set.finite_of_ncard_ne_zero (by omega))
    obtain ⟨i,t,ht⟩ := orbit_strip (fun _ : Fin 3 => 1) rot mir (by decide) (hp 1) (hc 1)
    obtain ⟨j,u,hu⟩ := orbit_strip (fun _ : Fin 3 => 1) rot mir (by decide) (hp 2) (hc 2)
    refine ⟨(t,u),?_⟩
    intro k
    change Fin 3 at k
    fin_cases k
    · rcases ax with h|h
      · exact ⟨N,Or.inr (Or.inl rfl),h.symm⟩
      · exact ⟨S,Or.inr (Or.inr rfl),h.symm⟩
    · exact ⟨a i,Or.inl (Or.inl ⟨i,rfl⟩),ht⟩
    · exact ⟨b j,Or.inl (Or.inr ⟨j,rfl⟩),hu⟩

private theorem d4_upper (hM102 : M102) : UpperDim 8 D4d [8] 1 := by
  refine charts hM102 (Module.finrank_self ℝ) d4_count (Set.range (@strip 8))
    (Set.countable_range _) ?_ ?_
  · rintro _ ⟨j,rfl⟩
    exact strip_diff j
  · intro P hp hc
    have rot (j : Fin 8) : turn (angle j) 1 ((-1)^j.val) ∈ D4d := by
      refine ⟨j,1,Or.inl rfl,?_⟩
      have h : angle j = j.val * (π/4) := by simp only [angle,Nat.cast_ofNat]; ring
      rw [h]
    have mir : turn 0 (-1) 1 ∈ D4d := ⟨0,-1,Or.inr rfl,by simp⟩
    obtain ⟨i,t,ht⟩ := orbit_strip (fun j : Fin 8 => (-1)^j.val)
      rot mir (by decide) (hp 0) (hc 0)
    refine ⟨t,?_⟩
    intro k
    change Fin 1 at k
    fin_cases k
    exact ⟨strip i,⟨i,rfl⟩,ht⟩

end
end M109

theorem verifiedM109 (hM102 : M102) : M109 := by
  exact ⟨M109.c3_upper hM102, M109.d4_upper hM102⟩

end Sphere.Proofs
