import SphereTasks.Part1A
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks

open MeasureTheory
namespace M108Work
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


variable {x : E}

private lemma coords (x : E) : x = xyz (x 0) (x 1) (x 2) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private def pm (b : Bool) (x : ℝ) := if b then -x else x

private lemma pm_inj {x : ℝ} (hx : x ≠ 0) {a b : Bool} (h : pm a x = pm b x) :
    a = b := by
  cases a <;> cases b <;> simp [pm] at h ⊢ <;> exact hx (by linarith)

private lemma orbit_four (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hf : (orbit C2v x).Finite) :
    4 ≤ (orbit C2v x).ncard := by
  let F (t : Bool × Bool) := xyz (pm t.1 (x 0)) (pm t.2 (x 1)) (x 2)
  have hi : Function.Injective F := by
    intro a b h
    exact Prod.ext (pm_inj hx (congrArg (fun z : E => z 0) h))
      (pm_inj hy (congrArg (fun z : E => z 1) h))
  have hs : Set.range F ⊆ orbit C2v x := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    let j : Fin 2 := if a then 1 else 0
    let s : ℝ := if a = b then 1 else -1
    have h : Sign s := by unfold s; split_ifs <;> simp [Sign]
    refine ⟨_,⟨j,s,h,rfl⟩,?_⟩
    cases a <;> cases b <;> simp [j,s,F,pm,turn]
  have hle := Set.ncard_le_ncard hs hf
  rw [Set.ncard_range_of_injective hi] at hle
  simpa using hle

private lemma one (h : (orbit C2v x).ncard = 1) : x 0 = 0 ∧ x 1 = 0 := by
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp h
  have ha (i : Fin 2) : turn (i.val * π) 1 1 x = y := by
    change _ ∈ ({y} : Set E)
    rw [← hy]
    exact ⟨_,⟨i,1,Or.inl rfl,rfl⟩,rfl⟩
  have he := (ha 0).trans (ha 1).symm
  have hx := congrArg (fun z : E => z 0) he
  have hy := congrArg (fun z : E => z 1) he
  simp [turn,xyz] at hx hy
  exact ⟨by linarith,by linarith⟩

private lemma two (h : (orbit C2v x).ncard = 2) : x 0 = 0 ∨ x 1 = 0 := by
  by_contra! hn
  have hf : (orbit C2v x).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hh := orbit_four hn.1 hn.2 hf
  omega

-- The four coordinate sign changes form a subgroup. Off the coordinate
-- planes there is one further point on the opposite latitude.
private lemma four (h : (orbit D2d x).ncard = 4) : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 := by
  by_contra! hn
  have hf : (orbit D2d x).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hs : orbit C2v x ⊆ orbit D2d x := by
    rintro _ ⟨_,⟨j,s,hsg,rfl⟩,rfl⟩
    fin_cases j
    · exact ⟨_,⟨0,s,hsg,rfl⟩,by simp⟩
    · refine ⟨_,⟨2,s,hsg,rfl⟩,?_⟩
      norm_num [show (2:ℝ)*(π/2) = π by ring]
  have hlt : orbit C2v x ⊂ orbit D2d x := by
    refine ⟨hs,fun he => ?_⟩
    have ha : turn (π/2) 1 (-1) x ∈ orbit D2d x := ⟨_,⟨1,1,Or.inl rfl,rfl⟩,by simp⟩
    obtain ⟨_,⟨j,s,_,rfl⟩,heq⟩ := he ha
    have ht := congrArg (fun z : E => z 2) heq
    simp [turn,xyz] at ht
    exact hn.2.2 (by linarith)
  have hh := orbit_four hn.1 hn.2.1 (hf.subset hs)
  have he := Set.ncard_lt_ncard hlt hf
  omega

private abbrev Act := Fin 4 × Bool × Bool

private def action (g : Act) :=
  turn (g.1.val * (π/2)) (pm g.2.1 1) (pm g.2.2 1)

private lemma in_list {g : E → E} (h : g ∈ C2v ∨ g ∈ D2 ∨ g ∈ D2d) :
    ∃ a : Act, g = action a := by
  have double (i : Fin 2) :
      2 * (i.val : ℝ) * (π/2) = i.val * π := by ring
  rcases h with ⟨j,s,hs,rfl⟩|⟨j,s,hs,rfl⟩|⟨j,s,hs,rfl⟩
  · let i : Fin 4 := ⟨2*j.val,by omega⟩
    rcases hs with rfl|rfl
    · exact ⟨(i,false,false),by simp [action,i,double,pm]⟩
    · exact ⟨(i,true,false),by simp [action,i,double,pm]⟩
  · let i : Fin 4 := ⟨2*j.val,by omega⟩
    rcases hs with rfl|rfl
    · exact ⟨(i,false,false),by simp [action,i,double,pm]⟩
    · exact ⟨(i,true,true),by simp [action,i,double,pm]⟩
  · have h : ∃ b, (-1:ℝ)^j.val = pm b 1 := by
      fin_cases j
      · exact ⟨false,by simp [pm]⟩
      · exact ⟨true,by simp [pm]⟩
      · exact ⟨false,by norm_num [pm]⟩
      · exact ⟨true,by norm_num [pm]⟩
    obtain ⟨b,hb⟩ := h
    rw [hb]
    rcases hs with rfl|rfl
    · exact ⟨(j,false,b),rfl⟩
    · exact ⟨(j,true,b),rfl⟩

private lemma action_diff (g : Act) : Differentiable ℝ (action g) := by
  have aux (k : Fin 3) : Differentiable ℝ (fun y : E => y k) :=
    (differentiable_piLp 2).mp (show Differentiable ℝ (fun y : E => y) from differentiable_id) k
  apply (differentiable_piLp 2).mpr
  intro k
  fin_cases k <;> simp [action,turn,xyz] <;> fun_prop

private def circle (k : Fin 3) (t : ℝ) :=
  if k = 0 then xyz 0 (cos t) (sin t) else
  if k = 1 then xyz (cos t) 0 (sin t) else xyz (cos t) (sin t) 0

private lemma angles (a b : ℝ) (h : a^2+b^2 = 1) : ∃ t, a = cos t ∧ b = sin t := by
  let z : ℂ := ⟨a,b⟩
  have he : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(a*a+b*b) = _
    rw [← sq,← sq,h,sqrt_one]
  refine ⟨z.arg,?_,?_⟩
  · exact (Complex.norm_mul_cos_arg z).symm.trans (by rw [he,one_mul])
  · exact (Complex.norm_mul_sin_arg z).symm.trans (by rw [he,one_mul])

private def Need (k : ℕ) (x : E) :=
  (k = 0 → x 0 = 0 ∧ x 1 = 0) ∧ (k = 1 → x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0)

private abbrev Code := Bool × Fin 3

private def rep (d : ℕ) (b : Code) (t a : ℝ) :=
  if d = 0 then xyz 0 0 (pm b.1 1) else if d = 1 then circle b.2 t else point t a

private lemma represent {d : ℕ} (hx : ‖x‖ = 1) (hn : Need d x) :
    ∃ (b : Code) (t a : ℝ), x = rep d b t a := by
  have h : x 0 ^2 + x 1 ^2 + x 2 ^2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq x
    rw [hx] at hh
    simp [Fin.sum_univ_three] at hh
    linarith
  have e := coords x
  by_cases hd : d = 0
  · obtain ⟨h0,h1⟩ := hn.1 hd
    rw [h0,h1] at h e
    have hz : x 2 = 1 ∨ x 2 = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)
    rcases hz with hz|hz
    · exact ⟨(false,0),0,0,by simpa [rep,hd,pm,hz] using e⟩
    · exact ⟨(true,0),0,0,by simpa [rep,hd,pm,hz] using e⟩
  by_cases hd' : d = 1
  · rcases hn.2 hd' with h0|h1|h2
    · rw [h0] at h e
      obtain ⟨t,ht,ht'⟩ := angles (x 1) (x 2) (by linarith)
      exact ⟨(false,0),t,0,by simpa [rep,hd',circle,ht,ht'] using e⟩
    · rw [h1] at h e
      obtain ⟨t,ht,ht'⟩ := angles (x 0) (x 2) (by linarith)
      exact ⟨(false,1),t,0,by simpa [rep,hd',circle,ht,ht'] using e⟩
    · rw [h2] at h e
      obtain ⟨t,ht,ht'⟩ := angles (x 0) (x 1) (by linarith)
      exact ⟨(false,2),t,0,by simpa [rep,hd',circle,ht,ht'] using e⟩
  exact ⟨(false,0),_,_,by rw [rep,ite_eq_right hd,ite_eq_right hd']; exact sphere_coords hx⟩

private abbrev Lat (q : ℕ → ℕ) (L : List ℕ) := {i : Fin L.length // q (L.get i) ≠ 0}
private abbrev Az (q : ℕ → ℕ) (L : List ℕ) := {i : Fin L.length // 2 ≤ q (L.get i)}
private abbrev Params (q : ℕ → ℕ) (L : List ℕ) := (Lat q L → ℝ) × (Az q L → ℝ)

variable {L : List ℕ} {q : ℕ → ℕ}

private def lat (i : Fin L.length) (p : Params q L) :=
  if h : q (L.get i) ≠ 0 then p.1 ⟨i,h⟩ else 0

private def az (i : Fin L.length) (p : Params q L) :=
  if h : 2 ≤ q (L.get i) then p.2 ⟨i,h⟩ else 0

private def emit (j : Fin L.length × Code × Act) (p : Params q L) : E :=
  action j.2.2 (rep (q (L.get j.1)) j.2.1 (lat j.1 p) (az j.1 p))

private lemma emit_diff (j : Fin L.length × Code × Act) :
    Differentiable ℝ (fun p : Params q L => emit j p) := by
  have ht : Differentiable ℝ (fun p : Params q L => lat j.1 p) := by
    unfold lat
    split_ifs <;> fun_prop
  have ha : Differentiable ℝ (fun p : Params q L => az j.1 p) := by
    unfold az
    split_ifs <;> fun_prop
  have hc (i : Fin 3) : Differentiable ℝ (fun p : Params q L => circle i (lat j.1 p)) := by
    apply (differentiable_piLp 2).mpr
    intro k
    fin_cases i <;> fin_cases k <;> simp [circle,xyz] <;> fun_prop
  have hr : Differentiable ℝ (fun p : Params q L =>
      rep (q (L.get j.1)) j.2.1 (lat j.1 p) (az j.1 p)) := by
    unfold rep
    split_ifs
    · exact differentiable_const _
    · exact hc _
    · exact point_diff ht ha
  exact (action_diff _).comp hr

private lemma chart_eq (t a : Fin L.length → ℝ) (b : Code) (i : Fin L.length) :
    let p : Params q L := (fun i => t i.val,fun i => a i.val)
    rep (q (L.get i)) b (t i) (a i) = rep (q (L.get i)) b (lat i p) (az i p) := by
  intro p
  by_cases h : q (L.get i) = 0
  · simp only [rep,h,ite_true]
  rw [lat,dite_eq_left h]
  by_cases h' : q (L.get i) = 1
  · simp only [rep,h',ite_true]; rfl
  rw [az,dite_eq_left (show 2 ≤ q (L.get i) by omega)]

private lemma upper (hM102 : M102) (G : Set (E → E)) (q : ℕ → ℕ)
    (hg : ∀ g ∈ G, g ∈ C2v ∨ g ∈ D2 ∨ g ∈ D2d)
    (hn : ∀ x, Need (q (orbit G x).ncard) x)
    (n : ℕ) (L : List ℕ) (d : ℕ) (hd : Fintype.card (Lat q L) + Fintype.card (Az q L) = d) :
    UpperDim n G L d := by
  let J := Fin n → Fin L.length × Code × Act
  let D := fun j : J => fun p : Params q L => fun i => emit (j i) p
  have cover : Shapes (fun X : Points n => HasType X G L) ⊆
      ⋃ j : J, shape '' Set.range (D j) := by
    rintro _ ⟨X,hx,ht,rfl⟩
    obtain ⟨Q,hQ⟩ := ht.1
    let Y : Points n := fun i => Q (X i)
    have sh : shape Y = shape X :=
      (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩
    have ho := ((hM102.1 n X Y sh.symm G L).mp ht).2
    change FullGroup Y = G at hQ
    rw [hQ] at ho
    obtain ⟨P,hP,all⟩ := ho
    have hp (i : Fin L.length) : ‖P i‖ = 1 := by
      obtain ⟨j,hj⟩ := (hP i).1
      rw [←hj]
      exact (Q.norm_map _).trans (hx.2 j)
    have hneed (i : Fin L.length) : Need (q (L.get i)) (P i) := by
      rw [← (hP i).2]
      exact hn _
    choose b t a he using fun i => represent (hp i) (hneed i)
    let p : Params q L := (fun i => t i.val,fun i => a i.val)
    have eq (i : Fin L.length) : P i = rep (q (L.get i)) (b i) (lat i p) (az i p) := by
      rw [he i]
      exact chart_eq (q := q) t a (b i) i
    have pick (i : Fin n) : ∃ j, Q (X i) = emit j p := by
      obtain ⟨j,⟨g,hg',heq⟩,_⟩ := all (Y i) ⟨i,rfl⟩
      obtain ⟨a,rfl⟩ := in_list (hg g hg')
      exact ⟨(j,b j,a),heq.symm.trans (congrArg (action a) (eq j))⟩
    choose j hj using pick
    refine Set.mem_iUnion.mpr ⟨j,D j p,⟨p,rfl⟩,?_⟩
    exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun i => (hj i).symm⟩
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro j
  have diff : Differentiable ℝ (D j) := differentiable_pi.mpr fun i => emit_diff (j i)
  refine (shape_lipschitz.dimH_image_le _).trans (diff.dimH_range_le.trans ?_)
  simp only [Params,Module.finrank_prod,Module.finrank_pi,hd,le_refl]

private def cQuota (k : ℕ) := if k = 1 then 0 else if k = 2 then 1 else 2
private def dQuota (k : ℕ) := if k = 4 then 1 else 2

private lemma cNeed (x : E) : Need (cQuota (orbit C2v x).ncard) x := by
  constructor
  · intro h
    apply one
    unfold cQuota at h
    split_ifs at h; omega
  · intro h
    have e : (orbit C2v x).ncard = 2 := by
      unfold cQuota at h
      split_ifs at h <;> omega
    exact (two e).imp_right Or.inl

private lemma dNeed (x : E) : Need (dQuota (orbit D2d x).ncard) x := by
  constructor
  · intro h
    unfold dQuota at h
    split_ifs at h
  · intro h
    apply four
    unfold dQuota at h
    split_ifs at h <;> omega

end
end M108Work
open M108Work

theorem verifiedM108 (hM102 : M102) : M108 := by
  have cv := upper hM102 C2v cQuota (fun _ h => Or.inl h) cNeed
  have d2 := upper hM102 D2 (fun _ => 2) (fun _ h => Or.inr (Or.inl h))
    (fun x => by simp [Need])
  have dd := upper hM102 D2d dQuota (fun _ h => Or.inr (Or.inr h)) dNeed
  exact ⟨cv 7 [1,2,4] 3 (by decide),cv 8 [4,2,2] 4 (by decide),
    d2 8 [4,4] 4 (by decide),dd 8 [4,4] 2 (by decide),cv 8 [2,2,2,2] 4 (by decide)⟩

end Sphere.Proofs
