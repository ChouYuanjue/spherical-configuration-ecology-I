import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 800000

namespace M710Work

private lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private lemma xyz_eta (p : E) : xyz (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

private lemma dotN (p : E) : ⟪p,mirrorNormal⟫ = p 2 := by
  rw [inner3]
  change p 0*0+p 1*0+p 2*1=p 2
  ring

private lemma normN : ‖mirrorNormal‖ = 1 := by
  have h := dotN mirrorNormal
  rw [real_inner_self_eq_norm_sq] at h
  change ‖mirrorNormal‖^2=1 at h
  nlinarith [norm_nonneg mirrorNormal]

private lemma normalize (u : E) (hu : ‖u‖=1) : ∃ Q : O, Q u = mirrorNormal :=
  ⟨(ℝ ∙ (u-mirrorNormal))ᗮ.reflection, Submodule.reflection_sub (hu.trans normN.symm)⟩

private noncomputable def flipZ := reflection mirrorNormal

private lemma flipXYZ (x y z : ℝ) : flipZ (xyz x y z) = xyz x y (-z) := by
  unfold flipZ reflection
  rw [dotN]
  ext i
  fin_cases i <;> simp [mirrorNormal,xyz]; ring

private lemma flipTwice (x : E) : flipZ (flipZ x) = x := by
  rw [← xyz_eta x,flipXYZ,flipXYZ,neg_neg]

private lemma flip3 (x : E) : flipZ x 2 = -x 2 := by
  rw [← xyz_eta x,flipXYZ]
  rfl

private lemma flipFix (x : E) : flipZ x = x ↔ x 2 = 0 := by
  constructor
  · intro h
    have he := flip3 x
    rw [h] at he
    linarith
  · intro h
    rw [← xyz_eta x,flipXYZ,h,neg_zero]

private lemma equivariant {w : E} {Q : O} (h : Q w = mirrorNormal) (p : E) :
    Q (reflection w p) = flipZ (Q p) := by
  unfold flipZ reflection
  rw [map_sub,map_smul,← h,Q.inner_map_map]

private lemma preserveZ {Q : O} (h : Q mirrorNormal = mirrorNormal) (p : E) :
    Q p 2 = p 2 := by
  rw [← dotN,← h,Q.inner_map_map,dotN]

private noncomputable def cloud {n : ℕ} (X : Points n) (Q : O) : Set E :=
  Q '' Set.range X

private def rim (C : Set E) := {p | p ∈ C ∧ p 2 = 0}
private def topSide (C : Set E) := {p | p ∈ C ∧ 0 < p 2}

private lemma cloud_unit {n : ℕ} {X : Points n} (hc : Configuration X)
    {Q : O} {p : E} (hp : p ∈ cloud X Q) : ‖p‖ = 1 := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hp
  rw [Q.norm_map,hc.2 i]

private lemma decompose {n : ℕ} {X : Points n} {w : E} {Q : O}
    (hc : Configuration X) (hm : Mirror X w) (hq : Q w = mirrorNormal) :
    let C := cloud X Q
    C = rim C ∪ (topSide C ∪ flipZ '' topSide C) ∧
    (rim C).ncard = (fixed X w).ncard ∧ (rim C).ncard + 2*(topSide C).ncard = n := by
  let C := cloud X Q
  have hflip {p : E} (hp : p ∈ C) : flipZ p ∈ C := by
    obtain ⟨x,hx,rfl⟩ := hp
    refine ⟨reflection w x,?_,equivariant hq x⟩
    rw [← hm.2]
    exact ⟨x,hx,rfl⟩
  have hmid : rim C = Q '' fixed X w := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      refine ⟨x,⟨hx,Q.injective ?_⟩,rfl⟩
      rw [equivariant hq, (flipFix _).mpr hz]
    · rintro ⟨x,⟨hx,he⟩,rfl⟩
      refine ⟨⟨x,hx,rfl⟩,(flipFix _).mp ?_⟩
      rw [← equivariant hq, he]
  have hs : C = rim C ∪ (topSide C ∪ flipZ '' topSide C) := by
    ext p
    constructor
    · intro hp
      rcases lt_trichotomy (p 2) 0 with h|h|h
      · exact Or.inr (Or.inr ⟨flipZ p,⟨hflip hp,by rw [flip3];linarith⟩,flipTwice p⟩)
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr (Or.inl ⟨hp,h⟩)
    · rintro (hp|hp|⟨x,hx,rfl⟩)
      · exact hp.1
      · exact hp.1
      · exact hflip hx.1
  have hf : C.Finite := (Set.finite_range X).image Q
  have hr : (rim C).Finite := hf.subset fun _ h => h.1
  have ht : (topSide C).Finite := hf.subset fun _ h => h.1
  have hd : Disjoint (topSide C) (flipZ '' topSide C) := by
    apply Set.disjoint_left.mpr
    rintro _ hp ⟨x,hx,rfl⟩
    have h := hp.2
    rw [flip3] at h
    linarith [hx.2]
  have he : Disjoint (rim C) (topSide C ∪ flipZ '' topSide C) := by
    apply Set.disjoint_left.mpr
    rintro _ hp (h|⟨x,hx,rfl⟩)
    · exact h.2.ne hp.2.symm
    · have hz := hp.2
      rw [flip3] at hz
      linarith [hx.2]
  refine ⟨hs, ?_, ?_⟩
  · rw [hmid,Set.ncard_image_of_injective _ Q.injective]
  · have hn : C.ncard = n := by
      unfold C cloud
      rw [Set.ncard_image_of_injective _ Q.injective,Set.ncard_range_of_injective hc.1]
      simp
    rw [hs,Set.ncard_union_eq he hr (ht.union (ht.image _)),
      Set.ncard_union_eq hd ht (ht.image _),
      Set.ncard_image_of_injective _ (show Function.Involutive flipZ from flipTwice).injective] at hn
    change (rim C).ncard + 2*(topSide C).ncard = n
    rw [two_mul]
    exact hn

private lemma relabel {n : ℕ} {X Y : Points n} {Q : O} (hc : Configuration X)
    (h : cloud X Q = Set.range Y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Q (X (σ i)) = Y i := by
  have ex (i : Fin n) : ∃ j, Q (X j) = Y i := by
    have hi : Y i ∈ cloud X Q := h.symm ▸ Set.mem_range_self i
    obtain ⟨_,⟨j,rfl⟩,he⟩ := hi
    exact ⟨j,he⟩
  choose σ hσ using ex
  have surj : Function.Surjective σ := by
    intro i
    have hi : Q (X i) ∈ Set.range Y := h ▸ (show Q (X i) ∈ cloud X Q from
      ⟨_,⟨i,rfl⟩,rfl⟩)
    obtain ⟨j,hj⟩ := hi
    exact ⟨j,hc.1 (Q.injective ((hσ j).trans hj))⟩
  exact ⟨Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp surj),hσ⟩

private noncomputable def proj (p : E) : ℂ := ⟨p 0,p 1⟩
private noncomputable def rho (p : E) := ‖proj p‖
private noncomputable def arg (p : E) : ℝ :=
  if 0 ≤ (proj p).arg then (proj p).arg else (proj p).arg+2*Real.pi
private noncomputable def circle (t : ℝ) : E := xyz (Real.cos t) (Real.sin t) 0

private lemma radius (p : E) : rho p ^ 2 + (p 2)^2 = ‖p‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner3, rho, Complex.sq_norm,Complex.normSq_apply]
  change p 0*p 0+p 1*p 1+(p 2)^2 = _
  ring

private lemma polarData (p : E) :
    0 ≤ rho p ∧ 0 ≤ arg p ∧ arg p < 2*Real.pi ∧
      p = xyz (rho p*Real.cos (arg p)) (rho p*Real.sin (arg p)) (p 2) := by
  have hx : rho p * Real.cos (proj p).arg = p 0 := Complex.norm_mul_cos_arg _
  have hy : rho p * Real.sin (proj p).arg = p 1 := Complex.norm_mul_sin_arg _
  have hp := Real.pi_pos
  have hu := Complex.arg_le_pi (proj p)
  have hl := Complex.neg_pi_lt_arg (proj p)
  refine ⟨norm_nonneg _,?_⟩
  unfold arg
  split_ifs with h
  · refine ⟨h, by linarith, ?_⟩
    rw [hx,hy,xyz_eta]
  · refine ⟨by linarith, by linarith, ?_⟩
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi,hx,hy,xyz_eta]

private lemma radUnit {p : E} (h : ‖p‖ = 1) :
    rho p ∈ Set.Icc (0:ℝ) 1 ∧ (p 2)^2=1-rho p^2 := by
  have hh := radius p
  rw [h] at hh
  exact ⟨⟨norm_nonneg _,by nlinarith [sq_nonneg (p 2)]⟩,by linarith⟩

private lemma radRim {p : E} (h : ‖p‖=1) (hz : p 2=0) : rho p=1 := by
  obtain ⟨⟨h0,h1⟩,hs⟩ := radUnit h
  rw [hz] at hs
  nlinarith

private lemma circleOf {p : E} (h : ‖p‖=1) (hz : p 2=0) : circle (arg p) = p := by
  have he := (polarData p).2.2.2
  rw [radRim h hz,one_mul,one_mul,hz] at he
  exact he.symm

private lemma align (p : E) :
    ∃ Q : O, Q mirrorNormal = mirrorNormal ∧ Q p = xyz (rho p) 0 (p 2) := by
  let a := xyz (rho p) 0 (p 2)
  have hn : ‖p‖=‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← radius p, ← real_inner_self_eq_norm_sq, inner3]
    change _ = rho p * rho p + (0:ℝ)*0 + p 2*p 2
    ring
  refine ⟨(ℝ ∙ (p-a))ᗮ.reflection,Submodule.reflection_mem_subspace_eq_self ?_,
    Submodule.reflection_sub hn⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  rw [real_inner_comm (p-a), dotN]
  change p 2-p 2=0
  ring

private lemma rho_preserved {Q : O} (h : Q mirrorNormal=mirrorNormal) (p : E) :
    rho (Q p) = rho p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := radius (Q p)
  rw [Q.norm_map,preserveZ h] at he
  change rho (Q p) ^ 2 = rho p ^ 2
  linarith [radius p]

private noncomputable def flipY : O := (ℝ ∙ xyz 0 1 0)ᗮ.reflection

private lemma flipY_xyz (x y z : ℝ) : flipY (xyz x y z) = xyz x (-y) z := by
  have nh : ‖xyz 0 1 0‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq,inner3]
    change (0:ℝ)*0+1*1+0*0=1
    norm_num
  have h : ‖xyz 0 1 0‖ = 1 := by nlinarith [norm_nonneg (xyz 0 1 0)]
  have hc : ⟪xyz 0 1 0,xyz x y z⟫=y := by
    rw [inner3]
    change 0*x+1*y+0*z=y
    ring
  unfold flipY
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,h,hc]
  ext i
  fin_cases i <;> norm_num [xyz]; ring

private lemma flipY_N : flipY mirrorNormal = mirrorNormal := by
  unfold mirrorNormal
  rw [flipY_xyz,neg_zero]

private noncomputable def root := xyz 1 0 0
private noncomputable def profile (P : Set E) : Set E := {root} ∪ (P ∪ flipZ '' P)

private lemma mapProfile (Q : O) (hQ : Q mirrorNormal=mirrorNormal) (hr : Q root=root)
    (P : Set E) : Q '' profile P = profile (Q '' P) := by
  unfold profile
  rw [Set.image_union, Set.image_union, Set.image_singleton, hr, Set.image_image,
    Set.image_image]
  have h : (fun p => Q (flipZ p)) = fun p => flipZ (Q p) :=
    funext fun p => equivariant hQ p
  rw [h]

private structure Dir (p : E) (t : ℝ) : Prop where
  unit : ‖p‖=1
  top : 0 < p 2
  x : p 0 = rho p * Real.cos t
  y : p 1 = rho p * Real.sin t

private lemma direction {p : E} (hp : ‖p‖ = 1 ∧ 0 < p 2) : Dir p (arg p) := by
  have he := (polarData p).2.2.2
  exact ⟨hp.1,hp.2,congrArg (fun v : E => v 0) he,congrArg (fun v : E => v 1) he⟩

private lemma Dir.flip {p : E} {t : ℝ} (h : Dir p t) : Dir (flipY p) (2*Real.pi-t) := by
  have he : flipY p = xyz (p 0) (-p 1) (p 2) := by
    conv_lhs => rw [← xyz_eta p, flipY_xyz]
  refine ⟨(flipY.norm_map _).trans h.unit,?_,?_,?_⟩
  · rw [preserveZ flipY_N];exact h.top
  · rw [rho_preserved flipY_N,Real.cos_two_pi_sub,he]
    exact h.x
  · rw [rho_preserved flipY_N,Real.sin_two_pi_sub,he,mul_neg]
    exact congrArg Neg.neg h.y

private lemma sortThree (a b c : E) :
    ∃ x y z : E, ({a,b,c} : Set E) = {x,y,z} ∧ arg x ≤ arg y ∧ arg y ≤ arg z := by
  have aux (a b c : E) (h : arg a ≤ arg b) :
      ∃ x y z : E, ({a,b,c} : Set E) = {x,y,z} ∧ arg x ≤ arg y ∧ arg y ≤ arg z := by
    rcases le_total (arg b) (arg c) with h1|h1
    · exact ⟨a,b,c,rfl,h,h1⟩
    rcases le_total (arg a) (arg c) with h2|h2
    · exact ⟨a,c,b,by rw [Set.pair_comm b c],h2,h1⟩
    · exact ⟨c,a,b,by rw [Set.insert_comm c a, Set.pair_comm c b],h2,h⟩
  rcases le_total (arg a) (arg b) with h|h
  · exact aux a b c h
  · rw [Set.insert_comm a b]
    exact aux b a c h

private lemma rays {P : Set E} (hc : P.ncard=3) (hu : ∀ p ∈ P, ‖p‖=1 ∧ 0 < p 2) :
    ∃ (S : O) (a b c : E) (u v w : ℝ), S mirrorNormal = mirrorNormal ∧ S root=root ∧
      S '' P = {a,b,c} ∧ Dir a u ∧ Dir b v ∧ Dir c w ∧
      0 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ 2*Real.pi ∧ v ≤ Real.pi := by
  obtain ⟨p,q,r,_,_,_,hp⟩ := Set.ncard_eq_three.mp hc
  obtain ⟨a,b,c,he,hab,hbc⟩ := sortThree p q r
  have ht := hp.trans he
  have h0 := (polarData a).2.1
  have h2 := (polarData c).2.2.1
  have ha := direction (hu a (by rw [ht];simp))
  have hb := direction (hu b (by rw [ht];simp))
  have hc' := direction (hu c (by rw [ht];simp))
  rcases le_total (arg b) Real.pi with h|h
  · refine ⟨LinearIsometryEquiv.refl ℝ E,a,b,c,arg a,arg b,arg c,rfl,rfl,?_,
      ha,hb,hc',h0,hab,hbc,h2.le,h⟩
    change id '' P = _
    rw [Set.image_id,ht]
  · refine ⟨flipY,flipY c,flipY b,flipY a,2*Real.pi-arg c,2*Real.pi-arg b,
      2*Real.pi-arg a,flipY_N,?_,?_,hc'.flip,hb.flip,ha.flip,by linarith,by linarith,
      by linarith,by linarith,by linarith⟩
    · unfold root;rw [flipY_xyz,neg_zero]
    · rw [ht,Set.image_insert_eq,Set.image_pair,
        Set.insert_comm (flipY c) (flipY b), Set.pair_comm (flipY c) (flipY a),
        Set.insert_comm (flipY b) (flipY a)]

private abbrev valid (x : ℝ) := -1 ≤ x ∧ x < 1
private abbrev positiveTail (c : ℕ → ℝ) := ∀ n, 0 < n → 0 ≤ c n
private abbrev expands (c : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, -1 ≤ x → x < 1 → HasSum (fun n => c n * (1+x)^n) (f x)

private noncomputable def term (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (c n * n) * (1+x)^(n-1)

private lemma coefficient {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) :
    0 ≤ c n * n := by
  by_cases h : n = 0
  · simp [h]
  · exact mul_nonneg (hc n (Nat.pos_of_ne_zero h)) (Nat.cast_nonneg _)

private lemma term_pos {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ term c n x := mul_nonneg (coefficient hc _) (pow_nonneg (by linarith) _)

private lemma monomial_slope {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ)
    {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y) :
    term c n x * (y-x) ≤ c n * (1+y)^n - c n * (1+x)^n ∧
    c n * (1+y)^n - c n * (1+x)^n ≤ term c n y * (y-x) := by
  by_cases hn : n = 0
  · simp [term, hn]
  have hcn := hc n (Nat.pos_of_ne_zero hn)
  have hx' : 1+x ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1+x; linarith
  have hy' : 1+y ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1+y; linarith
  have hl := (convexOn_pow n).le_slope_of_hasDerivAt hx' hy' (by linarith)
    (hasDerivAt_pow _ _)
  have hr := (convexOn_pow n).slope_le_of_hasDerivAt hx' hy' (by linarith)
    (hasDerivAt_pow _ _)
  rw [slope_def_field, add_sub_add_left_eq_sub] at hl hr
  have hl' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr hxy)).mp hl) hcn
  have hr' := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hxy)).mp hr) hcn
  unfold term
  constructor <;> linarith only [hl',hr']

-- A secant ending at R bounds the differentiated series uniformly below r < R.
private lemma uniform_bound {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {r : ℝ} (hr : valid r) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, x ∈ Set.Icc (-1 : ℝ) r → ‖term c n x‖ ≤ u n := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr.2
  have hsR := hs R (hr.1.trans hR.le) hR'
  refine ⟨_, hsR.summable.abs.div_const (R-r), ?_⟩
  intro n x hx
  rw [Real.norm_of_nonneg (term_pos hc n hx.1)]
  apply (le_div_iff₀ (sub_pos.mpr hR)).2
  by_cases hn : n = 0
  · simp [hn, term]
  · have hp := hc n (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ term c n x * (R-x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) (term_pos hc _ hx.1)
      _ ≤ c n * (1+R)^n - c n * (1+x)^n := (monomial_slope hc n hx.1 (hx.2.trans_lt hR)).1
      _ ≤ c n * (1+R)^n := sub_le_self _ (mul_nonneg hp (pow_nonneg (by linarith [hx.1]) _))
      _ ≤ _ := le_abs_self _

private noncomputable def series (c : ℕ → ℝ) (x : ℝ) := ∑' n, term c n x

private lemma series_sum {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x : ℝ} (hx : valid x) : HasSum (fun n => term c n x) (series c x) := by
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs hx
  exact (Summable.of_norm_bounded hu fun n => hb n x ⟨hx.1,le_rfl⟩).hasSum

private lemma series_slope {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x y : ℝ} (hx : valid x) (hy : valid y) (hxy : x < y) :
    series c x ≤ slope f x y ∧ slope f x y ≤ series c y := by
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)]
  have hsub := (hs y hy.1 hy.2).sub (hs x hx.1 hx.2)
  exact ⟨hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).1)
      ((series_sum hc hs hx).mul_right (y-x)) hsub,
    hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).2)
      hsub ((series_sum hc hs hy).mul_right (y-x))⟩

private lemma right_derivative {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hc : positiveTail c) (hs : expands c f) {x : ℝ} (hx : valid x) :
    HasDerivWithinAt f (series c x) (Set.Ici (-1)) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx.2
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs ⟨hx.1.trans hxr.le,hr⟩
  have hcont : ContinuousOn (series c) (Set.Icc (-1) r) := by
    apply continuousOn_tsum _ hu hb
    intro n
    exact (continuous_const.mul ((continuous_const.add continuous_id).pow _)).continuousOn
  let L := 𝓝[Set.Ici (-1) \ {x}] x
  have hint : ∀ᶠ y in L, y ∈ Set.Icc (-1 : ℝ) r ∧ y ≠ x := by
    unfold L
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hxr)] with y hy hy'
    exact ⟨⟨hy.1, le_of_lt hy'⟩,hy.2⟩
  have ht : Tendsto (series c) L (𝓝 (series c x)) :=
    (hcont x ⟨hx.1,hxr.le⟩).mono_left (nhdsWithin_le_of_mem (hint.mono fun _ h => h.1))
  have hslope : ∀ᶠ y in L, min (series c y) (series c x) ≤ slope f x y ∧
      slope f x y ≤ max (series c y) (series c x) := by
    filter_upwards [hint] with y h
    have hy : valid y := ⟨h.1.1,h.1.2.trans_lt hr⟩
    rcases h.2.lt_or_gt with hl | hg
    · have hh := series_slope hc hs hy hx hl
      rw [slope_comm]
      exact ⟨min_le_of_left_le hh.1, le_max_of_le_right hh.2⟩
    · have hh := series_slope hc hs hx hy hg
      exact ⟨min_le_of_right_le hh.1, le_max_of_le_left hh.2⟩
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have hmin := ht.min (tendsto_const_nhds (x := series c x))
  have hmax := ht.max (tendsto_const_nhds (x := series c x))
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (hslope.mono fun _ h => h.1) (hslope.mono fun _ h => h.2)

private noncomputable def force (f : ℝ → ℝ) := derivWithin f (Set.Ici (-1))

private lemma force_data {f : ℝ → ℝ} (hf : ShiftSeries f) :
    (∀ x, valid x → HasDerivWithinAt f (force f x) (Set.Ici (-1)) x) ∧
    (∀ x, valid x → 0 < force f x) ∧
    (∀ x y, valid x → valid y → x < y → force f x < force f y) ∧
    ∀ x y z, valid x → valid y → valid z → x ≤ y → y < z →
      (force f y - force f x)*(z-y) ≤ (force f z - force f y)*(y-x) := by
  obtain ⟨c,h1,h2,h3,h4,hs⟩ := hf
  have hc : positiveTail c := by
    intro n hn
    by_cases h : 4 ≤ n
    · exact h4 _ h
    · interval_cases n
      · exact h1.le
      · exact h2.le
      · exact h3.le
  have he (x : ℝ) (hx : valid x) : force f x = series c x :=
    (right_derivative hc hs hx).derivWithin (uniqueDiffOn_Ici _ _ hx.1)
  have hsum (x : ℝ) (hx : valid x) : HasSum (fun n => term c n x) (force f x) := by
    rw [he x hx]
    exact series_sum hc hs hx
  refine ⟨fun x hx => by rw [he x hx]; exact right_derivative hc hs hx, ?_, ?_, ?_⟩
  · intro x hx
    rw [he x hx]
    exact (series_sum hc hs hx).summable.tsum_pos (fun n => term_pos hc n hx.1) 1
      (by simpa [term] using h1)
  · intro x y hx hy hxy
    refine hasSum_lt (i := 2) ?_ ?_ (hsum x hx) (hsum y hy)
    · intro n
      unfold term
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) _) (coefficient hc _)
    · norm_num [term]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · intro x y z hx hy hz hxy hyz
    rcases hxy.eq_or_lt with heq | hlt
    · subst y
      simp
    apply hasSum_le _ (((hsum y hy).sub (hsum x hx)).mul_right (z-y))
      (((hsum z hz).sub (hsum y hy)).mul_right (y-x))
    intro n
    have hs' := (convexOn_pow (n-1)).slope_mono_adjacent
      (show 1+x ∈ Set.Ici (0:ℝ) from by change 0 ≤ 1+x; linarith [hx.1])
      (show 1+z ∈ Set.Ici (0:ℝ) from by change 0 ≤ 1+z; linarith [hz.1])
      (show 1+x < 1+y by linarith) (by linarith)
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hs'
    have hh := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hyz)).mp hs') (coefficient hc n)
    unfold term
    linarith only [hh]

private noncomputable def chord (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  X i + t • W i
private noncomputable def path (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  ‖chord X W t i‖⁻¹ • chord X W t i
private noncomputable def speed (X W : Points 7) (i : Fin 7) :=
  W i - ⟪X i,W i⟫ • X i

private lemma startPath {X : Points 7} (hc : Configuration X) (W : Points 7) :
    path X W 0 = X := by
  funext i
  simp [path,chord,hc.2]

private lemma chordDeriv (X W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => chord X W t i) (W i) 0 := by
  simpa [chord,Pi.smul_def] using
    (((hasDerivAt_id' (0:ℝ)).fun_smul (hasDerivAt_const _ (W i))).const_add (X i))

private lemma pathDeriv {X : Points 7} (hc : Configuration X) (W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => path X W t i) (speed X W i) 0 := by
  have hd := chordDeriv X W i
  have hnorm : HasDerivAt (fun t => ‖chord X W t i‖) ⟪X i,W i⟫ 0 := by
    have hs := hd.norm_sq.sqrt (by simp [chord,hc.2])
    simpa [Real.sqrt_sq (norm_nonneg _),chord, hc.2] using hs
  have hi : HasDerivAt (fun t => ‖chord X W t i‖⁻¹) (-⟪X i,W i⟫) 0 := by
    apply (hnorm.inv (by simp [chord,hc.2])).congr_deriv
    simp [chord,hc.2]
  simpa [chord,path,speed,sub_eq_add_neg,hc.2] using hi.fun_smul hd

private lemma flipNorm (p : E) : ‖flipZ p‖=‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold flipZ reflection
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,normN,mul_one,Real.norm_eq_abs,sq_abs]
  ring

private lemma admissible {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
    (hc : Configuration X) (hp : Paired X mirrorNormal σ) (hw : Paired W mirrorNormal σ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Configuration (path X W t) ∧ Paired (path X W t) mirrorNormal σ := by
  have hsep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j : Fin 7, i ≠ j → path X W t i ≠ path X W t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd := (pathDeriv hc W i).continuousAt.sub (pathDeriv hc W j).continuousAt
    have hn : path X W 0 i - path X W 0 j ≠ 0 := by
      rw [startPath hc]
      exact sub_ne_zero.mpr (hc.1.ne hij)
    exact (hd.eventually_ne hn).mono fun t h _ => sub_ne_zero.mp h
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, chord X W t i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply (chordDeriv X W i).continuousAt.eventually_ne
    simpa [chord] using (norm_pos_iff.mp (show 0 < ‖X i‖ by rw [hc.2]; norm_num))
  filter_upwards [hsep,hn] with t hs hn
  refine ⟨⟨fun i j e => by_contra fun hne => hs i j hne e,?_⟩,?_⟩
  · intro i
    unfold path
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))]
  · intro i
    have he : flipZ (chord X W t i) = chord X W t (σ i) := by
      unfold chord flipZ
      rw [← hp, ← hw]
      unfold reflection
      rw [inner_add_left,real_inner_smul_left]
      module
    unfold path
    rw [← he,flipNorm]
    unfold flipZ reflection
    rw [real_inner_smul_left]
    module

private lemma edgeValid {X : Points 7} (hc : Configuration X)
    {i j : Fin 7} (h : i < j) : valid ⟪X i,X j⟫ := by
  have he := abs_real_inner_le_norm (X i) (X j)
  rw [hc.2 i,hc.2 j,one_mul] at he
  have hn : ⟪X i,X j⟫ ≠ 1 := fun e =>
    h.ne (hc.1 ((inner_eq_one_iff_of_norm_eq_one (hc.2 i) (hc.2 j)).mp e))
  exact ⟨(abs_le.mp he).1,lt_of_le_of_ne (abs_le.mp he).2 hn⟩

private noncomputable def rowForce (f : ℝ → ℝ) (X W : Points 7) (i j : Fin 7) :=
  force f ⟪X i,X j⟫ * edgeD X (speed X W) i j

private lemma pathEnergy {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
    {f : ℝ → ℝ} (hf : ShiftSeries f)
    (hc : Configuration X) (hp : Paired X mirrorNormal σ) (hw : Paired W mirrorNormal σ) :
    HasDerivAt (fun t => Energy (dot f) (path X W t))
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) 0 := by
  apply HasDerivAt.fun_sum (A := fun i t =>
    ∑ j ∈ Finset.univ.filter (fun j => i < j), f ⟪path X W t i, path X W t j⟫)
  intro i _
  apply HasDerivAt.fun_sum (A := fun j t => f ⟪path X W t i, path X W t j⟫)
  intro j hj
  let g (t : ℝ) := ⟪path X W t i,path X W t j⟫
  have hg : HasDerivAt g (edgeD X (speed X W) i j) 0 := by
    apply ((pathDeriv hc W i).inner ℝ (pathDeriv hc W j)).congr_deriv
    rw [startPath hc]
    exact add_comm _ _
  have h0 : g 0 = ⟪X i,X j⟫ := by unfold g; rw [startPath hc]
  have hd : HasDerivWithinAt f (force f ⟪X i,X j⟫) (Set.Ici (-1)) (g 0) := by
    rw [h0]
    exact (force_data hf).1 _ (edgeValid hc (Finset.mem_filter.mp hj).2)
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ Set.Ici (-1) := by
    filter_upwards [admissible hc hp hw] with t ht
    have h := abs_real_inner_le_norm (path X W t i) (path X W t j)
    rw [ht.1.2 i,ht.1.2 j,one_mul] at h
    exact (abs_le.mp h).1
  exact hd.comp_hasDerivAt 0 hg hr

private lemma criticalVariation {f : ℝ → ℝ} {X W : Points 7}
    (hf : ShiftSeries f) (hc : Configuration X) (hp : pairedCritical f X)
    (hw : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) = 0 := by
  obtain ⟨σ,he,hs⟩ := hp
  have hd : DifferentiableAt ℝ (path X W) 0 :=
    differentiableAt_pi.mpr fun i => (pathDeriv hc W i).differentiableAt
  exact (pathEnergy hf hc he (hw σ he)).unique
    (hs (path X W) (startPath hc W) hd (admissible hc he (hw σ he)))

private lemma separator {f : ℝ → ℝ} {X : Points 7}
    (hf : ShiftSeries f) (hc : Configuration X) (hp : pairedCritical f X)
    {V : E} (hv : V 2=0) (h0 : 0 < ⟪X 0,V⟫) (hx : ∀ i, 0 ≤ ⟪X i,V⟫) : False := by
  let W : Points 7 := fun _ => -V
  have hw : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ := by
    intro σ _ i
    exact (flipFix (-V)).mpr (by simp [hv])
  have he := criticalVariation hf hc hp hw
  have key (i j : Fin 7) :
      rowForce f X W i j =
        -(force f ⟪X i,X j⟫ * (1-⟪X i,X j⟫)) * (⟪X i,V⟫+⟪X j,V⟫) := by
    unfold rowForce edgeD speed W
    simp only [inner_neg_left,inner_neg_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm (X j) V]
    ring
  have hneg (i j : Fin 7) (h : i < j) : -(force f ⟪X i,X j⟫ * (1-⟪X i,X j⟫)) < 0 :=
    neg_neg_of_pos (mul_pos ((force_data hf).2.1 _ (edgeValid hc h))
      (sub_pos.mpr (edgeValid hc h).2))
  have le (i j : Fin 7) (h : j ∈ Finset.univ.filter (fun j => i < j)) :
      rowForce f X W i j ≤ 0 := by
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg (hneg _ _ (Finset.mem_filter.mp h).2).le
      (add_nonneg (hx i) (hx j))
  apply he.not_lt
  apply Finset.sum_neg' (fun i _ => Finset.sum_nonpos (le i))
  refine ⟨0,Finset.mem_univ _,Finset.sum_neg' (le 0) ⟨1,by decide,?_⟩⟩
  rw [key]
  exact mul_neg_of_neg_of_pos (hneg _ _ (by decide)) (add_pos_of_pos_of_nonneg h0 (hx 1))

private lemma sum_all_pairs_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (hsym : ∀ i j, g i j = g j i) :
    ∑ i : Fin n, ∑ j : Fin n, g i j =
      (∑ i : Fin n, g i i) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  have hrow (i : Fin n) :
      ∑ j : Fin n, g i j =
        g i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), g i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), g i j) := by
    simp only [Finset.sum_filter]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hdiag : g i i = ∑ j : Fin n, if j = i then g i j else 0 := by simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt.ne, hlt.not_gt, hlt]
    · simp
    · simp [hgt.ne', hgt, hgt.not_gt]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), g i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hsym i j]
  rw [hswap]
  ring

private lemma energyIso (f : ℝ → ℝ) (X : Points 7) (Q : O) (τ : Equiv.Perm (Fin 7)) :
    Energy (dot f) (fun i => Q (X (τ i))) = Energy (dot f) X := by
  let g := fun i j => f ⟪X i,X j⟫
  have hs (i j) : g i j = g j i := by unfold g; rw [real_inner_comm]
  have hu := sum_all_pairs_eq (fun i j => g (τ i) (τ j)) (fun i j => hs _ _)
  have he : ∑ i, ∑ j, g (τ i) (τ j) = ∑ i, ∑ j, g i j := by
    simp_rw [Equiv.sum_comp τ (g _)]
    exact Equiv.sum_comp τ (fun i => ∑ j, g i j)
  have hd : ∑ i, g (τ i) (τ i) = ∑ i, g i i := Equiv.sum_comp τ (fun i => g i i)
  rw [he,hd,sum_all_pairs_eq _ hs] at hu
  simp only [Energy,dot,Q.inner_map_map]
  exact ((mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)) (add_left_cancel hu)).symm

private lemma transport {f : ℝ → ℝ} {X Y : Points 7} {u : E} {Q : O}
    {σ τ : Equiv.Perm (Fin 7)} (hc : Configuration X) (hp : Paired X u σ)
    (hs : PairedStationary f X u σ) (hq : Q u=mirrorNormal)
    (he : ∀ i, Q (X (τ i)) = Y i) :
    Configuration Y ∧ pairedCritical f Y := by
  have hi : Configuration Y := by
    have hy : Y = fun i => Q (X (τ i)) := funext fun i => (he i).symm
    rw [hy]
    exact ⟨Q.injective.comp (hc.1.comp τ.injective),fun i => (Q.norm_map _).trans (hc.2 _)⟩
  let π' := τ.trans (σ.trans τ.symm)
  have hπ (i) : τ (π' i) = σ (τ i) := τ.apply_symm_apply _
  refine ⟨hi,π',?_,?_⟩
  · intro i
    rw [← he, ← he, hπ]
    exact (equivariant hq _).symm.trans (congrArg Q (hp _))
  intro γ h0 hd hv
  let δ : ℝ → Points 7 := fun t i => Q.symm (γ t (τ.symm i))
  have d0 : δ 0 = X := by
    funext i
    unfold δ
    rw [h0,← he,τ.apply_symm_apply,Q.symm_apply_apply]
  have dd : DifferentiableAt ℝ δ 0 := by
    apply differentiableAt_pi.mpr
    intro i
    exact (Q.symm.differentiable.differentiableAt.comp 0 (differentiableAt_pi.mp hd _))
  have dv : ∀ᶠ t in 𝓝 (0:ℝ), Configuration (δ t) ∧ Paired (δ t) u σ := by
    filter_upwards [hv] with t ht
    refine ⟨⟨Q.symm.injective.comp (ht.1.1.comp τ.symm.injective),
      fun i => (Q.symm.norm_map _).trans (ht.1.2 _)⟩,?_⟩
    intro i
    apply Q.injective
    unfold δ
    rw [equivariant hq,Q.apply_symm_apply,Q.apply_symm_apply]
    change reflection mirrorNormal _ = _
    rw [ht.2]
    congr 1
    apply τ.injective
    rw [hπ,τ.apply_symm_apply,τ.apply_symm_apply]
  have de := hs δ d0 dd dv
  have hδ (t : ℝ) : Energy (dot f) (δ t) = Energy (dot f) (γ t) :=
    energyIso f _ Q.symm τ.symm
  simpa only [hδ] using de

private lemma Dir.point {a : E} {u : ℝ} (h : Dir a u) : pairPoint (a 0) (a 1) = a := by
  have hs := radius a
  rw [rho,Complex.sq_norm,Complex.normSq_apply,h.unit] at hs
  change a 0*a 0 + a 1*a 1 + a 2^2 = (1:ℝ)^2 at hs
  unfold pairPoint
  rw [show 1-(a 0)^2-(a 1)^2=(a 2)^2 by linarith,Real.sqrt_sq h.top.le,xyz_eta]

private lemma Dir.back {a : E} {u : ℝ} (h : Dir a u) :
    pairBack (a 0) (a 1) = flipZ a := by
  conv_rhs => rw [← h.point]
  unfold pairPoint pairBack
  rw [flipXYZ]

private lemma arrange {A B C : E} {u v w : ℝ} (ha : Dir A u) (hb : Dir B v) (hc : Dir C w)
    {a b m h k d : ℝ} (h1 : -a=B 0) (h2 : h=B 1)
    (h3 : b+d=A 0) (h4 : m-k=A 1) (h5 : b-d=C 0) (h6 : -m-k=C 1) :
    Set.range (oneFixed a b m h k d) = profile {A,B,C} := by
  let X := oneFixed a b m h k d
  have hx : Set.range X = {X 0} ∪ ({X 3,X 1,X 5} ∪ {X 4,X 2,X 6}) := by
    ext p
    simp only [Set.mem_range, Set.mem_union,Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl|(rfl|rfl|rfl)|(rfl|rfl|rfl))
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨6,rfl⟩
  have x1 : X 1=B := by change pairPoint (-a) h=B; rw [h1,h2,hb.point]
  have x2 : X 2=flipZ B := by change pairBack (-a) h=_; rw [h1,h2,hb.back]
  have x3 : X 3=A := by change pairPoint (b+d) (m-k)=A; rw [h3,h4,ha.point]
  have x4 : X 4=flipZ A := by change pairBack (b+d) (m-k)=_; rw [h3,h4,ha.back]
  have x5 : X 5=C := by change pairPoint (b-d) (-m-k)=C; rw [h5,h6,hc.point]
  have x6 : X 6=flipZ C := by change pairBack (b-d) (-m-k)=_; rw [h5,h6,hc.back]
  rw [x1,x2,x3,x4,x5,x6] at hx
  unfold profile
  rw [Set.image_insert_eq,Set.image_pair]
  exact hx

private lemma Dir.angle {A : E} {u : ℝ} (h : Dir A u) (t : ℝ) :
    ⟪A,circle t⟫ = rho A * Real.cos (u-t) := by
  rw [inner3,Real.cos_sub]
  change A 0*Real.cos t + A 1*Real.sin t+A 2*0=_
  rw [h.x,h.y];ring

private lemma noGap {f : ℝ → ℝ} {Y : Points 7} (hf : ShiftSeries f) (hy : Configuration Y)
    (hcrit : pairedCritical f Y) (h0 : Y 0 = root)
    {A B C : E} {u v w : ℝ} (ha : Dir A u) (hb : Dir B v) (hc : Dir C w)
    (he : Set.range Y = profile {A,B,C}) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
    (hw : w ≤ 2*Real.pi) (hv : v ≤ Real.pi) : Real.pi ≤ w ∧ w-v ≤ Real.pi := by
  have pos (t : ℝ) (h : -(Real.pi/2) < t ∧ t < Real.pi/2) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1],h.2⟩
  have hn (t : ℝ) (ht : 0 < Real.cos t) (hu' : 0 < Real.cos (u-t))
      (hv' : 0 < Real.cos (v-t)) (hw' : 0 < Real.cos (w-t)) : False := by
    have hroot : 0 < ⟪root,circle t⟫ := by
      rw [inner3]
      change 0 < 1*Real.cos t + 0*Real.sin t + (0:ℝ)*0
      linarith
    apply separator hf hy hcrit (V := circle t) rfl (by rw [h0]; exact hroot)
    have hh (x : E) (hx : x ∈ ({A,B,C} : Set E)) : 0 ≤ ⟪x,circle t⟫ := by
      rcases hx with h|h|h
      · rw [h,ha.angle]; exact mul_nonneg (norm_nonneg _) hu'.le
      · rw [h,hb.angle]; exact mul_nonneg (norm_nonneg _) hv'.le
      · rw [Set.mem_singleton_iff.mp h,hc.angle]; exact mul_nonneg (norm_nonneg _) hw'.le
    intro i
    have hi : Y i ∈ profile {A,B,C} := by rw [← he]; exact Set.mem_range_self i
    rcases hi with hi|hi|⟨x,hx,hi⟩
    · rw [Set.mem_singleton_iff.mp hi]; exact hroot.le
    · exact hh _ hi
    · rw [← hi]
      unfold flipZ reflection
      rw [inner_sub_left,real_inner_smul_left,real_inner_comm (circle t) mirrorNormal,dotN,dotN]
      change 0 ≤ ⟪x,circle t⟫ - _ * 0
      rw [mul_zero,sub_zero]
      exact hh x hx
  constructor
  · by_contra! h
    apply hn (w/2) <;> apply pos <;> constructor <;> linarith [Real.pi_pos]
  · by_contra! h
    let t := (v+w-2*Real.pi)/2
    apply hn t
    · apply pos; unfold t; constructor <;> linarith
    · apply pos; unfold t; constructor <;> linarith
    · apply pos; unfold t; constructor <;> linarith
    · rw [show w-t=(w-t-2*Real.pi)+2*Real.pi by ring,Real.cos_add_two_pi]
      apply pos; unfold t; constructor <;> linarith

private lemma domain {a b m h k d : ℝ} {A B C : E} {u v w : ℝ}
    (ha : Dir A u) (hb : Dir B v) (hc : Dir C w)
    (h1 : -a=B 0) (h2 : h=B 1) (h3 : b+d=A 0) (h4 : m-k=A 1)
    (h5 : b-d=C 0) (h6 : -m-k=C 1)
    (hy : Configuration (oneFixed a b m h k d))
    (hu : 0 ≤ u) (huv : u ≤ v) (_hvw : v ≤ w) (hw : w ≤ 2*Real.pi) (hv : v ≤ Real.pi)
    (hπ : Real.pi ≤ w) (hwv : w-v ≤ Real.pi) : sortedSeven a b m h k d := by
  have hp := Real.pi_pos
  let η := (Real.pi-v)/Real.pi
  let x := u/Real.pi
  let y := (2*Real.pi-w)/Real.pi
  have unit (b : ℝ) (hl : 0 ≤ b) (hu : b ≤ Real.pi) : b/Real.pi ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hl hp.le,(div_le_one hp).mpr hu⟩
  have hs : 0 ≤ h := by
    rw [h2,hb.y]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (hu.trans huv) hv)
  have ht : 0 ≤ m-k := by
    rw [h4,ha.y]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hu (huv.trans hv))
  have hd : 0 ≤ m+k := by
    have he := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ 2*Real.pi-w by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at he
    have hh := mul_nonneg (show 0 ≤ rho C from norm_nonneg _) he
    rw [mul_neg,← hc.y] at hh
    linarith
  have hη : Real.pi*(1-η)=v := by unfold η; field_simp; ring
  have hx : Real.pi*x=u := by unfold x; field_simp
  have hy' : Real.pi*(2-y)=w := by unfold y; field_simp;ring
  refine ⟨hy,hs,ht,hd,η,x,y,rho B,rho A,rho C,unit _ (by linarith) (by linarith),
    unit _ hu (huv.trans hv),unit _ (by linarith) (by linarith),?_,?_,
    (radUnit hb.unit).1,(radUnit ha.unit).1,(radUnit hc.unit).1,?_,?_,?_,?_,?_,?_⟩
  · unfold x η
    rw [← add_div]
    exact (div_le_one hp).mpr (by linarith)
  · unfold η y
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  · rw [hη,h1,hb.x]
  · rw [hη,h2,hb.y]
  · rw [hx,h3,ha.x]
  · rw [hx,h4,ha.y]
  · rw [hy',h5,hc.x]
  · rw [hy',h6,hc.y]

end M710Work
open M710Work

theorem verifiedM710 : M710 := by
  intro f X w σ hf hc hm hcount hp hs
  obtain ⟨Q,hQ⟩ := normalize w hm.1
  let Z := cloud X Q
  obtain ⟨hd,hf',hn⟩ := decompose hc hm hQ
  have h1 : (rim Z).ncard = 1 := hf'.trans hcount
  have h3 : (topSide Z).ncard = 3 := by
    change (rim Z).ncard+2*(topSide Z).ncard=7 at hn
    omega
  obtain ⟨P,hP⟩ := Set.ncard_eq_one.mp h1
  have hP' : P ∈ rim Z := by rw [hP];simp
  obtain ⟨T,hT,hp'⟩ := align P
  have hroot : T P=root := by
    rw [hp',radRim (cloud_unit hc hP'.1) hP'.2,hP'.2]
    rfl
  let V := T '' topSide Z
  have hV : V.ncard=3 := (Set.ncard_image_of_injective _ T.injective).trans h3
  have hu : ∀ p ∈ V, ‖p‖ = 1 ∧ 0 < p 2 := by
    rintro _ ⟨p,hp,rfl⟩
    rw [T.norm_map,preserveZ hT]
    exact ⟨cloud_unit hc hp.1,hp.2⟩
  obtain ⟨S,A,B,C,u,v,s,hS,hSr,hSV,ha,hb,hd',hl,huv,hvw,hw,hv⟩ := rays hV hu
  let U := (Q.trans T).trans S
  have hU : U w=mirrorNormal := by
    change S (T (Q w))=_
    rw [hQ,hT,hS]
  have hx : cloud X U = profile {A,B,C} := by
    have ht : T '' (flipZ '' topSide Z) = flipZ '' V := by
      unfold V
      rw [Set.image_image,Set.image_image]
      congr 1
      funext x
      exact equivariant hT x
    have he : T '' Z = profile V := by
      change Z = rim Z ∪ (topSide Z ∪ flipZ '' topSide Z) at hd
      rw [hd, Set.image_union,Set.image_union,hP,Set.image_singleton,hroot,ht]
      rfl
    have hu' : cloud X U = S '' (T '' Z) := by
      unfold Z cloud
      rw [Set.image_image,Set.image_image]
      rfl
    rw [hu',he,mapProfile S hS hSr,hSV]
  let a := -B 0
  let b := (A 0+C 0)/2
  let m := (A 1-C 1)/2
  let h := B 1
  let k := -(A 1+C 1)/2
  let d := (A 0-C 0)/2
  let Y := oneFixed a b m h k d
  have e1 : -a=B 0 := neg_neg _
  have e2 : h=B 1 := rfl
  have e3 : b+d=A 0 := by unfold b d; ring
  have e4 : m-k=A 1 := by unfold m k;ring
  have e5 : b-d=C 0 := by unfold b d;ring
  have e6 : -m-k=C 1 := by unfold m k;ring
  have hr : Set.range Y = profile {A,B,C} := arrange ha hb hd' e1 e2 e3 e4 e5 e6
  obtain ⟨τ,hτ⟩ := relabel hc (hx.trans hr.symm)
  obtain ⟨hy,hcrit⟩ := transport hc hp hs hU hτ
  obtain ⟨hπ,hwv⟩ := noGap hf hy hcrit rfl ha hb hd' hr hl huv hvw hw hv
  exact ⟨U,τ,a,b,m,h,k,d,hU,hτ,domain ha hb hd' e1 e2 e3 e4 e5 e6 hy
    hl huv hvw hw hv hπ hwv,hcrit⟩

end Sphere.Proofs
