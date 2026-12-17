import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000

namespace M720Work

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

private lemma sortedRim {F : Set E} (hF : F.Finite) (hc : F.ncard = 4)
    (hu : ∀ p ∈ F, ‖p‖ = 1 ∧ p 2 = 0) :
    ∃ t : Fin 4 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Set.Ico 0 (2*Real.pi)) ∧
      F = Set.range (circle ∘ t) ∧ Function.Injective (circle ∘ t) := by
  classical
  have h (p : E) (hp : p ∈ F) : circle (arg p) = p :=
    circleOf (hu p hp).1 (hu p hp).2
  have hi : Set.InjOn arg F := by
    intro p hp q hq he
    exact (h p hp).symm.trans ((congrArg circle he).trans (h q hq))
  have ha := hF.image arg
  have hcard : ha.toFinset.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card (arg '' F) ha, (Set.ncard_image_iff hF).mpr hi,hc]
  let e := ha.toFinset.orderIsoOfFin hcard
  let t : Fin 4 → ℝ := fun i => (e i).1
  have hm (i : Fin 4) : t i ∈ arg '' F := ha.mem_toFinset.mp (e i).2
  have hs : StrictMono t := fun i j hij => e.strictMono hij
  have hk (i : Fin 4) : circle (t i) ∈ F ∧ arg (circle (t i)) = t i := by
    obtain ⟨p,hp,he⟩ := hm i
    rw [← he, h p hp]
    exact ⟨hp,rfl⟩
  refine ⟨t,hs,?_,?_,?_⟩
  · intro i
    obtain ⟨p,_,he⟩ := hm i
    rw [← he]
    exact ⟨(polarData p).2.1,(polarData p).2.2.1⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := e.surjective
        ⟨arg p,ha.mem_toFinset.mpr ⟨p,hp,rfl⟩⟩
      exact ⟨i, (congrArg circle (show t i = arg p from congrArg Subtype.val hi)).trans (h p hp)⟩
    · rintro ⟨i,rfl⟩
      exact (hk i).1
  · intro i j he
    apply hs.injective
    exact (hk i).2.symm.trans ((congrArg arg he).trans (hk j).2)

private lemma cap {X : Points 8} (h : MaxLt X 0.53) {Q : O} {p q : E}
    (hp : p ∈ cloud X Q) (hq : q ∈ cloud X Q) (he : p ≠ q) : ⟪p,q⟫ < 0.53 := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hp
  obtain ⟨_,⟨j,rfl⟩,rfl⟩ := hq
  have hh : i ≠ j := by rintro rfl; contradiction
  rw [Q.inner_map_map]
  rcases hh.lt_or_gt with hij | hij
  · exact h i j hij
  · rw [real_inner_comm]; exact h j i hij

private lemma gap (x : ℝ) (hx : 0 ≤ x) (hc : Real.cos x < 0.53) : 1036/1024 ≤ x := by
  have step (a b t : ℝ) (ha : 0 ≤ a) (hab : b ≤ 2*a^2-1) (ht : a ≤ Real.cos t) :
      b ≤ Real.cos (2*t) := by
    rw [Real.cos_two_mul]
    nlinarith
  have h0 : 0.9980008 ≤ Real.cos ((1036/1024)/16) :=
    le_trans (by norm_num) Real.one_sub_sq_div_two_le_cos
  have h1 := step _ 0.9920111 _ (by norm_num) (by norm_num) h0
  have h2 := step _ 0.968172 _ (by norm_num) (by norm_num) h1
  have h3 := step _ 0.874714 _ (by norm_num) (by norm_num) h2
  have h4 := step _ 0.53 _ (by norm_num) (by norm_num) h3
  norm_num at h4
  by_contra! hl
  have he := Real.cos_le_cos_of_nonneg_of_le_pi hx
    (by linarith [Real.two_le_pi] : (1036:ℝ)/1024 ≤ Real.pi) hl.le
  rw [show (1036:ℝ)/1024 = 259/256 by norm_num] at he
  linarith only [hc,h4,he]

private lemma circleDot (a b : ℝ) : ⟪circle a,circle b⟫ = Real.cos (b-a) := by
  rw [inner3, Real.cos_sub]
  change Real.cos a * Real.cos b + Real.sin a * Real.sin b + 0 * (0:ℝ) = _
  ring

private noncomputable def quad (p q x y : ℝ) : Set E :=
  {circle (x+p),circle (x-p),circle (Real.pi+y-q),circle (Real.pi+y+q)}

private lemma circlePeriod (t : ℝ) : circle (t+2*Real.pi) = circle t := by
  simp [circle,Real.sin_add_two_pi,Real.cos_add_two_pi]

private lemma reverseQuad (p q x y : ℝ) :
    flipY '' quad p q x y = quad p q (-x) (-y) := by
  have hf (a : ℝ) : flipY (circle a) = circle (-a) := by
    simp [circle,flipY_xyz,Real.cos_neg,Real.sin_neg]
  have h1 : circle (-(Real.pi+y-q)) = circle (Real.pi+ -y+q) := by
    rw [← circlePeriod (-(Real.pi+y-q))]
    congr 1
    ring
  have h2 : circle (-(Real.pi+y+q)) = circle (Real.pi+ -y-q) := by
    rw [← circlePeriod (-(Real.pi+y+q))]
    congr 1
    ring
  unfold quad
  simp only [Set.image_insert_eq,Set.image_singleton,hf,h1,h2,
    show -(x+p)= -x-p by ring, show -(x-p)= -x+p by ring]
  have hset (a b c d : E) : ({b,a,d,c} : Set E) = {a,b,c,d} := by
    rw [Set.insert_comm,Set.pair_comm]
  exact hset _ _ _ _

private lemma orient {F : Set E} (hf : F.Finite) (hfour : F.ncard=4)
    (hu : ∀ p ∈ F, ‖p‖ = 1 ∧ p 2=0)
    (hcap : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ⟪p,q⟫ < 0.53) :
    ∃ (S : O) (p q x y : ℝ), S mirrorNormal = mirrorNormal ∧
      (∀ a z, S (xyz a 0 z) = xyz a 0 z) ∧ S '' F = quad p q x y ∧
      p ∈ Set.Icc ((1036:ℝ)/1024/2) (Real.pi-3*(1036/1024)/2) ∧
      q ∈ Set.Icc ((1036:ℝ)/1024/2) (Real.pi-3*(1036/1024)/2) ∧
      p+q+|y-x| ≤ Real.pi-1036/1024 ∧ 0 ≤ x ∧ x ≤ p ∧ |y| ≤ Real.pi := by
  obtain ⟨t,ht,hm,he,hi⟩ := sortedRim hf hfour hu
  have hc (i j : Fin 4) (hij : i ≠ j) : Real.cos (t j-t i) < 0.53 := by
    rw [← circleDot]
    apply hcap _ _ _ _ (hi.ne hij)
    · rw [he]; exact ⟨i,rfl⟩
    · rw [he]; exact ⟨j,rfl⟩
  have hg (i j : Fin 4) (hij : i < j) : 1036/1024 ≤ t j - t i :=
    gap _ (sub_nonneg.mpr (ht hij).le) (hc i j hij.ne)
  have g0 := hg 0 1 (by decide)
  have g1 := hg 1 2 (by decide)
  have g2 := hg 2 3 (by decide)
  have g3 : 1036/1024 ≤ t 0-t 3+2*Real.pi := by
    apply gap _ (by linarith [(hm 0).1,(hm 3).2])
    rw [Real.cos_add_two_pi]
    exact hc 3 0 (by decide)
  let p := (t 0-t 3+2*Real.pi)/2
  let q := (t 2-t 1)/2
  let x := (t 0+t 3-2*Real.pi)/2
  let y := (t 1+t 2-2*Real.pi)/2
  have hp : p ∈ Set.Icc ((1036:ℝ)/1024/2) (Real.pi-3*(1036/1024)/2) :=
    by unfold p; constructor <;> linarith
  have hq : q ∈ Set.Icc ((1036:ℝ)/1024/2) (Real.pi-3*(1036/1024)/2) :=
    by unfold q; constructor <;> linarith
  have hx : |x| ≤ p := by
    unfold x p
    apply abs_le.mpr
    constructor <;> linarith [(hm 0).1,(hm 3).2]
  have hy : |y| ≤ Real.pi := by
    unfold y
    apply abs_le.mpr
    constructor <;> linarith [(hm 1).1,(hm 2).1,(hm 1).2,(hm 2).2]
  have hc' : p+q+|y-x| ≤ Real.pi-1036/1024 := by
    rw [add_comm, ← le_sub_iff_add_le]
    unfold x y p q
    apply abs_le.mpr
    constructor <;> linarith
  have hr : F = quad p q x y := by
    have h3 : circle (x-p) = circle (t 3) := by
      rw [← circlePeriod (x-p)]
      congr 1
      unfold x p
      ring
    rw [he,quad,show x+p=t 0 by unfold x p; ring,h3,
      show Real.pi+y-q=t 1 by unfold y q; ring, show Real.pi+y+q=t 2 by unfold y q; ring]
    ext z
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rcases le_total 0 x with h|h
  · refine ⟨LinearIsometryEquiv.refl ℝ E,p,q,x,y,rfl,fun _ _ => rfl,?_,
      hp,hq,hc',h,(abs_le.mp hx).2,hy⟩
    change id '' F = _
    rw [Set.image_id,hr]
  · refine ⟨flipY,p,q,-x,-y,flipY_N,?_,?_,hp,hq,?_,neg_nonneg.mpr h,?_,?_⟩
    · intro a z; rw [flipY_xyz,neg_zero]
    · rw [hr,reverseQuad]
    · rw [show -y - -x = -(y-x) by ring,abs_neg]
      exact hc'
    · exact neg_le.mp (abs_le.mp hx).1
    · rw [abs_neg]; exact hy

private lemma pairAngle {X : Points 8} {Q : O} {P : E}
    (hc : Configuration X) (h : MaxLt X 0.53)
    (hp : P ∈ topSide (cloud X Q)) (hn : flipZ P ∈ cloud X Q) :
    (1036:ℝ)/1024/2 ≤ Real.arccos (rho P) := by
  have hd : P ≠ flipZ P := fun e => hp.2.ne ((flipFix _).mp e.symm).symm
  have hx := cap h hp.1 hn hd
  have hu := cloud_unit hc hp.1
  obtain ⟨⟨ha,hb⟩,hs⟩ := radUnit hu
  have he : ⟪P,flipZ P⟫ = 2*(rho P)^2-1 := by
    have hh : ⟪P,P⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    unfold flipZ reflection
    rw [inner_sub_right,hh,real_inner_smul_right,dotN]
    linarith
  have hg := gap (2*Real.arccos (rho P))
    (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
    (by rw [Real.cos_two_mul,Real.cos_arccos (by linarith) hb,← he];exact hx)
  linarith

private lemma radiusZ {P : E} (h : ‖P‖=1) (hz : 0 < P 2) :
    P 2 = rimRadius (rho P) := by
  unfold rimRadius
  rw [← (radUnit h).2,Real.sqrt_sq hz.le]

private lemma secondPair {P : E} {y : ℝ} (h : ‖P‖=1) (hz : 0 < P 2)
    (hy : |y| ≤ Real.pi) :
    ∃ z, |z-y| ≤ Real.pi ∧ P = turn z 1 1 (xyz (-rho P) 0 (rimRadius (rho P))) := by
  let t := arg P-Real.pi
  have lt : -Real.pi ≤ t := by unfold t; linarith [(polarData P).2.1]
  have gt : t ≤ Real.pi := by unfold t; linarith [(polarData P).2.2.1]
  have he : P = turn t 1 1 (xyz (-rho P) 0 (rimRadius (rho P))) := by
    have hp := (polarData P).2.2.2
    rw [radiusZ h hz,show arg P=t+Real.pi by unfold t;ring,
      Real.cos_add_pi,Real.sin_add_pi] at hp
    calc
      _ = _ := hp
      _ = _ := by ext i; fin_cases i <;> simp [turn,xyz] <;> ring
  have hperiod (z : ℝ) : turn (z + 2*Real.pi) 1 1 = turn z 1 1 := by
    funext p
    simp [turn,Real.sin_add_two_pi,Real.cos_add_two_pi]
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy
  by_cases hl : t-y < -Real.pi
  · refine ⟨t+2*Real.pi,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    rw [hperiod]
    exact he
  by_cases hr : Real.pi < t-y
  · refine ⟨t-2*Real.pi,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    have h' := hperiod (t-2*Real.pi)
    rw [sub_add_cancel] at h'
    rw [← h']
    exact he
  exact ⟨t,abs_le.mpr ⟨by linarith,by linarith⟩,he⟩

private lemma radius_cos {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ Real.pi) :
    rimRadius (Real.cos t)=Real.sin t := by
  unfold rimRadius
  rw [show 1-Real.cos t^2 = Real.sin t^2 by linarith [Real.sin_sq_add_cos_sq t],
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hl hu)]

private lemma rimID (a b p q x y z : ℝ) (hp : p ∈ Set.Icc 0 Real.pi)
    (hq : q ∈ Set.Icc 0 Real.pi) :
    let L := xyz a 0 (rimRadius a)
    let R := turn z 1 1 (xyz (-b) 0 (rimRadius b))
    Set.range (fourFixed a b (Real.cos p) (Real.cos q) x y z) =
      quad p q x y ∪ ({L,R} ∪ flipZ '' {L,R}) := by
  have hz : flipZ (turn z 1 1 (xyz (-b) 0 (rimRadius b))) =
      turn z 1 1 (xyz (-b) 0 (-rimRadius b)) := by
    unfold turn
    rw [flipXYZ]
    simp [xyz]
  have h4 : turn x 1 1 (xyz (Real.cos p) (rimRadius (Real.cos p)) 0) = circle (x+p) := by
    rw [radius_cos hp.1 hp.2]
    ext i; fin_cases i <;> simp [turn,circle,xyz,Real.cos_add,Real.sin_add]
  have h5 : turn x 1 1 (xyz (Real.cos p) (-rimRadius (Real.cos p)) 0) = circle (x-p) := by
    rw [radius_cos hp.1 hp.2]
    ext i; fin_cases i <;> simp [turn,circle,xyz,Real.cos_sub,Real.sin_sub]; ring
  have h6 : turn y 1 1 (xyz (-Real.cos q) (rimRadius (Real.cos q)) 0) =
      circle (Real.pi+y-q) := by
    rw [radius_cos hq.1 hq.2]
    ext i; fin_cases i <;> simp [turn,circle,xyz,Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add,Real.cos_pi,Real.sin_pi]; ring
  have h7 : turn y 1 1 (xyz (-Real.cos q) (-rimRadius (Real.cos q)) 0) =
      circle (Real.pi+y+q) := by
    rw [radius_cos hq.1 hq.2]
    ext i; fin_cases i <;> simp [turn,circle,xyz,Real.cos_add,Real.sin_add,Real.cos_pi,
      Real.sin_pi]
  dsimp only
  rw [Set.image_pair,flipXYZ,hz]
  let V := fourFixed a b (Real.cos p) (Real.cos q) x y z
  have H4 : V 4 = circle (x+p) := h4
  have H5 : V 5 = circle (x-p) := h5
  have H6 : V 6 = circle (Real.pi+y-q) := h6
  have H7 : V 7 = circle (Real.pi+y+q) := h7
  have hr : Set.range V =
      {V 4,V 5,V 6,V 7} ∪ ({V 0,V 2} ∪ {V 1,V 3}) := by
    ext t
    simp only [Set.mem_range,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · rintro ((rfl|rfl|rfl|rfl)|(rfl|rfl)|(rfl|rfl))
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
      · exact ⟨7,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨3,rfl⟩
  rw [H4,H5,H6,H7] at hr
  exact hr

end M720Work
open M720Work

theorem verifiedM720 (hM415 : M415) : M720 := by
  clear hM415
  intro X w hc hmax hm hcount
  obtain ⟨Q,hQ⟩ := normalize w hm.1
  let C := cloud X Q
  obtain ⟨hd,hf,hn⟩ := decompose hc hm hQ
  have h4 : (rim C).ncard = 4 := hf.trans hcount
  have h2 : (topSide C).ncard = 2 := by
    change (rim C).ncard+2*(topSide C).ncard=8 at hn
    omega
  obtain ⟨P,R,hP,hR,horder,hu⟩ :
      ∃ P R, P ∈ topSide C ∧ R ∈ topSide C ∧ rho R ≤ rho P ∧ topSide C = {P,R} := by
    obtain ⟨p,q,_,he⟩ := Set.ncard_eq_two.mp h2
    rcases le_total (rho q) (rho p) with h|h
    · exact ⟨p,q,by rw [he]; simp,by rw [he]; simp,h,he⟩
    · exact ⟨q,p,by rw [he]; simp,by rw [he]; simp,h,he.trans (Set.pair_comm _ _)⟩
  have hPu : ‖P‖ = 1 := cloud_unit hc hP.1
  have hRu : ‖R‖ = 1 := cloud_unit hc hR.1
  have hflip (p : E) (hp : p ∈ topSide C) : flipZ p ∈ C := by
    change C = rim C ∪ (topSide C ∪ flipZ '' topSide C) at hd
    rw [hd]
    exact Or.inr (Or.inr ⟨p,hp,rfl⟩)
  have hl := pairAngle hc hmax hP (hflip P hP)
  have hmb := (radUnit hRu).1
  have hla := (radUnit hPu).1
  obtain ⟨T,hT,hp⟩ := align P
  let F := T '' rim C
  have hfin : C.Finite := (Set.finite_range X).image Q
  have hf' : F.Finite := (hfin.subset (show rim C ⊆ C from fun _ h => h.1)).image T
  have h4' : F.ncard=4 := (Set.ncard_image_of_injective _ T.injective).trans h4
  have hunit : ∀ p ∈ F, ‖p‖=1 ∧ p 2=0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(T.norm_map _).trans (cloud_unit hc hp.1), (preserveZ hT _).trans hp.2⟩
  have hcap : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ⟪p,q⟫ < 0.53 := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn
    rw [T.inner_map_map]
    exact cap hmax hp.1 hq.1 (fun e => hn (congrArg T e))
  obtain ⟨S,p,q,x,y,hS,hfix,hquad,hp',hq',hdist,hx,hxp,hy⟩ := orient hf' h4' hunit hcap
  let U := T.trans S
  have hU : U mirrorNormal = mirrorNormal := by
    change S (T mirrorNormal) = _
    rw [hT,hS]
  have hpa : U P = xyz (rho P) 0 (rimRadius (rho P)) := by
    change S (T P) = _
    rw [hp,hfix,radiusZ hPu hP.2]
  have hrt : 0 < U R 2 := by rw [preserveZ hU]; exact hR.2
  obtain ⟨z,hz,hr⟩ := secondPair ((U.norm_map R).trans hRu) hrt hy
  rw [rho_preserved hU] at hr
  let Y := fourFixed (rho P) (rho R) (Real.cos p) (Real.cos q) x y z
  have hY : cloud X (Q.trans U) = Set.range Y := by
    have hC : cloud X (Q.trans U) = U '' C := by
      unfold C cloud
      rw [Set.image_image];rfl
    have hF : U '' rim C = quad p q x y := by
      unfold F at hquad
      rw [Set.image_image] at hquad
      exact hquad
    have hcomm : U '' (flipZ '' topSide C) = flipZ '' (U '' topSide C) := by
      rw [Set.image_image,Set.image_image]
      congr 1
      funext u
      exact equivariant hU u
    have hP' : p ∈ Set.Icc 0 Real.pi := ⟨by linarith [hp'.1],by linarith [hp'.2]⟩
    have hQ' : q ∈ Set.Icc 0 Real.pi := ⟨by linarith [hq'.1],by linarith [hq'.2]⟩
    change C = rim C ∪ (topSide C ∪ flipZ '' topSide C) at hd
    unfold Y
    rw [rimID _ _ _ _ _ _ _ hP' hQ', hC,hd,Set.image_union,Set.image_union,hF,hcomm,hu,
      Set.image_pair,hpa,hr]
  obtain ⟨σ,hσ⟩ := relabel hc hY
  refine ⟨Q.trans U,σ,rho P,rho R,Real.cos p,Real.cos q,x,y,z,?_,hσ,
    Real.arccos (rho P),Real.arccos (rho R),p,q,hl,Real.arccos_le_arccos horder,
    Real.arccos_le_pi_div_two.mpr hmb.1,hp',hq',hdist,hx,hxp,hz,
    (Real.cos_arccos (by linarith [hla.1]) hla.2).symm,
    (Real.cos_arccos (by linarith [hmb.1]) hmb.2).symm,rfl,rfl⟩
  change U (Q w)=_
  rw [hQ,hU]

end Sphere.Proofs
