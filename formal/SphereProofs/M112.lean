import SphereTasks.Part1A
import SphereTasks.Part1C
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory

open scoped RealInnerProductSpace Topology
open Filter MeasureTheory

namespace M112

private lemma gram_bound {x y x' y' : E} (hx : ‖x‖ = 1) (hy : ‖y'‖ = 1)
    {r : ℝ} (a : ‖x-x'‖ ≤ r) (b : ‖y-y'‖ ≤ r) :
    dist ⟪x,y⟫ ⟪x',y'⟫ ≤ 2*r := by
  rw [Real.dist_eq,show ⟪x,y⟫-⟪x',y'⟫ = ⟪x,y-y'⟫ + ⟪x-x',y'⟫ by
    rw [inner_sub_right,inner_sub_left];ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  rw [hx,hy,one_mul,mul_one,two_mul]
  exact add_le_add b a

/-- A local lower bound in the quotient. For a centre symmetry the chosen
    Gram entries recover the parameters, and every other permutation has a
    strictly positive Gram discrepancy near the centre. -/
private lemma lower {ι : Type} [Fintype ι] {n : ℕ} (T : Set (ShapeSpace n))
    (X : (ι → ℝ) → Points n) (p : ι → ℝ) (hc : ContinuousAt X p)
    (hu : ∀ᶠ x in 𝓝 p, UnitPoints (X x) ∧ shape (X x) ∈ T)
    (coords : ∀ σ : Equiv.Perm (Fin n),
      (∀ i j, ⟪X p i,X p j⟫ = ⟪X p (σ i),X p (σ j)⟫) →
      ∀ l : ι, ∃ i j, ∀ᶠ x in 𝓝 p,
        ⟪X x i,X x j⟫ = x l ∧ ⟪X x (σ i),X x (σ j)⟫ = x l) :
    (Fintype.card ι : ENNReal) ≤ dimH T := by
  classical
  have gap : ∀ᶠ z : (ι → ℝ) × (ι → ℝ) in 𝓝 (p,p),
      ∀ (σ : Equiv.Perm (Fin n)) (l : ι), ∃ i j,
        dist (z.1 l) (z.2 l) ≤ dist ⟪X z.1 i,X z.1 j⟫ ⟪X z.2 (σ i),X z.2 (σ j)⟫ := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun l => ?_
    by_cases h : ∀ i j, ⟪X p i,X p j⟫ = ⟪X p (σ i),X p (σ j)⟫
    · obtain ⟨i,j,hij⟩ := coords σ h l
      exact (hij.prod_nhds hij).mono fun z hz => ⟨i,j,by rw [hz.1.1,hz.2.2]⟩
    push Not at h
    obtain ⟨i,j,hij⟩ := h
    have h₁ (i : Fin n) : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) => X z.1 i) (p,p) :=
      (continuous_apply i).continuousAt.comp (hc.comp continuousAt_fst)
    have h₂ (i : Fin n) : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) => X z.2 i) (p,p) :=
      (continuous_apply i).continuousAt.comp (hc.comp continuousAt_snd)
    have h₃ : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) => dist (z.1 l) (z.2 l)) (p,p) := by
      fun_prop
    have gt := h₃.eventually_lt (((h₁ i).inner (h₁ j)).dist ((h₂ (σ i)).inner (h₂ (σ j))))
      (by simpa using dist_pos.mpr hij)
    exact gt.mono fun z hz => ⟨i,j,hz.le⟩
  rw [Filter.eventually_iff,nhds_prod_eq] at gap
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp gap
  let W := (U ∩ V) ∩ {x | UnitPoints (X x) ∧ shape (X x) ∈ T}
  have hW : W ∈ 𝓝 p := inter_mem (inter_mem hU hV) hu
  let f := fun x : W => shape (X x.val)
  have hf : AntilipschitzWith 2 f := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    simp only [NNReal.coe_ofNat]
    let r := dist (f x) (f y)
    obtain ⟨Q,σ,hσ⟩ := (shape_dist_le_iff (X x.val) (X y.val)
      (show 0 ≤ r from dist_nonneg)).mp le_rfl
    change dist x.val y.val ≤ 2*r
    apply (dist_pi_le_iff (by unfold r; positivity)).mpr
    intro l
    obtain ⟨i,j,hij⟩ := hUV (show (x.val,y.val) ∈ U ×ˢ V from ⟨x.property.1.1,y.property.1.2⟩) σ l
    have bound := gram_bound (x.property.2.1 i)
      ((Q.norm_map _).trans (y.property.2.1 (σ j))) (hσ i) (hσ j)
    rw [Q.inner_map_map] at bound
    exact hij.trans bound
  have hw : dimH (Set.univ : Set W) = (Fintype.card ι : ENNReal) := by
    have key : Isometry ((↑) : W → (ι → ℝ)) := isometry_subtype_coe
    rw [←key.dimH_image,Set.image_univ,Subtype.range_coe,
      Real.dimH_of_mem_nhds hW,Module.finrank_pi]
  rw [←hw]
  refine (hf.le_dimH_image _).trans (dimH_mono ?_)
  rintro _ ⟨x,_,rfl⟩
  exact x.property.2.2
noncomputable section

private theorem coord (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

private theorem unit {a b c : ℝ} (h : a^2 + b^2 + c^2 = 1) :
    ‖xyz a b c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [EuclideanSpace.norm_sq_eq,xyz,Fin.sum_univ_three] using h

private theorem perm {X : Points 8} (hx : Function.Injective X) {Q : O}
    (h : Preserves X Q) : ∃ σ : Equiv.Perm (Fin 8), ∀ i, Q (X i) = X (σ i) := by
  have hh (i) : ∃ j, Q (X i) = X j := by
    have h' : Q (X i) ∈ Set.range X := h ▸ Set.mem_image_of_mem Q (Set.mem_range_self i)
    obtain ⟨j,hj⟩ := h'
    exact ⟨j,hj.symm⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro i j hij
    apply hx
    apply Q.injective
    rw [hf,hf,hij]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

private def grams (X : Points 8) (σ : Equiv.Perm (Fin 8)) : Prop :=
  ∀ i j, ⟪X i,X j⟫ = ⟪X (σ i),X (σ j)⟫

private theorem perm_grams {X : Points 8} {Q : O} {σ : Equiv.Perm (Fin 8)}
    (h : ∀ i, Q (X i) = X (σ i)) : grams X σ := by
  intro i j
  rw [← h,← h,Q.inner_map_map]

private theorem stable {ι : Type} [Fintype ι] {p : ι → ℝ}
    {X : (ι → ℝ) → Points 8} (hx : ContinuousAt X p) :
    ∀ᶠ x in 𝓝 p, ∀ σ, grams (X x) σ → grams (X p) σ := by
  apply eventually_all.mpr
  intro σ
  by_cases he : grams (X p) σ
  · exact Eventually.of_forall fun _ _ => he
  unfold grams at he
  push Not at he
  obtain ⟨i,j,hij⟩ := he
  have hc (i : Fin 8) : ContinuousAt (fun x => X x i) p :=
    (continuous_apply i).continuousAt.comp hx
  have ha : ∀ᶠ x in 𝓝 p, ⟪X x i,X x j⟫ - ⟪X x (σ i),X x (σ j)⟫ ≠ 0 :=
    (((hc i).inner (hc j)).sub ((hc (σ i)).inner (hc (σ j)))).eventually_ne
      (sub_ne_zero.mpr hij)
  exact ha.mono fun _ h hh => (h (sub_eq_zero.mpr (hh _ _))).elim

private abbrev A := xyz 0 0 1
private abbrev B := xyz 1 0 0
private abbrev C := xyz 0 1 0

private theorem rep (x : E) : x = x 0 • B + x 1 • C + x 2 • A := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [xyz,A,B,C]

private theorem xyz_ct {α : Type} [TopologicalSpace α] {x : α} {a b c : α → ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x) :
    ContinuousAt (fun y => xyz (a y) (b y) (c y)) x := by
  unfold xyz
  fun_prop

namespace Free

private abbrev Idx := Unit ⊕ Unit ⊕ Fin 6
private abbrev J := Unit ⊕ Fin 6 ⊕ Fin 6
private def e : Fin 8 ≃ Idx := Fintype.equivOfCardEq (by simp [Idx])
private abbrev u := e.symm (.inl ())
private abbrev v := e.symm (.inr (.inl ()))
private abbrev w (j : Fin 6) := e.symm (.inr (.inr j))

private theorem cases8 (i : Fin 8) : i = u ∨ i = v ∨ ∃ j, i = w j := by
  rcases h : e i with ⟨⟩|⟨⟩|j
  · exact Or.inl (e.eq_symm_apply.mpr h)
  · exact Or.inr (Or.inl (e.eq_symm_apply.mpr h))
  · exact Or.inr (Or.inr ⟨j,e.eq_symm_apply.mpr h⟩)

private abbrev t (p : J → ℝ) := p (.inl ())
private abbrev z (p : J → ℝ) (j : Fin 6) := p (.inr (.inl j))
private abbrev d (p : J → ℝ) (j : Fin 6) := p (.inr (.inr j))
private def r (p : J → ℝ) := Real.sqrt (1 - t p ^ 2)
private def x (p : J → ℝ) (j : Fin 6) := (d p j - t p*z p j) / r p
private def y (p : J → ℝ) (j : Fin 6) := Real.sqrt (1 - x p j ^ 2 - z p j ^ 2)

private def X (p : J → ℝ) : Points 8 := fun i => match e i with
  | .inl _ => A
  | .inr (.inl _) => xyz (r p) 0 (t p)
  | .inr (.inr j) => xyz (x p j) (y p j) (z p j)

@[simp] private theorem Xu (p) : X p u = A := by simp [X,u]
@[simp] private theorem Xv (p) : X p v = xyz (r p) 0 (t p) := by simp [X,v]
@[simp] private theorem Xw (p j) : X p (w j) = xyz (x p j) (y p j) (z p j) := by simp [X,w]

private def p₀ : J → ℝ
  | .inl _ => 0
  | .inr (.inl j) => (j.val+3:ℝ)/10
  | .inr (.inr _) => 1/5

private theorem z₀ (j : Fin 6) : 1/5 < z p₀ j ∧ z p₀ j ≤ 4/5 := by
  have h : (j.val:ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
  have h' : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  simp only [z,p₀]
  constructor <;> linarith

@[simp] private theorem r₀ : r p₀ = 1 := by simp [r,t,p₀]
@[simp] private theorem x₀ (j) : x p₀ j = 1/5 := by simp [x,t,d,p₀]
private theorem y₀ (j) : 0 < y p₀ j := by
  obtain ⟨a,b⟩ := z₀ j
  unfold y
  rw [x₀]
  apply Real.sqrt_pos_of_pos
  nlinarith

private theorem continuous_r : ContinuousAt r p₀ := by
  exact (continuousAt_const.sub ((continuous_apply _).continuousAt.pow 2)).sqrt
private theorem continuous_x (j) : ContinuousAt (fun p => x p j) p₀ := by
  have hd : ContinuousAt (fun p => d p j - t p*z p j) p₀ := by
    unfold d t z
    fun_prop
  have hr : r p₀ ≠ 0 := by rw [r₀];norm_num
  exact hd.div continuous_r hr
private theorem continuous_y (j) : ContinuousAt (fun p => y p j) p₀ := by
  exact ((continuousAt_const.sub ((continuous_x j).pow 2)).sub
    ((continuous_apply _).continuousAt.pow 2)).sqrt
private theorem continuous_X : ContinuousAt X p₀ := by
  apply continuousAt_pi.mpr
  intro i
  rcases cases8 i with rfl|rfl|⟨j,rfl⟩
  · simp only [Xu]; exact continuousAt_const
  · simp only [Xv]
    exact xyz_ct continuous_r continuousAt_const (continuous_apply _).continuousAt
  · simp only [Xw]
    exact xyz_ct (continuous_x j) (continuous_y j) (continuous_apply _).continuousAt

private theorem g₁ (p j) : ⟪X p u,X p (w j)⟫ = z p j := by
  rw [Xu,Xw,coord]
  simp [A,xyz]
private theorem g₂ {p} (hr : 0 < r p) (j) : ⟪X p v,X p (w j)⟫ = d p j := by
  rw [Xv,Xw,coord]
  simp [xyz,x,mul_div_cancel₀ _ hr.ne']
private theorem g₀ (p) : ⟪X p u,X p v⟫ = t p := by
  rw [Xu,Xv,coord]
  simp [A,xyz]

private theorem zero {i j} (h : ⟪X p₀ i,X p₀ j⟫ = 0) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  rcases cases8 i with rfl|rfl|⟨a,rfl⟩ <;> rcases cases8 j with rfl|rfl|⟨b,rfl⟩
  · rw [Xu,coord] at h; simp [A,xyz] at h
  · exact Or.inl ⟨rfl,rfl⟩
  · rw [g₁] at h; linarith [(z₀ b).1]
  · exact Or.inr ⟨rfl,rfl⟩
  · rw [Xv,coord,r₀] at h; norm_num [xyz,t,p₀] at h
  · rw [g₂ (by simp)] at h; norm_num [d,p₀] at h
  · rw [real_inner_comm,g₁] at h; linarith [(z₀ a).1]
  · rw [real_inner_comm,g₂ (by simp)] at h; norm_num [d,p₀] at h
  · rw [Xw,Xw,coord,x₀,x₀] at h
    simp [xyz] at h
    have za : 0 < z p₀ a := by linarith [(z₀ a).1]
    have zb : 0 < z p₀ b := by linarith [(z₀ b).1]
    have ya := y₀ a
    have yb := y₀ b
    nlinarith [mul_pos ya yb,mul_pos za zb]

private theorem rigid (σ : Equiv.Perm (Fin 8)) (h : grams (X p₀) σ) :
    ∀ i, σ i = i := by
  have h0 : ⟪X p₀ (σ u),X p₀ (σ v)⟫ = 0 := by rw [← h,g₀]; rfl
  have nz (j) : ⟪X p₀ u,X p₀ (w j)⟫ ≠ 0 := by
    rw [g₁]
    linarith [(z₀ j).1]
  have h1 : σ u = u ∧ σ v = v := by
    rcases zero h0 with hp|hp
    · exact hp
    have hh := h u (w 0)
    rw [g₁,hp.1] at hh
    rcases cases8 (σ (w 0)) with h2|h2|⟨b,h2⟩
    · rw [h2,real_inner_comm,g₀] at hh; norm_num [z,t,p₀] at hh
    · rw [h2,Xv,coord,r₀] at hh; norm_num [xyz,z,t,p₀] at hh
    · rw [h2,g₂ (by simp)] at hh; norm_num [z,d,p₀] at hh
  intro i
  rcases cases8 i with rfl|rfl|⟨a,rfl⟩
  · exact h1.1
  · exact h1.2
  have hh := h u (w a)
  rw [g₁,h1.1] at hh
  rcases cases8 (σ (w a)) with h2|h2|⟨b,h2⟩
  · rw [h2,Xu,coord] at hh; simp [A,xyz] at hh
    linarith [(z₀ a).2]
  · rw [h2,g₀] at hh; exact (nz a (by rw [g₁,hh];rfl)).elim
  · rw [h2,g₁] at hh
    have he : a = b := by
      apply Fin.ext
      have he' : (a.val:ℝ) = b.val := by simp only [z,p₀] at hh; linarith
      exact_mod_cast he'
    exact h2.trans (congrArg w he.symm)

private theorem injective {p} (h : ∀ σ, grams (X p) σ → ∀ i, σ i = i) :
    Function.Injective (X p) := by
  intro i j hij
  have hx (k) : X p (Equiv.swap i j k) = X p k := by
    by_cases h1 : k = i
    · rw [h1,Equiv.swap_apply_left,hij]
    by_cases h2 : k = j
    · rw [h2,Equiv.swap_apply_right,hij]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have he := h (Equiv.swap i j) (by intro a b; rw [hx,hx]) i
  exact (Equiv.swap_apply_left i j).symm.trans he |>.symm

private theorem group {p} (hr : 0 < r p) (hy : 0 < y p 0)
    (hrigid : ∀ σ, grams (X p) σ → ∀ i, σ i = i) : FullGroup (X p) = C1 := by
  ext g
  constructor
  · rintro ⟨⟨Q,rfl⟩,hQ⟩
    obtain ⟨σ,hσ⟩ := perm (injective hrigid) hQ
    have hh (i) : Q (X p i) = X p i := by rw [hσ,hrigid σ (perm_grams hσ)]
    change (Q : E → E) = id
    funext a
    change Q a = a
    have H (i) : ⟪Q a,X p i⟫ = ⟪a,X p i⟫ := by
      conv_lhs => rw [← hh i]
      rw [Q.inner_map_map]
    have h₂ := H u
    rw [Xu,coord,coord] at h₂
    simp [A,xyz] at h₂
    have hx := H v
    rw [Xv,coord,coord,h₂] at hx
    simp [xyz] at hx
    have h₀ : Q a 0 = a 0 := hx.resolve_right hr.ne'
    have hy' := H (w 0)
    rw [Xw,coord,coord,h₂,h₀] at hy'
    simp [xyz] at hy'
    have h₁ : Q a 1 = a 1 := hy'.resolve_right hy.ne'
    apply PiLp.ext
    intro i
    fin_cases i <;> assumption
  · rintro (rfl : g = id)
    exact ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,Set.image_id _⟩

private theorem singleton (a : E) : orbit C1 a = {a} := by
  ext b
  constructor
  · rintro ⟨_,(rfl : _ = id),rfl⟩
    rfl
  · rintro (rfl : b = a)
    exact ⟨_,rfl,rfl⟩

private abbrev T := Shapes (fun Z : Points 8 => HasType Z C1 [1,1,1,1,1,1,1,1])

private theorem free {p} (hr : 0 < r p) (hy : ∀ j, 0 < y p j)
    (hrigid : ∀ σ, grams (X p) σ → ∀ i, σ i = i) :
    UnitPoints (X p) ∧ shape (X p) ∈ T := by
  have hu : UnitPoints (X p) := by
    intro i
    rcases cases8 i with rfl|rfl|⟨j,rfl⟩
    · rw [Xu]; exact unit (by norm_num)
    · rw [Xv]
      apply unit
      rw [r,Real.sq_sqrt (Real.sqrt_pos.mp hr).le]
      ring
    · rw [Xw]
      apply unit
      rw [y,Real.sq_sqrt (Real.sqrt_pos.mp (hy j)).le]
      ring
  have hi := injective hrigid
  have hg := group hr (hy 0) hrigid
  refine ⟨hu,X p,⟨hi,hu⟩,⟨⟨LinearIsometryEquiv.refl ℝ E,hg⟩,?_⟩,rfl⟩
  rw [hg]
  refine ⟨X p,?_,?_⟩
  · intro i
    refine ⟨Set.mem_range_self i,?_⟩
    rw [singleton,Set.ncard_singleton]
    change Fin 8 at i
    fin_cases i <;> rfl
  · rintro _ ⟨i,rfl⟩
    refine ⟨i,by simp [singleton],?_⟩
    intro j hj
    rw [singleton] at hj
    exact (hi hj).symm

private theorem dim : (13:ENNReal) ≤ dimH T := by
  have hr : ∀ᶠ p in 𝓝 p₀, 0 < r p :=
    continuous_r.eventually (lt_mem_nhds (by simp))
  have hy : ∀ᶠ p in 𝓝 p₀, ∀ j, 0 < y p j :=
    eventually_all.mpr fun j => (continuous_y j).eventually (lt_mem_nhds (y₀ j))
  have hu : ∀ᶠ p in 𝓝 p₀, UnitPoints (X p) ∧ shape (X p) ∈ T := by
    filter_upwards [hr,hy,stable continuous_X] with p hp hy' hs
    exact free hp hy' (fun σ h => rigid σ (hs σ h))
  have hc : (Fintype.card J : ENNReal) = 13 := by simp [J]
  rw [←hc]
  apply lower T X p₀ continuous_X hu
  intro σ h j
  have he := rigid σ h
  rcases j with ⟨⟩|j|j
  · exact ⟨u,v,Eventually.of_forall fun p => by rw [he,he,g₀]; exact ⟨rfl,rfl⟩⟩
  · exact ⟨u,w j,Eventually.of_forall fun p => by rw [he,he,g₁]; exact ⟨rfl,rfl⟩⟩
  · exact ⟨v,w j,hr.mono fun p hp => by rw [he,he,g₂ hp]; exact ⟨rfl,rfl⟩⟩

end Free

namespace Pairs

private abbrev J := Fin 4
private def e : Fin 8 ≃ J × Bool := Fintype.equivOfCardEq (by simp [J])
private abbrev idx (j : J) (b : Bool) := e.symm (j,b)
private def s (b : Bool) : ℝ := if b then -1 else 1
private def z (p : J → ℝ) (j : J) := Real.sqrt ((1 + p j)/2)
private def r (p : J → ℝ) (j : J) := Real.sqrt ((1 - p j)/2)
private def P (p : J → ℝ) (j : J) (b : Bool) :=
  if j = 0 then xyz (s b*r p j) 0 (z p j) else xyz 0 (s b*r p j) (z p j)
private def X (p : J → ℝ) : Points 8 := fun i => P p (e i).1 (e i).2

@[simp] private theorem atidx (p j b) : X p (idx j b) = P p j b := by simp [X,idx]
private theorem cz (p j b) : (P p j b) 2 = z p j := by unfold P;split <;> simp [xyz]
private theorem plus (p j) : P p j false + P p j true = (2*z p j) • A := by
  apply PiLp.ext
  intro i
  unfold P
  split <;> fin_cases i <;> simp [xyz,A,s] <;> ring
private theorem sign (b) : Sign (s b) := by cases b <;> simp [Sign,s]

private structure Good (p : J → ℝ) : Prop where
  hz : ∀ j, 0 < z p j
  hr : ∀ j, 0 < r p j
  inj : Function.Injective (z p)

private theorem zsq {p} (h : Good p) (j) : z p j ^ 2 = (1 + p j)/2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (h.hz j)).le
private theorem rsq {p} (h : Good p) (j) : r p j ^ 2 = (1 - p j)/2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (h.hr j)).le
private theorem unit_points {p} (h : Good p) : UnitPoints (X p) := by
  intro i
  unfold X P
  split <;> apply unit <;> rcases sign (e i).2 with ha|ha <;>
    rw [ha] <;> nlinarith [rsq h (e i).1,zsq h (e i).1]
private theorem edge {p} (h : Good p) {j : J} {b c} (hbc : b ≠ c) :
    ⟪P p j b,P p j c⟫ = p j := by
  rw [coord]
  unfold P
  split <;> cases b <;> cases c <;> first
  | exact (hbc rfl).elim
  | simp [s,xyz]; nlinarith [rsq h j,zsq h j]
private theorem inj {p} (h : Good p) : Function.Injective (X p) := by
  intro i k he
  change P p (e i).1 (e i).2 = P p (e k).1 (e k).2 at he
  have hj := congrArg (fun x : E => x 2) he
  simp only [cz] at hj
  have eq := h.inj hj
  rw [← eq] at he
  apply e.injective
  refine Prod.ext eq ?_
  by_contra hne
  have he' := edge (j:=(e i).1) h hne
  rw [← he] at he'
  have hu := unit_points h i
  rw [real_inner_self_eq_norm_sq] at he'
  change ‖P p (e i).1 (e i).2‖ = 1 at hu
  rw [hu] at he'
  nlinarith [rsq h (e i).1,sq_pos_of_pos (h.hr (e i).1)]

private theorem total (p) :
    ∑ i, X p i = (∑ j, 2*z p j) • A := by
  rw [← e.symm.sum_comp (X p),Fintype.sum_prod_type,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool]
  change X p (idx j true) + X p (idx j false) = _
  rw [atidx,atidx,add_comm,plus]

private theorem preserve {p} (h : Good p) {σ} (hh : grams (X p) σ) (i) :
    (e (σ i)).1 = (e i).1 := by
  have he : ⟪X p i,∑ j, X p j⟫ = ⟪X p (σ i),∑ j, X p j⟫ := by
    rw [inner_sum,inner_sum]
    conv_rhs => rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun j _ => hh i j
  have ha (k) : ⟪X p k,A⟫ = z p (e k).1 := by
    rw [coord]
    simp [X,A,xyz,cz]
  rw [total,real_inner_smul_right,real_inner_smul_right,ha,ha] at he
  have hs : 0 < ∑ j, 2*z p j :=
    Finset.sum_pos (fun j _ => mul_pos (by norm_num) (h.hz j)) Finset.univ_nonempty
  exact h.inj (mul_left_cancel₀ hs.ne' he.symm)

private def diag (a b : ℝ) (x : E) := xyz (a*x 0) (b*x 1) (x 2)

private theorem member (g : E → E) :
    g ∈ C2v ↔ ∃ a b, Sign a ∧ Sign b ∧ g = diag a b := by
  constructor
  · rintro ⟨j,b,hb,rfl⟩
    fin_cases j
    · exact ⟨1,b,Or.inl rfl,hb,by funext x; simp [turn,diag]⟩
    · exact ⟨-1,-b,Or.inr rfl,by rcases hb with rfl|rfl <;> simp [Sign],
        by funext x; simp [turn,diag]⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    rcases ha with rfl|rfl
    · exact ⟨0,b,hb,by funext x; simp [turn,diag]⟩
    · exact ⟨1,-b,by rcases hb with rfl|rfl <;> simp [Sign],
        by funext x; simp [turn,diag]⟩

private theorem member_isom {g} (hg : g ∈ C2v) : ∃ Q : O, (Q : E → E) = g := by
  obtain ⟨a,b,ha,hb,rfl⟩ := (member g).mp hg
  let f : E →ₗ[ℝ] E :=
    { toFun := diag a b
      map_add' x y := by
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [diag,xyz,mul_add]
      map_smul' r x := by
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [diag,xyz] <;> ring }
  have hn (x : E) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      simp [f,diag,xyz,Fin.sum_univ_three]
  let R : E →ₗᵢ[ℝ] E := ⟨f,hn⟩
  exact ⟨R.toLinearIsometryEquiv rfl,rfl⟩

private theorem act (p j i) {g} (hg : g ∈ C2v) :
    ∃ b, g (P p j i) = P p j b := by
  obtain ⟨a,b,ha,hb,rfl⟩ := (member g).mp hg
  by_cases hj : j = 0
  · rcases ha with rfl|rfl
    · exact ⟨i,by simp [P,hj,diag,xyz]⟩
    · exact ⟨!i,by cases i <;> simp [P,hj,diag,xyz,s]⟩
  · rcases hb with rfl|rfl
    · exact ⟨i,by simp [P,hj,diag,xyz]⟩
    · exact ⟨!i,by cases i <;> simp [P,hj,diag,xyz,s]⟩

private theorem group {p} (h : Good p) : FullGroup (X p) = C2v := by
  ext g
  constructor
  · rintro ⟨⟨Q,rfl⟩,hQ⟩
    obtain ⟨σ,hσ⟩ := perm (inj h) hQ
    have hp := preserve h (perm_grams hσ)
    have he (j b) : Q (P p j b) = P p j (e (σ (idx j b))).2 := by
      rw [←atidx,hσ]
      unfold X
      rw [hp]
      simp [idx]
    have hA : Q A = A := by
      have hs : 0 < ∑ j, 2*z p j :=
        Finset.sum_pos (fun j _ => mul_pos (by norm_num) (h.hz j)) Finset.univ_nonempty
      have hh : Q (∑ i, X p i) = ∑ i, X p i := by
        rw [map_sum]
        simp only [hσ]
        exact Equiv.sum_comp σ (X p)
      rw [total,map_smul] at hh
      exact smul_right_injective E hs.ne' hh
    let a := (e (σ (idx 0 false))).2
    let b := (e (σ (idx 1 false))).2
    refine (member _).mpr ⟨s a,s b,sign a,sign b,?_⟩
    funext v
    have h₂ : Q v 2 = v 2 := by
      have hh := Q.inner_map_map v A
      rw [hA,coord,coord] at hh
      simpa [A,xyz] using hh
    have h₀ : Q v 0 = s a * v 0 := by
      have hh := Q.inner_map_map v (P p 0 false)
      rw [he,coord,coord,h₂] at hh
      change (Q v) 0 * (s a*r p 0) + (Q v) 1 * 0 + v 2*z p 0 =
        v 0*(s false*r p 0) + v 1*0 + v 2*z p 0 at hh
      apply mul_right_cancel₀ (h.hr 0).ne'
      rcases sign a with ha|ha <;> rw [ha] at hh ⊢ <;>
        simp only [s, Bool.false_eq_true, ↓reduceIte] at hh <;> linarith
    have h₁ : Q v 1 = s b * v 1 := by
      have hh := Q.inner_map_map v (P p 1 false)
      rw [he,coord,coord,h₂] at hh
      change (Q v) 0 * 0 + (Q v) 1 * (s b*r p 1) + v 2*z p 1 =
        v 0*0 + v 1*(s false*r p 1) + v 2*z p 1 at hh
      apply mul_right_cancel₀ (h.hr 1).ne'
      rcases sign b with hb|hb <;> rw [hb] at hh ⊢ <;>
        simp only [s, Bool.false_eq_true, ↓reduceIte] at hh <;> linarith
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro hg
    obtain ⟨Q,rfl⟩ := member_isom hg
    refine ⟨⟨Q,rfl⟩,?_⟩
    refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_image_of_injective _ Q.injective])
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨b,hb⟩ := act p (e i).1 (e i).2 hg
    exact ⟨idx (e i).1 b,(atidx _ _ _).trans hb.symm⟩

private theorem orbit_eq (p j) : orbit C2v (P p j false) = {P p j false,P p j true} := by
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨b,hb⟩ := act p j false hg
    rw [hb]
    cases b <;> simp
  · rintro (rfl|hy)
    · exact ⟨diag 1 1,(member _).mpr ⟨1,1,Or.inl rfl,Or.inl rfl,rfl⟩,by
        unfold P
        split <;> simp [diag,xyz]⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨diag (-1) (-1),(member _).mpr ⟨-1,-1,Or.inr rfl,Or.inr rfl,rfl⟩,by
        rw [hy]
        unfold P
        split <;> simp [diag,xyz,s]⟩

private abbrev T := Shapes (fun Z : Points 8 => HasType Z C2v [2,2,2,2])
private theorem pairs {p} (h : Good p) : UnitPoints (X p) ∧ shape (X p) ∈ T := by
  have hu := unit_points h
  have hg := group h
  refine ⟨hu,X p,⟨inj h,hu⟩,⟨⟨LinearIsometryEquiv.refl ℝ E,hg⟩,?_⟩,rfl⟩
  rw [hg]
  refine ⟨fun j => P p j false,?_,?_⟩
  · intro j
    refine ⟨⟨idx j false,atidx _ _ _⟩,?_⟩
    have hne : P p j false ≠ P p j true := by
      intro he
      rw [← atidx,← atidx] at he
      have he' := inj h he
      simp [idx] at he'
    rw [orbit_eq,Set.ncard_pair hne]
    change Fin 4 at j
    fin_cases j <;> rfl
  · rintro _ ⟨i,rfl⟩
    refine ⟨(e i).1,?_,?_⟩
    · change X p i ∈ orbit C2v (P p (e i).1 false)
      rw [orbit_eq,X]
      cases (e i).2 <;> simp
    · intro j hj
      change X p i ∈ orbit C2v (P p j false) at hj
      rw [orbit_eq,Set.mem_insert_iff,Set.mem_singleton_iff] at hj
      rcases hj with hj|hj <;>
        have hz := congrArg (fun a : E => a 2) hj <;>
        simp only [X,cz] at hz <;> exact h.inj hz.symm

private def p₀ (j : J) := (j.val+1:ℝ)/10

private theorem good : ∀ᶠ p in 𝓝 p₀, Good p := by
  have hb : ∀ᶠ p in 𝓝 p₀, ∀ j, -1 < p j ∧ p j < 1 := by
    refine eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (Ioo_mem_nhds ?_ ?_)
    · unfold p₀; linarith [Nat.cast_nonneg (α:=ℝ) j.val]
    · have hh : (j.val:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
      unfold p₀; linarith
  have hi : ∀ᶠ p in 𝓝 p₀, ∀ i j, i ≠ j → p i ≠ p j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hh : p₀ i - p₀ j ≠ 0 := by
      intro he
      apply hij
      apply Fin.ext
      have h : (i.val:ℝ) = j.val := by unfold p₀ at he; linarith
      exact_mod_cast h
    exact (((continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt).eventually_ne
      hh).mono fun _ h _ => sub_ne_zero.mp h
  filter_upwards [hb,hi] with p hp hne
  have hz (j) : 0 < (1+p j)/2 := by linarith [(hp j).1]
  refine ⟨fun j => Real.sqrt_pos.mpr (hz j),
    fun j => Real.sqrt_pos.mpr (by linarith [(hp j).2]),?_⟩
  intro i j hij
  by_contra h
  apply hne _ _ h
  have he := congrArg (fun t : ℝ => t^2) hij
  simp only [z,Real.sq_sqrt (hz _).le] at he
  linarith

private theorem cont : ContinuousAt X p₀ := by
  apply continuousAt_pi.mpr
  intro i
  have hc (j) : ContinuousAt (fun p => z p j) p₀ :=
    ((continuousAt_const.add (continuous_apply j).continuousAt).div_const _).sqrt
  have hd (j) : ContinuousAt (fun p => s (e i).2 * r p j) p₀ :=
    continuousAt_const.mul
      (((continuousAt_const.sub (continuous_apply j).continuousAt).div_const _).sqrt)
  unfold X P
  by_cases h : (e i).1 = 0
  · simp only [h,↓reduceIte]
    exact xyz_ct (hd 0) continuousAt_const (hc 0)
  · simp only [h,↓reduceIte]
    exact xyz_ct continuousAt_const (hd _) (hc _)

private theorem dim : (4:ENNReal) ≤ dimH T := by
  have hc : (Fintype.card J : ENNReal) = 4 := by simp [J]
  rw [← hc]
  apply lower T X p₀ cont (good.mono (fun _ h => pairs h))
  intro σ h j
  have hj (b) : (e (σ (idx j b))).1 = j := by
    rw [preserve good.self_of_nhds h]
    simp [idx]
  have hn : (e (σ (idx j false))).2 ≠ (e (σ (idx j true))).2 := by
    intro he
    have hh := σ.injective (e.injective (Prod.ext ((hj false).trans (hj true).symm) he))
    simp [idx] at hh
  refine ⟨idx j false,idx j true,good.mono fun p hp => ?_⟩
  constructor
  · rw [atidx,atidx]
    exact edge hp (by decide)
  · unfold X
    rw [hj,hj]
    exact edge hp hn

end Pairs

end

end M112

theorem verifiedM112 (hM101 : M101) (hM102 : M102) (hM103 : M103) (hM108 : M108) : M112 := by
  constructor
  · exact le_antisymm hM108.2.2.2.2 M112.Pairs.dim
  · refine le_antisymm ?_ M112.Free.dim
    have hu := hM103 8 (by decide)
    norm_num at hu
    refine (dimH_mono ?_).trans hu
    rintro _ ⟨X,hX,_,rfl⟩
    exact ⟨X,hX,trivial,rfl⟩

end Sphere.Proofs
