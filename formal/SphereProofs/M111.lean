import SphereTasks.Part1A
import SphereTasks.Part1C
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Filter MeasureTheory

namespace M111Work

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
variable {a b n : ℕ}

/- The anchor is the only vertex all of whose other inner products
   are negative. Its row then labels each remaining orbit uniquely. -/
private abbrev R (a b : ℕ) := Fin a ⊕ Fin b
private abbrev D (a b : ℕ) := Fin a ⊕ (Fin b × Bool)
private abbrev I (a b : ℕ) := Option (D a b)
private abbrev P (a b : ℕ) := R a b ⊕ Fin b
private abbrev V (a b : ℕ) := P a b → ℝ

private def key : D a b → R a b := Sum.map id Prod.fst
private def mark : R a b → D a b := Sum.map id (fun j => (j,false))
private def mate : I a b → I a b := Option.map (Sum.map id (fun u => (u.1,!u.2)))
private def label : I a b → Option (R a b) := Option.map key
private def representative : Option (R a b) → I a b := Option.map mark
private def multiplicity : Option (R a b) → ℕ
  | some (.inr _) => 2
  | _ => 1

private def Good (x : V a b) : Prop :=
  (∀ i, x (.inl i) ∈ Set.Ioo (-9/10) (-4/5)) ∧
  Function.Injective (fun i => x (.inl i)) ∧
  (∀ j, x (.inr j) ∈ Set.Ioo (9/10) 1)

private lemma center (a b : ℕ) : ∃ p : V a b, ∀ᶠ x in 𝓝 p, Good x := by
  let e := Set.Infinite.natEmbedding _ (Set.Ioo_infinite (by norm_num : (-9/10 : ℝ) < -4/5))
  let f := fun i : R a b => e ((Fintype.equivFin (R a b) i).val)
  let p : V a b := Sum.elim (fun i => (f i).val) (fun _ => 19/20)
  have hin : Function.Injective (fun i => p (.inl i)) := by
    intro i j h
    exact (Fintype.equivFin _).injective (Fin.val_injective (e.injective (Subtype.ext h)))
  refine ⟨p,Eventually.and ?_ (Eventually.and ?_ ?_)⟩
  · refine eventually_all.mpr fun i => (continuous_apply _).continuousAt.eventually
      (isOpen_Ioo.eventually_mem ?_)
    exact (f i).property
  · have hh : ∀ᶠ x in 𝓝 p, ∀ i j : R a b, i ≠ j → x (.inl i) ≠ x (.inl j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hij => (hij h).elim
      have h' : p (.inl i) - p (.inl j) ≠ 0 := sub_ne_zero.mpr (hin.ne h)
      exact (((continuous_apply (.inl i)).sub (continuous_apply (.inl j))).continuousAt.eventually_ne
        h').mono fun x hx _ => sub_ne_zero.mp hx
    exact hh.mono fun x hx i j hij => by_contra fun h => hx i j h hij
  · refine eventually_all.mpr fun j => (continuous_apply _).continuousAt.eventually
      (isOpen_Ioo.eventually_mem ?_)
    change (19/20 : ℝ) ∈ Set.Ioo (9/10) 1
    norm_num

private def y (x : V a b) (j : Fin b) := Real.sqrt ((1-x (.inr j))/2)
private def z (x : V a b) (j : Fin b) :=
  Real.sqrt ((1+x (.inr j))/2 - x (.inl (.inr j))^2)
private def anchor := xyz 1 0 0
private def pt (x : V a b) : I a b → E
  | none => anchor
  | some (.inl i) => xyz (x (.inl (.inl i))) 0 (Real.sqrt (1-x (.inl (.inl i))^2))
  | some (.inr (j,c)) => xyz (x (.inl (.inr j))) (if c then -y x j else y x j) (z x j)
private abbrev pair (j : Fin b) (c : Bool) : I a b := some (.inr (j,c))

private lemma cont_pt (i : I a b) : Continuous (fun x : V a b => pt x i) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun x : V a b => (pt x i).ofLp)
  apply continuous_pi
  intro k
  rcases i with _ | (i|⟨j,c⟩)
  · exact continuous_const
  · fin_cases k <;> simp [pt,xyz] <;> fun_prop
  · cases c <;> fin_cases k <;> simp [pt,xyz,y,z] <;> fun_prop

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma proj (x : V a b) (d : D a b) : pt x (some d) 0 = x (.inl (key d)) := by
  rcases d with i|⟨j,c⟩ <;> rfl

private lemma pa (x : V a b) (d : D a b) : ⟪pt x none,pt x (some d)⟫ = x (.inl (key d)) := by
  rw [ip,proj]
  simp [pt,anchor,xyz]


variable {x : V a b}

private lemma bound (hx : Good x) (r : R a b) :
    x (.inl r)^2 < 81/100 := by
  obtain ⟨h,k⟩ := hx.1 r
  nlinarith

private lemma rad (hx : Good x) (j : Fin b) :
    0 < (1-x (.inr j))/2 ∧ 0 < (1+x (.inr j))/2-x (.inl (.inr j))^2 := by
  obtain ⟨h,k⟩ := hx.2.2 j
  constructor <;> linarith [bound hx (.inr j)]

private lemma norm_pt (hx : Good x) (i : I a b) : ‖pt x i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,ip]
  rcases i with _ | (i|⟨j,c⟩)
  · simp [pt,anchor,xyz]
  · simp [pt,xyz,←sq]
    rw [Real.sq_sqrt (by linarith [bound hx (.inl i)])]
    ring
  · obtain ⟨hy,hz⟩ := rad hx j
    have yy : y x j ^ 2 = _ := Real.sq_sqrt hy.le
    have zz : z x j ^ 2 = _ := Real.sq_sqrt hz.le
    cases c <;> simp [pt,xyz,←sq,yy,zz] <;> ring

private lemma pp (hx : Good x) (j : Fin b) :
    ⟪pt x (pair j false),pt x (pair j true)⟫ = x (.inr j) := by
  obtain ⟨hy,hz⟩ := rad hx j
  rw [ip]
  have yy : y x j ^ 2 = _ := Real.sq_sqrt hy.le
  have zz : z x j ^ 2 = _ := Real.sq_sqrt hz.le
  simp [pt,xyz,←sq,yy,zz]
  ring

private lemma positive (hx : Good x) (d e : D a b) :
    0 < ⟪pt x (some d),pt x (some e)⟫ := by
  let u := pt x (some d)
  let v := pt x (some e)
  have h₁ : u 0 < -4/5 := (proj x d).trans_lt (hx.1 (key d)).2
  have h₂ : v 0 < -4/5 := (proj x e).trans_lt (hx.1 (key e)).2
  have h₃ : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_pt hx,one_pow]
  have h₄ : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_pt hx,one_pow]
  change 0 < ⟪u,v⟫
  rw [ip] at h₃ h₄ ⊢
  have h : 2 < (u 0+v 0)^2 := by nlinarith [sq_nonneg (u 0+v 0+8/5)]
  nlinarith only [h,h₃,h₄,sq_nonneg (u 1 + v 1),sq_nonneg (u 2 + v 2)]

private lemma injective (hx : Good x) : Function.Injective (pt x) := by
  intro i j h
  have h' := congrArg (fun u : E => u 0) h
  change pt x i 0 = pt x j 0 at h'
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · rw [proj] at h'
    change (1:ℝ) = _ at h'
    linarith [(hx.1 (key j)).2]
  · rw [proj] at h'
    change _ = (1:ℝ) at h'
    linarith [(hx.1 (key i)).2]
  rw [proj,proj] at h'
  have k : key i = key j := hx.2.1 h'
  rcases i with i|⟨i,c⟩ <;> rcases j with j|⟨j,d⟩ <;> simp [key] at k
  · rw [k]
  · subst j
    have h₁ := congrArg (fun u : E => u 1) h
    have h₂ : 0 < y x i := Real.sqrt_pos.mpr (rad hx i).1
    cases c <;> cases d <;> first | rfl | simp [pt,xyz] at h₁; linarith


private lemma mate_mate (i : I a b) : mate (mate i) = i := by
  rcases i with _| (i|⟨j,c⟩)
  · rfl
  · rfl
  · cases c <;> rfl

private lemma fixed (hx : Good x) (j : Fin b) (σ : I a b → I a b)
    (hs : Function.Injective σ)
    (h : ∀ i k, ⟪pt x i,pt x k⟫ = ⟪pt x (σ i),pt x (σ k)⟫) :
    σ none = none ∧ ∀ d, ∃ e, σ (some d) = some e ∧ key d = key e := by
  have ha : σ none = none := by
    cases eq : σ none with
    | none => rfl
    | some d =>
      have hm (k : D a b) : σ (some k) = none := by
        cases hk : σ (some k) with
        | none => rfl
        | some l =>
          have h' := h none (some k)
          rw [eq,hk,pa] at h'
          linarith [(hx.1 (key k)).2,positive hx d l]
      have hh := hs ((hm (.inr (j,false))).trans (hm (.inr (j,true))).symm)
      simp at hh
  refine ⟨ha,fun d => ?_⟩
  cases he : σ (some d) with
  | none => exact (Option.some_ne_none _ (hs (he.trans ha.symm))).elim
  | some e =>
    refine ⟨e,rfl,hx.2.1 ?_⟩
    have h' := h none (some d)
    rwa [ha,he,pa,pa] at h'

private lemma paired {σ : I a b → I a b}
    (hs : Function.Injective σ)
    (h : ∀ d, ∃ e, σ (some d) = some e ∧ key d = key e) (j : Fin b) :
    (σ (pair j false) = pair j false ∧ σ (pair j true) = pair j true) ∨
    (σ (pair j false) = pair j true ∧ σ (pair j true) = pair j false) := by
  have hp (c : Bool) : ∃ d, σ (pair j c) = pair j d := by
    obtain ⟨e,he,hk⟩ := h (.inr (j,c))
    rcases e with i|⟨k,d⟩ <;> simp [key] at hk
    subst k
    exact ⟨d,he⟩
  obtain ⟨d,hf⟩ := hp false
  obtain ⟨e,ht⟩ := hp true
  have ne : d ≠ e := by
    intro hde
    subst e
    have hh := hs (hf.trans ht.symm)
    simp [pair] at hh
  cases d <;> cases e <;> simp_all only [ne_eq,not_true_eq_false,or_true,true_or,and_self]


private def mirror : E →ₗ[ℝ] E where
  toFun v := xyz (v 0) (-v 1) (v 2)
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz,add_comm]
  map_smul' r v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz]

private def M : O :=
  let A : E →ₗᵢ[ℝ] E := ⟨mirror,fun v => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
    simp [mirror,xyz]⟩
  A.toLinearIsometryEquiv rfl

private lemma act (x : V a b) (i : I a b) : M (pt x i) = pt x (mate i) := by
  change xyz _ (-_) _ = _
  rcases i with _|(i|⟨j,c⟩)
  · simp [mate,pt,anchor,xyz]
  · simp [mate,pt,xyz]
  · cases c <;> simp [mate,pt,xyz]

private lemma standard : Cs = {id,(M : E → E)} := by
  have eq₁ : turn 0 1 1 = id := by
    funext v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz]
  have eq₂ : turn 0 (-1) 1 = (M : E → E) := by
    funext v
    change turn 0 (-1) 1 v = xyz _ (-_) _
    simp [turn]
  ext g
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases hs with rfl|rfl <;> simp [eq₁,eq₂]
  · rintro (rfl|h)
    · exact ⟨1,Or.inl rfl,eq₁.symm⟩
    · exact ⟨-1,Or.inr rfl,(Set.mem_singleton_iff.mp h).trans eq₂.symm⟩

/-- The anchor and any one pair determine an orthogonal map. -/
private lemma frame (hx : Good x) (j : Fin b) (A B : O)
    (h₀ : A (pt x none) = B (pt x none))
    (h₁ : A (pt x (pair j false)) = B (pt x (pair j false)))
    (h₂ : A (pt x (pair j true)) = B (pt x (pair j true))) : A = B := by
  have aux (v w : E) (h : A w = B w) : ⟪A.symm v,w⟫ = ⟪B.symm v,w⟫ := by
    rw [←A.inner_map_map,←B.inner_map_map (B.symm v) w,A.apply_symm_apply,B.apply_symm_apply,h]
  have eq : A.symm = B.symm := by
    ext v i
    have k₀ := aux v _ h₀
    have k₁ := aux v _ h₁
    have k₂ := aux v _ h₂
    rw [ip,ip] at k₀ k₁ k₂
    simp [pt,anchor,xyz] at k₀ k₁ k₂
    have hy : 0 < y x j := Real.sqrt_pos.mpr (rad hx j).1
    have hz : 0 < z x j := Real.sqrt_pos.mpr (rad hx j).2
    fin_cases i
    · exact k₀
    · change A.symm v 1 = B.symm v 1
      apply mul_right_cancel₀ hy.ne'
      linear_combination (k₁ - k₂)/2
    · change A.symm v 2 = B.symm v 2
      apply mul_right_cancel₀ hz.ne'
      linear_combination (k₁+k₂)/2 - x (.inl (.inr j))*k₀
  exact congrArg LinearIsometryEquiv.symm eq


private def chart (e : Fin n ≃ I a b) (x : V a b) : Points n := pt x ∘ e

private lemma image (e : Fin n ≃ I a b) (x : V a b) :
    Set.range (chart e x) = Set.range (pt x) := by
  rw [chart,Set.range_comp,e.surjective.range_eq,Set.image_univ]

private lemma full (e : Fin n ≃ I a b) (hx : Good x) (j : Fin b) :
    FullGroup (chart e x) = Cs := by
  rw [standard]
  ext g
  simp only [FullGroup,Set.mem_ofPred_eq,Preserves,image,Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨Q,rfl⟩,hQ⟩
    have h (i : I a b) : ∃ k, pt x k = Q (pt x i) := by
      change Q (pt x i) ∈ Set.range (pt x)
      exact hQ ▸ (Set.mem_image_of_mem Q (Set.mem_range_self i))
    choose σ hσ using h
    have hs : Function.Injective σ := by
      intro i k hik
      apply injective hx
      apply Q.injective
      rw [←hσ,←hσ,hik]
    obtain ⟨ha,hk⟩ := fixed hx j σ hs fun i k => by rw [hσ,hσ,Q.inner_map_map]
    rcases paired hs hk j with ⟨hf,ht⟩|⟨hf,ht⟩
    · left
      have eq := frame hx j Q (LinearIsometryEquiv.refl ℝ E)
        (by rw [←hσ,ha];rfl) (by rw [←hσ,hf];rfl) (by rw [←hσ,ht];rfl)
      rw [eq]
      rfl
    · right
      rw [frame hx j Q M (by rw [←hσ,ha,act];rfl) (by rw [←hσ,hf,act];rfl)
        (by rw [←hσ,ht,act];rfl)]
  · rintro (rfl|rfl)
    · exact ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,Set.image_id _⟩
    · refine ⟨⟨M,rfl⟩,Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨_,(act x i).symm⟩
      · rintro _ ⟨i,rfl⟩
        exact ⟨_,Set.mem_range_self (mate i),by rw [act,mate_mate]⟩


private lemma orb (x : V a b) (i : I a b) :
    orbit Cs (pt x i) = {pt x i,pt x (mate i)} := by
  rw [standard]
  ext v
  simp [orbit,act,eq_comm]

private lemma orbit_size (hx : Good x) (r : Option (R a b)) :
    (orbit Cs (pt x (representative r))).ncard = multiplicity r := by
  rw [orb]
  rcases r with _|(i|j)
  · change ({pt x none,pt x none} : Set E).ncard = 1
    simp
  · change ({pt x (some (.inl i)),pt x (some (.inl i))} : Set E).ncard = 1
    simp
  · apply Set.ncard_pair
    exact (injective hx).ne (by simp [representative,mate,mark])

private lemma mem_orbit (hx : Good x) (i : I a b) (r : Option (R a b)) :
    pt x i ∈ orbit Cs (pt x (representative r)) ↔ label i = r := by
  rw [orb,Set.mem_insert_iff,Set.mem_singleton_iff,(injective hx).eq_iff,
    (injective hx).eq_iff]
  constructor
  · rintro (rfl|rfl) <;> rcases r with _|(i|j) <;> rfl
  · rintro rfl
    rcases i with _|(i|⟨j,c⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · cases c
      · exact Or.inl rfl
      · exact Or.inr rfl

private lemma typed {L : List ℕ} (e : Fin n ≃ I a b) (hx : Good x)
    (j : Fin b) (r : Fin L.length ≃ Option (R a b))
    (hr : ∀ k, multiplicity (r k) = L.get k) : HasType (chart e x) Cs L := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E,full e hx j⟩,?_⟩
  rw [full e hx j]
  unfold OrbitSizes
  rw [image]
  refine ⟨fun k => pt x (representative (r k)),fun k =>
    ⟨Set.mem_range_self _,(orbit_size hx _).trans (hr k)⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨r.symm (label i),(mem_orbit hx i _).mpr (r.apply_symm_apply _).symm,?_⟩
  intro k hk
  exact r.injective (((mem_orbit hx i _).mp hk).symm.trans (r.apply_symm_apply _).symm)


private lemma decode (p : V a b) (hp : Good p) (j : Fin b)
    (σ : I a b → I a b) (hs : Function.Injective σ)
    (h : ∀ i k, ⟪pt p i,pt p k⟫ = ⟪pt p (σ i),pt p (σ k)⟫) (l : P a b) :
    ∃ i k, ∀ x : V a b, Good x →
      ⟪pt x i,pt x k⟫ = x l ∧ ⟪pt x (σ i),pt x (σ k)⟫ = x l := by
  obtain ⟨ha,hk⟩ := fixed hp j σ hs h
  rcases l with r|k
  · obtain ⟨d,hd,he⟩ := hk (mark r)
    have hm : key (mark r) = r := by cases r <;> rfl
    exact ⟨none,some (mark r),fun x _ => by rw [ha,hd,pa,pa,←he,hm];exact ⟨rfl,rfl⟩⟩
  · refine ⟨pair k false,pair k true,fun x hx => ⟨pp hx k,?_⟩⟩
    rcases paired hs hk k with ⟨hf,ht⟩|⟨hf,ht⟩
    · rw [hf,ht,pp hx]
    · rw [hf,ht,real_inner_comm,pp hx]

private lemma row {a b n d : ℕ} {L : List ℕ}
    (h : UpperDim n Cs L d) (hn : Fintype.card (I a b) = n)
    (hd : Fintype.card (P a b) = d) (j : Fin b)
    (r : Fin L.length ≃ Option (R a b)) (hr : ∀ k, multiplicity (r k) = L.get k) :
    TypeDim n Cs L d := by
  refine le_antisymm h ?_
  let e := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn] : Fintype.card (Fin n) =
    Fintype.card (I a b))
  obtain ⟨p,hp⟩ := center a b
  rw [←hd]
  refine lower _ (chart e) p (continuous_pi fun i => cont_pt (e i)).continuousAt ?_ ?_
  · exact hp.mono fun x hx => ⟨fun i => norm_pt hx (e i),chart e x,
      ⟨(injective hx).comp e.injective,fun i => norm_pt hx (e i)⟩,typed e hx j r hr,rfl⟩
  · intro σ hσ l
    let τ := e.symm.trans (σ.trans e)
    have hτ (i k) : ⟪pt p i,pt p k⟫ = ⟪pt p (τ i),pt p (τ k)⟫ := by
      simpa [chart,τ] using hσ (e.symm i) (e.symm k)
    obtain ⟨i,k,hik⟩ := decode p hp.self_of_nhds j τ τ.injective hτ l
    exact ⟨e.symm i,e.symm k,hp.mono fun x hx => by simpa [chart,τ] using hik x hx⟩

private def order (a b : ℕ) : Fin (a+b+1) ≃ Option (R a b) :=
  (finSuccEquiv _).trans (Equiv.optionCongr finSumFinEquiv.symm)
end
end M111Work

open M111Work

theorem verifiedM111 (hM101 : M101) (hM102 : M102) (hM107 : M107) : M111 := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hM107
  refine ⟨row (a:=0) (b:=3) h₁ ?_ ?_ 0 (order 0 3) ?_,
    row (a:=1) (b:=3) h₂ ?_ ?_ 0 (order 1 3) ?_,
    row (a:=3) (b:=2) h₃ ?_ ?_ 0 (order 3 2) ?_⟩
  all_goals first | norm_num [I,D,P,R];done | intro i;fin_cases i <;> rfl

end Sphere.Proofs
