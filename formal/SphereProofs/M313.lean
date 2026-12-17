import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M313Aux

abbrev I := Fin 7
abbrev Perm := Equiv.Perm I
abbrev J := Fin 3
abbrev T := Option (J × Fin 2)

variable {X Y : Points 7} {σ : Perm} {u : E} {z θ : J → ℝ}

lemma axial (hX : design7 X) (u : E) (hu : ‖u‖ = 1) : ∑ i, ⟪X i,u⟫^2 = 7/3 := by
  have he (x : E) : ⟪x,u⟫^2 =
      ∑ a, ∑ b, (x a * x b * (u a * u b)) := by
    rw [sq,PiLp.inner_apply,Finset.sum_mul]
    simp only [Real.inner_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have en : ∑ a, u a * u a = 1 := by
    simpa only [PiLp.inner_apply,Real.inner_apply] using
      (show ⟪u,u⟫ = 1 by rw [real_inner_self_eq_norm_sq,hu,one_pow])
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, (u a * u a) * (7/3) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hX.2.2,ite_mul,zero_mul]
      simp [mul_comm]
    _ = 7/3 := by rw [← Finset.sum_mul,en,one_mul]

lemma frame (hX : design7 X) (u v : E) :
    ∑ i, ⟪X i,u⟫ * ⟪X i,v⟫ = 7/3 * ⟪u,v⟫ := by
  have he (x : E) : ⟪x,u⟫ * ⟪x,v⟫ =
      ∑ a, ∑ b, x a * x b * (u a * v b) := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
    simp only [Real.inner_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm,PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hX.2.2,ite_mul,zero_mul]
  simp [mul_comm]

lemma induce {g : E → E} (hx : Function.Injective X) (hp : Preserves X g)
    (hg : Function.Involutive g) :
    ∃ σ : Perm, Function.Involutive σ ∧ ∀ i, X (σ i) = g (X i) := by
  have pre (i : I) : ∃ j, X j = g (X i) := by
    change g (X i) ∈ Set.range X
    rw [← hp]
    exact ⟨X i,Set.mem_range_self _,rfl⟩
  choose f hf using pre
  have h : Function.Involutive f := by
    intro i
    apply hx
    rw [hf,hf,hg]
  exact ⟨h.toPerm f,h,hf⟩

lemma half_axis (hu : ‖u‖ = 1) (x : E) : ⟪halfTurn u x,u⟫ = ⟪x,u⟫ := by
  rw [halfTurn,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  ring

lemma half_inv (hu : ‖u‖ = 1) : Function.Involutive (halfTurn u) := by
  intro x
  rw [halfTurn,half_axis hu,halfTurn,sub_sub_cancel]

lemma pole (hX : design7 X) (hu : ‖u‖ = 1) (hσ : Function.Involutive σ)
    (h : ∀ i, X (σ i) = halfTurn u (X i)) :
    ∃ (p : I) (a : J → I), σ p = p ∧
      (∀ i, X (σ i) = halfTurn (X p) (X i)) ∧
      ∀ i, i = p ∨ ∃ k, i = a k ∨ i = σ (a k) := by
  have key (i : I) (hi : σ i = i) : X i = ⟪X i,u⟫ • u ∧ ⟪X i,u⟫^2 = 1 := by
    have he := h i
    rw [hi,halfTurn] at he
    have hv : X i = ⟪X i,u⟫ • u := by
      calc X i = (1/2 : ℝ) • (X i + X i) := by module
           _ = (1/2 : ℝ) • ((2*⟪X i,u⟫) • u) := by rw [eq_sub_iff_add_eq.mp he]
           _ = _ := by module
    have e : ⟪X i,X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hX.1 i,one_pow]
    conv_lhs at e => lhs; rw [hv]
    rw [real_inner_smul_left,real_inner_comm (X i) u] at e
    exact ⟨hv,by rw [sq]; exact e⟩
  let A := Finset.univ.filter (fun i : I => i < σ i)
  let S := Finset.univ.filter (fun i : I => σ i = i)
  have count : S.card + (A.card + A.card) = 7 := by
    let f (i : I) : ℕ := if i < σ i then 1 else 0
    let g (i : I) : ℕ := if σ i = i then 1 else 0
    have e (i : I) : g i + (f i + f (σ i)) = 1 := by
      rcases lt_trichotomy (σ i) i with hi|hi|hi
      · simp [g,f,hσ i,hi,hi.not_gt,hi.ne]
      · simp [g,f,hi]
      · simp [g,f,hσ i,hi,hi.not_gt,hi.ne']
    have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at eq
    simpa [I,g,f,← Finset.sum_filter,A,S] using eq
  have bound : (S.card : ℝ) ≤ 7/3 := by
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, ⟪X i,u⟫^2 := Finset.sum_congr rfl fun i hi =>
        (key i (Finset.mem_filter.mp hi).2).2.symm
      _ ≤ ∑ i, ⟪X i,u⟫^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun i _ _ => sq_nonneg _
      _ = _ := axial hX u hu
  have lt : S.card < 3 := by exact_mod_cast (show (S.card : ℝ) < 3 by linarith)
  have single : S.card = 1 := by omega
  have ha : A.card = 3 := by omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp single
  have hf (i : I) : σ i = i ↔ i = p := by
    have he := Finset.mem_singleton (a := p) (b := i)
    rw [← hp] at he
    simpa [S] using he
  let a : J ≃ ↥A := Fintype.equivOfCardEq (by simp [J,ha])
  refine ⟨p,fun k => a k,(hf p).mpr rfl,?_,?_⟩
  · intro i
    obtain ⟨hv,hs⟩ := key p ((hf p).mpr rfl)
    rw [h,halfTurn,halfTurn,hv,real_inner_smul_right,smul_smul]
    rw [show 2 * (⟪X p,u⟫ * ⟪X i,u⟫) * ⟪X p,u⟫ = 2 * ⟪X i,u⟫ by
      rw [show 2 * (⟪X p,u⟫ * ⟪X i,u⟫) * ⟪X p,u⟫ = 2 * ⟪X i,u⟫ * ⟪X p,u⟫^2 by
        ring,hs,mul_one]]
  · intro i
    have mem (j : I) (hj : j < σ j) : ∃ k, j = (a k).val := by
      let x : ↥A := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact ⟨a.symm x,by rw [a.apply_symm_apply]⟩
    rcases lt_trichotomy (σ i) i with hi|hi|hi
    · obtain ⟨k,hk⟩ := mem (σ i) (by rwa [hσ i])
      exact Or.inr ⟨k,Or.inr (by dsimp only; rw [← hk,hσ i])⟩
    · exact Or.inl ((hf i).mp hi)
    · obtain ⟨k,hk⟩ := mem i hi
      exact Or.inr ⟨k,Or.inl hk⟩

def north : E := xyz 0 0 1

lemma vert (x : E) : ⟪x,north⟫ = x 2 := by
  simp [north,xyz,PiLp.inner_apply,Fin.sum_univ_three]

lemma north_unit : ‖north‖ = 1 := by
  have h : ⟪north,north⟫ = 1 := (vert north).trans rfl
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg north]

lemma vert_polar (z a : ℝ) : ⟪polar z a,north⟫ = z := by
  rw [vert]
  rfl

lemma latitude (x : E) (hx : ‖x‖ = 1) :
    ∃ a : ℝ, x = polar ⟪x,north⟫ a := by
  let w : ℂ := ⟨x 0,x 1⟩
  have he : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] at he
  have hr : Real.sqrt (1 - (x 2)^2) = ‖w‖ := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    change _ = x 0 * x 0 + x 1 * x 1
    linarith
  refine ⟨w.arg,?_⟩
  rw [vert,polar,hr,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

lemma opposite (z a : ℝ) : polar z (a+Real.pi) = halfTurn north (polar z a) := by
  rw [halfTurn,vert_polar]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [north,polar,xyz,Real.cos_add_pi,Real.sin_add_pi]
  ring

def param (z θ : J → ℝ) : T → E
  | none => north
  | some (i,j) => polar (z i) (θ i + j.val*Real.pi)

lemma param_range (z θ : J → ℝ) :
    Set.range (param z θ) =
    {p | p = xyz 0 0 1 ∨ ∃ i : Fin 3, ∃ j : Fin 2, p = polar (z i) (θ i + j.val*Real.pi)} := by
  ext x
  constructor
  · rintro ⟨_|⟨i,j⟩,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,j,rfl⟩
  · rintro (rfl|⟨i,j,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some (i,j),rfl⟩

lemma choose_heights (hX : design7 X) (hx : Function.Injective X) (hh : hasHalf7 X) :
    ∃ z, halfHeights X z := by
  obtain ⟨u,hu,hp⟩ := hh
  obtain ⟨σ,hσ,h⟩ := induce hx hp (half_inv hu)
  obtain ⟨p,a,_,ht,hc⟩ := pole hX hu hσ h
  let Q := (ℝ ∙ (X p - north))ᗮ.reflection
  have hQ : Q (X p) = north := Submodule.reflection_sub ((hX.1 p).trans north_unit.symm)
  let z (i : J) := ⟪Q (X (a i)),north⟫
  choose θ hθ using fun i => latitude (Q (X (a i))) ((Q.norm_map _).trans (hX.1 _))
  have h1 (i : J) : Q (X (a i)) = param z θ (some (i,0)) := by
    simpa [param,z] using hθ i
  have h2 (i : J) : Q (X (σ (a i))) = param z θ (some (i,1)) := by
    have eq : ⟪X (a i),X p⟫ = z i := by
      unfold z
      rw [← hQ,Q.inner_map_map]
    rw [ht,halfTurn,map_sub,map_smul,hQ,eq,hθ]
    change (2 * z i) • north - polar (z i) (θ i) = _
    simp [param,opposite,halfTurn,vert_polar]
  refine ⟨z,Q,θ,?_⟩
  rw [← param_range]
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    rcases hc j with rfl|⟨i,rfl|rfl⟩
    · exact ⟨none,hQ.symm⟩
    · exact ⟨some (i,0),(h1 i).symm⟩
    · exact ⟨some (i,1),(h2 i).symm⟩
  · rintro ⟨_|⟨i,j⟩,rfl⟩
    · exact ⟨p,hQ⟩
    · fin_cases j
      · exact ⟨a i,h1 i⟩
      · exact ⟨σ (a i),h2 i⟩

def pts (z : J → ℝ) (w : J → E) : T → E
  | none => north
  | some (i,j) => z i • north + if j = 0 then w i else -w i

structure Data (X : Points 7) (z : J → ℝ) where
  Q : O
  e : T ≃ I
  w : J → E
  flat : ∀ i, ⟪w i,north⟫ = 0
  rep : ∀ i, pts z w i = Q (X (e i))

lemma data (hx : Function.Injective X) (hh : halfHeights X z) : Nonempty (Data X z) := by
  obtain ⟨Q,θ,h⟩ := hh
  rw [← param_range] at h
  have ex (i : T) : ∃ j : I, Q (X j) = param z θ i := by
    change param z θ i ∈ Set.range (fun j => Q (X j))
    rw [h]
    exact Set.mem_range_self _
  choose f hf using ex
  have hf' : Function.Surjective f := by
    intro j
    have hj : Q (X j) ∈ Set.range (param z θ) := by rw [← h]; exact Set.mem_range_self _
    obtain ⟨i,hi⟩ := hj
    exact ⟨i,hx (Q.injective ((hf i).trans hi))⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hf',by simp [T,I,J]⟩)
  let w := fun i => polar (z i) (θ i) - z i • north
  refine ⟨⟨Q,e,w,?_,?_⟩⟩
  · intro i
    unfold w
    rw [inner_sub_left,vert_polar,real_inner_smul_left,real_inner_self_eq_norm_sq,north_unit]
    ring
  · intro i
    change _ = Q (X (f i))
    rw [hf]
    rcases i with _|⟨i,j⟩
    · rfl
    · fin_cases j <;> simp [param,pts,w,opposite,halfTurn,vert_polar]
      module

namespace Data

variable (d : Data X z)

lemma sum (F : E → ℝ) :
    (∑ i, F (d.Q (X i))) = F north + ∑ i,
      (F (z i • north + d.w i) + F (z i • north + -d.w i)) := by
  rw [← Equiv.sum_comp d.e (fun i => F (d.Q (X i)))]
  simp only [← d.rep,Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [pts]

include d in
lemma first (hX : design7 X) : (∑ i, z i) = -1/2 := by
  have hs := d.sum (fun x => ⟪x,north⟫)
  simp only [← sum_inner,← map_sum,show ∑ i, X i = 0 from hX.2.1,map_zero,inner_zero_left,inner_add_left,
    inner_neg_left,d.flat,real_inner_smul_left,real_inner_self_eq_norm_sq,north_unit,
    one_pow,mul_one,neg_zero,add_zero,Finset.sum_add_distrib] at hs
  linarith

lemma contraction (hX : design7 X) (u v : E) :
    (∑ i, ⟪d.Q (X i),u⟫ * ⟪d.Q (X i),v⟫) = 7/3 * ⟪u,v⟫ := by
  have h := frame hX (d.Q.symm u) (d.Q.symm v)
  rw [d.Q.symm.inner_map_map] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.Q.inner_map_map (X i) (d.Q.symm u),← d.Q.inner_map_map (X i) (d.Q.symm v),
    d.Q.apply_symm_apply,d.Q.apply_symm_apply]

include d in
lemma second (hX : design7 X) : (∑ i, z i ^2) = 2/3 := by
  have hs := d.sum (fun x => ⟪x,north⟫ * ⟪x,north⟫)
  rw [d.contraction hX] at hs
  simp only [inner_add_left,inner_neg_left,d.flat,real_inner_smul_left,
    real_inner_self_eq_norm_sq,north_unit,one_pow,mul_one,neg_zero,add_zero,
    Finset.sum_add_distrib,← sq] at hs
  linarith

lemma flat' (i : J) : ⟪north,d.w i⟫ = 0 := by rw [real_inner_comm,d.flat]

lemma unit (hX : design7 X) (i : J) :
    ⟪d.w i,d.w i⟫ = 1 - z i ^2 := by
  have e : ⟪pts z d.w (some (i,0)),pts z d.w (some (i,0))⟫ = 1 := by
    rw [d.rep,d.Q.inner_map_map,real_inner_self_eq_norm_sq,hX.1 _,one_pow]
  simp only [pts,ite_true,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,d.flat,d.flat',real_inner_self_eq_norm_sq north,north_unit] at e
  linarith

lemma horizontal (hX : design7 X) (i j : J) :
    ∑ k, ⟪d.w k,d.w i⟫ * ⟪d.w k,d.w j⟫ = 7/6 * ⟪d.w i,d.w j⟫ := by
  have h := d.sum (fun x => ⟪x,d.w i⟫ * ⟪x,d.w j⟫)
  rw [d.contraction hX] at h
  simp only [inner_add_left,real_inner_smul_left,d.flat',mul_zero,zero_add,inner_neg_left,
    neg_mul_neg,Finset.sum_add_distrib] at h
  linarith

-- Complementary Gram matrix of the three horizontal vectors. Its diagonal
-- is determined by the heights, and its image has dimension one.
def B (i j : J) := (if i = j then 7/6 else 0) - ⟪d.w i,d.w j⟫

lemma bs (i j : J) : d.B i j = d.B j i := by
  unfold B
  rw [real_inner_comm (d.w j) (d.w i)]
  by_cases h : i = j
  · subst j; rfl
  · simp [h,Ne.symm h]

lemma bd (hX : design7 X) (i : J) : d.B i i = 1/6 + z i ^2 := by
  rw [B,ite_eq_left rfl,d.unit hX]
  ring

lemma trace (hX : design7 X) : d.B 0 0 + d.B 1 1 + d.B 2 2 = 7/6 := by
  have h := d.second hX
  rw [Fin.sum_univ_three] at h
  simp_rw [d.bd hX]
  linarith

lemma project (hX : design7 X) (i j : J) :
    ∑ k, d.B k i * d.B k j = 7/6 * d.B i j := by
  simp only [B,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_sub_distrib]
  rw [d.horizontal hX]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,real_inner_comm (d.w i) (d.w j)]
  by_cases h : i = j
  · subst j; simp; ring
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]; ring

lemma rank_one (hX : design7 X) (i j : J) :
    d.B 0 0 * d.B i j = d.B 0 i * d.B 0 j := by
  have a := d.project hX 0 0
  have b := d.project hX 1 1
  have c := d.project hX 2 2
  have e := d.project hX 1 2
  have t := d.trace hX
  simp only [Fin.sum_univ_three,d.bs 1 0,d.bs 2 0,d.bs 2 1] at a b c e
  have u : d.B 0 0 * d.B 1 1 = d.B 0 1 * d.B 0 1 := by
    linear_combination -(a+b-c)/2 + (d.B 0 0 + d.B 1 1 - d.B 2 2)*t/2
  have v : d.B 0 0 * d.B 2 2 = d.B 0 2 * d.B 0 2 := by
    linear_combination -(a+c-b)/2 + (d.B 0 0 + d.B 2 2 - d.B 1 1)*t/2
  have w : d.B 0 0 * d.B 1 2 = d.B 0 1 * d.B 0 2 := by
    linear_combination -e + d.B 1 2*t
  fin_cases i <;> fin_cases j <;>
    norm_num [d.bs 1 0,d.bs 2 0,d.bs 2 1,u,v,w] <;> ring

end Data

lemma align (d : Data X z) (e : Data Y z) (hX : design7 X) (hY : design7 Y) :
    ∃ r : J → ℝ, (∀ i, r i = 1 ∨ r i = -1) ∧
      ∀ i j, ⟪d.w i,d.w j⟫ = r i * r j * ⟪e.w i,e.w j⟫ := by
  have diag (i : J) : d.B i i = e.B i i := by rw [d.bd hX,e.bd hY]
  have sign (i : J) : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ d.B 0 i = r * e.B 0 i := by
    have hsq : (d.B 0 i)^2 = (e.B 0 i)^2 := by
      rw [sq,sq,← d.rank_one hX,← e.rank_one hY,diag,diag]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact ⟨1,Or.inl rfl,by rw [h,one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rw [h,neg_one_mul]⟩
  choose r hr he using sign
  refine ⟨r,hr,fun i j => ?_⟩
  have hz : e.B 0 0 ≠ 0 := by rw [e.bd hY]; positivity
  have eq : d.B i j = r i * r j * e.B i j := by
    apply mul_left_cancel₀ hz
    calc
      _ = d.B 0 i * d.B 0 j := by rw [← diag,d.rank_one hX]
      _ = r i * r j * (e.B 0 i * e.B 0 j) := by rw [he,he]; ring
      _ = _ := by rw [← e.rank_one hY]; ring
  by_cases h : i = j
  · subst j
    rcases hr i with h|h <;> rw [d.unit hX,e.unit hY,h] <;> ring
  · simp only [Data.B,ite_eq_right h,zero_sub,mul_neg,neg_inj] at eq
    exact eq

lemma point_map (r : J → ℝ) (hr : ∀ i, r i = 1 ∨ r i = -1) (w : J → E) (z : J → ℝ) :
    ∃ f : T → T, ∀ k, pts z (fun i => r i • w i) k = pts z w (f k) := by
  have h (k : T) : ∃ l : T, pts z (fun i => r i • w i) k = pts z w l := by
    rcases k with _|⟨i,j⟩
    · exact ⟨none,rfl⟩
    rcases hr i with h|h
    · exact ⟨some (i,j),by simp [pts,h]⟩
    · fin_cases j
      · exact ⟨some (i,1),by simp [pts,h]⟩
      · exact ⟨some (i,0),by simp [pts,h]⟩
  choose f hf using h
  exact ⟨f,hf⟩

lemma aligned (d : Data X z) (e : Data Y z) (hX : design7 X) (hY : design7 Y) :
    ∃ f : I → I, ∀ i j, ⟪X i,X j⟫ = ⟪Y (f i),Y (f j)⟫ := by
  obtain ⟨r,hr,he⟩ := align d e hX hY
  obtain ⟨f,hf⟩ := point_map r hr e.w z
  refine ⟨fun i => e.e (f (d.e.symm i)),fun i j => ?_⟩
  have h (k l : T) : ⟪pts z d.w k,pts z d.w l⟫ =
      ⟪pts z e.w (f k),pts z e.w (f l)⟫ := by
    rw [← hf,← hf]
    rcases k with _|⟨a,b⟩ <;> rcases l with _|⟨c,g⟩ <;>
      simp only [pts] <;> split_ifs <;>
      simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
        real_inner_smul_left,real_inner_smul_right,d.flat,e.flat,d.flat',e.flat',he] <;> ring
  have eq := h (d.e.symm i) (d.e.symm j)
  simpa only [d.rep,e.rep,d.Q.inner_map_map,e.Q.inner_map_map,d.e.apply_symm_apply] using eq

lemma same (hX : design7 X) (hY : design7 Y) (hx : Function.Injective X)
    (f : I → I) (he : ∀ i j, ⟪X i,X j⟫ = ⟪Y (f i),Y (f j)⟫) :
    shape Y = shape X := by
  let L : E →ₗ[ℝ] E :=
    { toFun := fun u => (3/7 : ℝ) • ∑ i, ⟪X i,u⟫ • Y (f i)
      map_add' := by
        intro u v
        simp only [inner_add_right,add_smul,Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intro c u
        simp only [real_inner_smul_right,mul_smul,← Finset.smul_sum,RingHom.id_apply]
        exact smul_comm _ _ _ }
  have hp (u : E) (j : I) : ⟪L u,Y (f j)⟫ = ⟪u,X j⟫ := by
    change ⟪(3/7 : ℝ) • ∑ i, ⟪X i,u⟫ • Y (f i),Y (f j)⟫ = _
    rw [real_inner_smul_left,sum_inner]
    simp only [real_inner_smul_left,← he]
    rw [frame hX u (X j)]
    ring
  have hn (u : E) : ‖L u‖ = ‖u‖ := by
    have h : ⟪L u,L u⟫ = ⟪u,u⟫ := by
      change ⟪L u,(3/7 : ℝ) • ∑ i, ⟪X i,u⟫ • Y (f i)⟫ = _
      rw [real_inner_smul_right,inner_sum]
      simp only [real_inner_smul_right,hp,real_inner_comm (X _) u]
      rw [frame hX u u]
      ring
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  let Q : O := (show E →ₗᵢ[ℝ] E from ⟨L,hn⟩).toLinearIsometryEquiv rfl
  have hmap (i : I) : Q (X i) = Y (f i) := by
    change L (X i) = Y (f i)
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h : ‖L (X i) - Y (f i)‖ ^2 = 0 := by
      rw [norm_sub_sq_real,hn,hp,real_inner_self_eq_norm_sq,hX.1 i,hY.1 (f i)]
      norm_num
    exact sq_eq_zero_iff.mp h
  have hf : Function.Injective f := by
    intro i j hij
    exact hx (Q.injective (by rw [hmap,hmap,hij]))
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
  apply (shape_eq_iff Y X).mpr
  refine ⟨Q,σ.symm,fun i => ?_⟩
  rw [hmap]
  exact congrArg Y (σ.apply_symm_apply i).symm

end M313Aux
open M313Aux

theorem verifiedM313 (hM303 : M303) : M313 := by
  intro X hX hh
  have hx := (hM303 X hX).1.1
  obtain ⟨z,hz⟩ := choose_heights hX hx hh
  obtain ⟨d⟩ := data hx hz
  refine ⟨z,hz,d.first hX,d.second hX,?_⟩
  intro Y hY hy
  obtain ⟨e⟩ := data (hM303 Y hY).1.1 hy
  obtain ⟨f,hf⟩ := aligned d e hX hY
  exact same hX hY hx f hf

end Sphere.Proofs
