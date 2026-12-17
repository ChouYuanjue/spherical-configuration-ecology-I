import SphereTasks.Part3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

noncomputable section
open scoped RealInnerProductSpace
open Set

namespace Sphere.Proofs
open Sphere.Tasks

namespace M317Aux

abbrev I := Fin 7
abbrev J := Fin 3
abbrev Perm := Equiv.Perm I

variable {X Y : Points 7} {a : ℝ} {u : E}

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

lemma reflection_axis (hu : ‖u‖ = 1) (x : E) :
    ⟪reflection u x,u⟫ = -⟪x,u⟫ := by
  rw [reflection,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  ring

lemma reflection_inv (hu : ‖u‖ = 1) : Function.Involutive (reflection u) := by
  intro x
  rw [reflection,reflection_axis hu,reflection,mul_neg,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma fixed_iff (hu : ‖u‖ = 1) (x : E) : reflection u x = x ↔ ⟪x,u⟫ = 0 := by
  constructor
  · intro h
    have e := reflection_axis hu x
    rw [h] at e
    linarith
  · intro h
    rw [reflection,h,mul_zero,zero_smul,sub_zero]


structure Data (X : Points 7) (a : ℝ) where
  design : design7 X
  inj : Function.Injective X
  u : E
  F : J → E
  p : E
  q : E
  b : ℝ
  c : ℝ
  axis : ⟪u,u⟫ = 1
  flat : ∀ i, ⟪F i,u⟫ = 0
  pu : ⟪p,u⟫ = 0
  qu : ⟪q,u⟫ = 0
  pb : 0 < b
  pc : 0 < c
  param : ⟪p+q,p+q⟫ = a
  cover : range X = range F ∪ {p+b • u,p-b • u,q+c • u,q-c • u}

lemma build (hX : design7 X) (hx : Function.Injective X) (hh : mirrorParameter X a) :
    Nonempty (Data X a) := by
  classical
  obtain ⟨u,⟨hu,hp⟩,hf,ha⟩ := hh
  obtain ⟨σ,hσ,h⟩ := induce hx hp (reflection_inv hu)
  let z (i : I) := ⟪X i,u⟫
  let w (i : I) := X i - z i • u
  have hσz (i : I) : z (σ i) = -z i := by unfold z; rw [h,reflection_axis hu]
  let F := Finset.univ.filter (fun i => z i = 0)
  let U := Finset.univ.filter (fun i => 0 < z i)
  have hF : F.card = 3 := by
    have he : fixed X u = X '' (F : Set I) := by
      ext x
      constructor
      · rintro ⟨⟨i,rfl⟩,he⟩
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fixed_iff hu _).mp he⟩,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨Set.mem_range_self _,(fixed_iff hu _).mpr (Finset.mem_filter.mp hi).2⟩
    rw [he,ncard_image_of_injective _ hx] at hf
    simpa using hf
  have hU : U.card = 2 := by
    let pos (i : I) : ℕ := if 0 < z i then 1 else 0
    let mid (i : I) : ℕ := if z i = 0 then 1 else 0
    have e (i : I) : mid i + (pos i + pos (σ i)) = 1 := by
      rcases lt_trichotomy (z i) 0 with hi|hi|hi
      · simp [mid,pos,hσz,hi,hi.ne,hi.not_gt]
      · simp [mid,pos,hσz,hi]
      · simp [mid,pos,hσz,hi,hi.ne',hi.not_gt]
    have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at eq
    have eq' : F.card + (U.card + U.card) = 7 := by
      simpa [I,F,U,mid,pos,← Finset.sum_filter] using eq
    omega
  let e : J ≃ ↥F := Fintype.equivOfCardEq (by simp [J,hF])
  let t : Fin 2 ≃ ↥U := Fintype.equivOfCardEq (by simp [hU])
  have hh (j : Fin 2) : 0 < z (t j) := (Finset.mem_filter.mp (t j).property).2
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hwu (i : I) : ⟪w i,u⟫ = 0 := by
    rw [show w i = X i - z i • u from rfl,inner_sub_left,real_inner_smul_left,huu,mul_one]
    exact sub_self _
  have hw (i : I) : w i + z i • u = X i := sub_add_cancel _ _
  have hw' (i : I) : w i - z i • u = X (σ i) := by
    rw [h,reflection]
    unfold w z
    module
  have hparam : ∑ i, (if ⟪X i,u⟫ > 0 then X i - ⟪X i,u⟫ • u else 0) =
      w (t 0) + w (t 1) := by
    rw [← Fin.sum_univ_two (fun j => w (t j)),Equiv.sum_comp t (fun j : ↥U => w j),
      Finset.sum_coe_sort U w,Finset.sum_filter]
  refine ⟨⟨hX,hx,u,fun i => X (e i),w (t 0),w (t 1),z (t 0),z (t 1),huu,
    fun i => (Finset.mem_filter.mp (e i).property).2,hwu _,hwu _,hh _,hh _,?_,?_⟩⟩
  · rw [ha,hparam,real_inner_self_eq_norm_sq]
  · rw [hw,hw,hw',hw']
    ext x
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      have hu' (j : I) (hj : 0 < z j) : j = t 0 ∨ j = t 1 := by
        let y : ↥U := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
        obtain ⟨k,hk⟩ := t.surjective y
        have hk' : j = t k := congrArg Subtype.val hk.symm
        fin_cases k
        · exact Or.inl hk'
        · exact Or.inr hk'
      rcases lt_trichotomy (z i) 0 with hi|hi|hi
      · rcases hu' (σ i) (by rw [hσz]; linarith) with he|he
        · exact Or.inr (Or.inr (Or.inl (by rw [← he,hσ i])))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [← he,hσ i]))))
      · let y : ↥F := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
        exact Or.inl ⟨e.symm y,by dsimp only;rw [e.apply_symm_apply]⟩
      · rcases hu' i hi with rfl|rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rintro (⟨i,rfl⟩|rfl|rfl|rfl|rfl) <;> exact Set.mem_range_self _

namespace Data

variable (d : Data X a)

def code : I → E := ![d.F 0,d.F 1,d.F 2,
  d.p+d.b • d.u,d.p-d.b • d.u,d.q+d.c • d.u,d.q-d.c • d.u]

lemma labels : ∃ σ : Perm, ∀ i, d.code i = X (σ i) := by
  have h (i : I) : ∃ j, X j = d.code i := by
    change d.code i ∈ range X
    rw [d.cover]
    fin_cases i
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    · exact Or.inl ⟨2,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  choose f hf using h
  have fs : Function.Surjective f := by
    intro i
    have he : X i ∈ range d.F ∪
        {d.p+d.b • d.u,d.p-d.b • d.u,d.q+d.c • d.u,d.q-d.c • d.u} :=
      d.cover ▸ mem_range_self i
    have step (j : I) (h : X i = d.code j) : ∃ k, f k = i :=
      ⟨j,d.inj ((hf j).trans h.symm)⟩
    rcases he with ⟨k,hk⟩|hk|hk|hk|hk
    · fin_cases k
      · exact step 0 hk.symm
      · exact step 1 hk.symm
      · exact step 2 hk.symm
    · exact step 3 hk
    · exact step 4 hk
    · exact step 5 hk
    · exact step 6 hk
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨fs,rfl⟩),fun i => (hf i).symm⟩

lemma sum {M : Type} [AddCommMonoid M] (H : E → M) :
    ∑ i, H (X i) = (∑ i, H (d.F i)) + H (d.p+d.b • d.u) + H (d.p-d.b • d.u)
      + H (d.q+d.c • d.u) + H (d.q-d.c • d.u) := by
  obtain ⟨σ,hσ⟩ := d.labels
  rw [← Equiv.sum_comp σ (fun i => H (X i))]
  simp only [← hσ]
  simp [I,J,Fin.sum_univ_succ,code,add_assoc]

lemma unit (i : J) : ⟪d.F i,d.F i⟫ = 1 := by
  have he : d.F i ∈ range X := by rw [d.cover]; exact Or.inl (mem_range_self _)
  obtain ⟨j,hj⟩ := he
  rw [← hj,real_inner_self_eq_norm_sq,d.design.1 j,one_pow]

lemma length (x : E) (t : ℝ) (hx : ⟪x,d.u⟫ = 0) (h : x + t • d.u ∈ range X) :
    ⟪x,x⟫ + t^2 = 1 := by
  have he : ⟪x+t • d.u,x+t • d.u⟫ = 1 := by
    obtain ⟨j,hj⟩ := h
    rw [← hj,real_inner_self_eq_norm_sq,d.design.1 j,one_pow]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hx,real_inner_comm x d.u,d.axis] at he
  linarith

lemma spl : ⟪d.p,d.p⟫ + d.b^2 = 1 :=
  d.length _ _ d.pu (by rw [d.cover]; exact Or.inr (Or.inl rfl))

lemma sql : ⟪d.q,d.q⟫ + d.c^2 = 1 :=
  d.length _ _ d.qu (by rw [d.cover]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))

def S := d.p + d.q
def D := d.p - d.q
def t := ⟪d.S,d.D⟫

lemma Sn : ⟪d.S,d.u⟫ = 0 := by rw [S,inner_add_left,d.pu,d.qu,add_zero]
lemma Dn : ⟪d.D,d.u⟫ = 0 := by rw [D,inner_sub_left,d.pu,d.qu,sub_zero]

lemma heights : d.b^2 + d.c^2 = 7/6 := by
  have h := frame d.design d.u d.u
  rw [d.sum (fun x => ⟪x,d.u⟫ * ⟪x,d.u⟫)] at h
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,d.axis,d.flat,d.pu,d.qu,
    zero_mul,Finset.sum_const_zero] at h
  linarith

lemma S2 : ⟪d.S,d.S⟫ = a := d.param

lemma D2 : ⟪d.D,d.D⟫ = 5/3-a := by
  have h := d.param
  simp only [inner_add_left,inner_add_right] at h
  simp only [D,inner_sub_left,inner_sub_right]
  linarith [d.heights,d.spl,d.sql]

lemma pv : ⟪d.p,d.p⟫ = 5/12 + d.t/2 := by
  simp only [t,S,D,inner_add_left,inner_sub_right,real_inner_comm d.p d.q]
  linarith [d.heights,d.spl,d.sql]

lemma qv : ⟪d.q,d.q⟫ = 5/12 - d.t/2 := by
  linarith [d.pv,d.heights,d.spl,d.sql]

lemma pq : ⟪d.p,d.q⟫ = a/2 - 5/12 := by
  have h := d.param
  simp only [inner_add_left,inner_add_right,real_inner_comm d.p d.q] at h
  linarith [d.pv,d.qv]

lemma bv : d.b^2 = 7/12 - d.t/2 := by linarith [d.pv,d.spl]
lemma cv : d.c^2 = 7/12 + d.t/2 := by linarith [d.qv,d.sql]

lemma centered : ∑ i, d.F i = (-2:ℝ) • d.S := by
  have h : ∑ i, X i = 0 := d.design.2.1
  rw [d.sum (fun x => x)] at h
  calc
    _ = ∑ i, d.F i - (∑ i, X i) := by rw [show ∑ i, X i = 0 from d.design.2.1,sub_zero]
    _ = _ := by rw [d.sum (fun x => x),S]; module

lemma quad (x y : E) (hx : ⟪x,d.u⟫ = 0) (hy : ⟪y,d.u⟫ = 0) :
    (∑ i, ⟪d.F i,x⟫ * ⟪d.F i,y⟫) + ⟪d.S,x⟫ * ⟪d.S,y⟫ +
      ⟪d.D,x⟫ * ⟪d.D,y⟫ = 7/3 * ⟪x,y⟫ := by
  have he := frame d.design x y
  rw [d.sum (fun v => ⟪v,x⟫ * ⟪v,y⟫)] at he
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_comm x d.u,
    real_inner_comm y d.u,hx,hy] at he
  simp only [S,D,inner_add_left,inner_sub_left]
  linarith

def L (i : J) := ⟪d.F i,d.S⟫
def R (i : J) := ⟪d.F i,d.D⟫

-- G i is the edge opposite the i-th point of the fixed triangle.
def G (i : J) := 2*a + 2*d.L i - 1/2

lemma totalL : ∑ i, d.L i = -2*a := by
  unfold L
  rw [← sum_inner,d.centered,real_inner_smul_left,d.S2]

lemma totalR : ∑ i, d.R i = -2*d.t := by
  unfold R
  rw [← sum_inner,d.centered,real_inner_smul_left,t]

lemma totalG : ∑ i, d.G i = 2*a-3/2 := by
  have h := d.totalL
  rw [Fin.sum_univ_three] at h ⊢
  unfold G
  linarith

lemma edge (i j k : J) (he : d.F i + d.F j + d.F k = ∑ n, d.F n) :
    ⟪d.F i,d.F j⟫ = d.G k := by
  have h : d.F i + d.F j = (-2:ℝ) • d.S - d.F k := eq_sub_iff_add_eq.mpr (he.trans d.centered)
  have hh := congrArg (fun x => ⟪x,x⟫) h
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,d.S2,d.unit,real_inner_comm (d.F i) (d.F j),
    real_inner_comm (d.F k) d.S] at hh
  unfold G L
  linarith

lemma e01 : ⟪d.F 0,d.F 1⟫ = d.G 2 := d.edge _ _ _ (by rw [Fin.sum_univ_three])
lemma e02 : ⟪d.F 0,d.F 2⟫ = d.G 1 := d.edge _ _ _ (by rw [Fin.sum_univ_three]; abel)
lemma e12 : ⟪d.F 1,d.F 2⟫ = d.G 0 := d.edge _ _ _ (by rw [Fin.sum_univ_three]; abel)
lemma e10 : ⟪d.F 1,d.F 0⟫ = d.G 2 := (real_inner_comm _ _).trans d.e01
lemma e20 : ⟪d.F 2,d.F 0⟫ = d.G 1 := (real_inner_comm _ _).trans d.e02
lemma e21 : ⟪d.F 2,d.F 1⟫ = d.G 0 := (real_inner_comm _ _).trans d.e12

lemma Lsq : ∑ i, d.L i ^2 = 7/3 * a - a^2 - d.t^2 := by
  have h := d.quad _ _ d.Sn d.Sn
  rw [d.S2,real_inner_comm d.S d.D] at h
  simp only [L,t,sq]
  linarith

lemma Rsq : ∑ i, d.R i ^2 = 7/3 * (5/3-a) - (5/3-a)^2 - d.t^2 := by
  have h := d.quad _ _ d.Dn d.Dn
  rw [d.D2] at h
  simp only [R,t,sq]
  linarith

lemma row (i : J) :
    (∑ j, ⟪d.F j,d.F i⟫^2) + d.L i ^2 + d.R i ^2 = 7/3 := by
  have h := d.quad _ _ (d.flat i) (d.flat i)
  rw [d.unit i,real_inner_comm (d.F i) d.S,real_inner_comm (d.F i) d.D,mul_one] at h
  simpa only [sq,L,R] using h

lemma normG :
    3 + 2*(∑ j,d.G j ^2) + (∑ j,d.L j ^2) + (∑ j,d.R j ^2) = 7 := by
  have h := d.row 0
  have i := d.row 1
  have j := d.row 2
  simp only [Fin.sum_univ_three,d.unit,d.e01,d.e02,d.e10,d.e12,d.e20,d.e21] at h i j ⊢
  linarith

lemma expandG : (∑ j,d.G j ^2) =
    3*(2*a-1/2)^2 + 4*(2*a-1/2)*(-2*a) + 4*(∑ j,d.L j ^2) := by
  have h (j : J) : d.G j ^2 =
      (2*a-1/2)^2 + 4*(2*a-1/2)*d.L j + 4*d.L j ^2 := by unfold G; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    d.totalL]
  simp [J]

def excess (a : ℝ) := -9/5*a^2 + 9/5*a - 5/36

lemma t_sq : d.t^2 = excess a := by
  have h := d.normG
  rw [d.expandG,d.Lsq,d.Rsq] at h
  unfold excess
  linarith

lemma g_sq : ∑ j, d.G j ^2 = 3*(2*a-1/2)^2 + 4*(2*a-1/2)*(-2*a) +
    4*(7/3*a-a^2-excess a) := by
  rw [d.expandG,d.Lsq,d.t_sq]

include d in
lemma bounds : 1/2 - Real.sqrt 14/9 ≤ a ∧ a ≤ 1/2 + Real.sqrt 14/9 := by
  have h : 0 ≤ excess a := d.t_sq ▸ sq_nonneg _
  unfold excess at h
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
  have p := Real.sqrt_nonneg 14
  constructor <;> nlinarith [sq_nonneg (a-1/2)]

-- The three vectors in the fixed plane are dependent. Contracting a
-- dependence with the three rows gives the determinant identity without
-- dividing by any of the edges.
lemma degenerate :
    (∑ i, d.G i ^2) = 1 + 2*d.G 0*d.G 1*d.G 2 := by
  have hd : ¬LinearIndependent ℝ d.F := by
    intro h
    have hs : Submodule.span ℝ (range d.F) = ⊤ :=
      h.span_eq_top_of_card_eq_finrank (by simp [J,E])
    have hsub : Submodule.span ℝ (range d.F) ≤ LinearMap.ker (innerₛₗ ℝ d.u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ⟪d.u,d.F i⟫ = 0
      rw [real_inner_comm,d.flat]
    have he : ⟪d.u,d.u⟫ = 0 := hsub (show d.u ∈ Submodule.span ℝ (range d.F) by simp [hs])
    exact one_ne_zero (d.axis.symm.trans he)
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  have row' (j : J) : ∑ k,c k * ⟪d.F k,d.F j⟫ = 0 := by
    have h := congrArg (fun v => ⟪v,d.F j⟫) hc
    simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using h
  have x := row' 0
  have y := row' 1
  have z := row' 2
  simp only [Fin.sum_univ_three,d.unit,d.e01,d.e02,d.e10,d.e12,d.e20,d.e21,mul_one] at x y z ⊢
  apply mul_left_cancel₀ hi
  fin_cases i
  · change c 0 * _ = c 0 * _
    linear_combination (d.G 0^2-1) * x + (d.G 2-d.G 0*d.G 1)*y + (d.G 1-d.G 0*d.G 2)*z
  · change c 1 * _ = c 1 * _
    linear_combination (d.G 2-d.G 0*d.G 1)*x + (d.G 1^2-1)*y + (d.G 0-d.G 1*d.G 2)*z
  · change c 2 * _ = c 2 * _
    linear_combination (d.G 1-d.G 0*d.G 2)*x + (d.G 0-d.G 1*d.G 2)*y + (d.G 2^2-1)*z

def m₂ (a : ℝ) := 3*(2*a-1/2)^2 + 4*(2*a-1/2)*(-2*a) + 4*(7/3*a-a^2-excess a)
def m₁ (a : ℝ) := 2*a-3/2
def m₃ (a : ℝ) := (3*m₁ a*m₂ a - (m₁ a)^3 + 3*(m₂ a-1))/2

lemma G1 : ∑ i,d.G i = m₁ a := d.totalG
lemma G2 : ∑ i,d.G i ^ 2 = m₂ a := d.g_sq

lemma G3 : ∑ i,d.G i ^3 = m₃ a := by
  unfold m₃
  rw [← d.G1,← d.G2,Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
  have h := d.degenerate
  rw [Fin.sum_univ_three] at h
  linear_combination -3/2 * h

lemma R2 (i : J) : d.R i ^2 = 4/3 - m₂ a + d.G i ^2 - d.L i ^2 := by
  have h := d.row i
  rw [← d.G2]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl <;>
    simp only [Fin.sum_univ_three,d.unit,d.e01,d.e02,d.e10,d.e12,d.e20,d.e21] at h ⊢ <;>
    linarith

lemma LF (i : J) : d.L i = d.G i/2 - a + 1/4 := by unfold G; ring

lemma innerPQ (i : J) :
    ⟪d.F i,d.p⟫ = (d.L i + d.R i)/2 ∧ ⟪d.F i,d.q⟫ = (d.L i - d.R i)/2 := by
  simp only [L,R,S,D,inner_add_right,inner_sub_right]
  constructor <;> ring

def other (H : E → ℝ) := H (d.p + d.b • d.u) + H (d.p - d.b • d.u) +
    H (d.q + d.c • d.u) + H (d.q - d.c • d.u)

lemma splitSum (H : E → ℝ) :
    (∑ i, H (X i)) = (∑ i, H (d.F i)) + d.other H := by
  rw [d.sum H]
  unfold other
  ring

def W (x y : E) := ⟪x,y⟫ ^ 3

lemma blocks : cubeNorm X =
    (∑ i,∑ j, W (d.F i) (d.F j)) + 2*(∑ i,d.other (W (d.F i))) +
      d.other (fun x => d.other (W x)) := by
  change (∑ i, ∑ j,W (X i) (X j)) = _
  have h (x : E) : ∑ j, W x (X j) = (∑ j, W x (d.F j)) + d.other (W x) :=
    d.splitSum (W x)
  rw [d.splitSum (fun x => ∑ j,W x (X j))]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  have sym (x : E) (i : J) : W x (d.F i) = W (d.F i) x := by
    unfold W;rw [real_inner_comm]
  simp only [other,Finset.sum_add_distrib]
  simp_rw [sym (d.p+d.b • d.u),sym (d.p-d.b • d.u),sym (d.q+d.c • d.u),sym (d.q-d.c • d.u)]
  ring

lemma fixed_cube : ∑ i,∑ j, W (d.F i) (d.F j) = 3 + 2*m₃ a := by
  rw [← d.G3]
  simp only [W,Fin.sum_univ_three,d.unit,d.e01,d.e02,d.e10,d.e12,d.e20,d.e21]
  ring

lemma cross_one (i : J) :
    2*d.other (W (d.F i)) = d.L i ^3+3*d.L i*d.R i ^2 := by
  simp only [other,W,inner_add_right,inner_sub_right,real_inner_smul_right,d.flat,
    (d.innerPQ i).1,(d.innerPQ i).2]
  ring

lemma cross_cube :
    2*(∑ i,d.other (W (d.F i))) =
      (5/4)*m₃ a + (3/2)*(1/4-a)*m₂ a +
        (2-(3/2)*m₂ a-3*(1/4-a)^2)*m₁ a +
        3*(4*(1/4-a)-3*(1/4-a)*m₂ a-2*(1/4-a)^3) := by
  let t : ℝ := 1/4-a
  have he (i : J) : 2*d.other (W (d.F i)) =
      (5/4)*d.G i ^3 + ((3/2)*t)*d.G i ^2 + (2-(3/2)*m₂ a-3*t^2)*d.G i +
        (4*t-3*t*m₂ a-2*t^3) := by
    rw [d.cross_one,d.R2,d.LF]
    unfold t
    ring
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,d.G3,d.G2,d.G1,Finset.sum_const]
  simp [J,t]

lemma reduce_dot (x y : E) (hx : ⟪x,d.u⟫ = 0) (hy : ⟪y,d.u⟫ = 0) (r s : ℝ) :
    ⟪x + r • d.u, y + s • d.u⟫ = ⟪x,y⟫ + r*s := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm y d.u,hx,hy,d.axis]
  ring

lemma off_cube : d.other (fun x => d.other (W x)) =
    4 + 2*((-1/6+d.t)^3 + (-1/6-d.t)^3) + 8*(a/2-5/12)^3 +
      24*(a/2-5/12)*(7/12-d.t/2)*(7/12+d.t/2) := by
  have hpp := d.reduce_dot _ _ d.pu d.pu
  have hpq := d.reduce_dot _ _ d.pu d.qu
  have hqp := d.reduce_dot _ _ d.qu d.pu
  have hqq := d.reduce_dot _ _ d.qu d.qu
  simp only [other,W,sub_eq_add_neg,← neg_smul,hpp,hpq,hqp,hqq,real_inner_comm d.p d.q,
    d.pv,d.qv,d.pq]
  have he : d.b*d.b = 7/12-d.t/2 := by rw [← sq,d.bv]
  have hf : d.c*d.c = 7/12+d.t/2 := by rw [← sq,d.cv]
  simp only [mul_neg,neg_mul,neg_neg,he,hf]
  have h : (d.b*d.c)^2 = (7/12-d.t/2)*(7/12+d.t/2) := by rw [mul_pow,d.bv,d.cv]
  linear_combination 24*(a/2-5/12)*h

include d in
lemma formula : cubeNorm X = -18*a^3+27*a^2-45*a/8+149/144 := by
  rw [d.blocks,d.fixed_cube,d.cross_cube,d.off_cube]
  have ht := d.t_sq
  unfold m₃ m₂ m₁ excess
  unfold excess at ht
  linear_combination (1/2-3*a)*ht

lemma match_three (x y : J → ℝ) (h1 : ∑ i,x i = ∑ i,y i)
    (h2 : ∑ i,x i^2 = ∑ i,y i^2) (h3 : x 0*x 1*x 2 = y 0*y 1*y 2) :
    ∃ π : Equiv.Perm J, ∀ i, x i = y (π i) := by
  have eval (f : J → ℝ) (t : ℝ) :
      (t-f 0)*(t-f 1)*(t-f 2) = t^3 - (∑ i,f i)*t^2 +
        ((∑ i,f i)^2 - (∑ i,f i^2))*t/2 - f 0*f 1*f 2 := by
    simp only [Fin.sum_univ_three]
    ring
  have eq : (x 0-y 0)*(x 0-y 1)*(x 0-y 2) = 0 := by
    rw [eval,← h1,← h2,← h3,← eval x (x 0),sub_self,zero_mul,zero_mul]
  have ex : ∃ k, x 0 = y k := by
    simp only [mul_eq_zero,sub_eq_zero] at eq
    rcases eq with (e|e)|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  obtain ⟨k,hk⟩ := ex
  let σ := Equiv.swap (0 : J) k
  let z := y ∘ σ
  have ez : x 0 = z 0 := by simpa [z,σ] using hk
  have a : ∑ i,x i = ∑ i,z i := h1.trans (Equiv.sum_comp σ y).symm
  have b : ∑ i,x i ^ 2 = ∑ i,z i ^ 2 := h2.trans (Equiv.sum_comp σ (fun i => y i ^ 2)).symm
  rw [Fin.sum_univ_three,Fin.sum_univ_three,ez] at a b
  have e : (x 1-z 1)*(x 1-z 2) = 0 := by
    linear_combination (x 1-x 2-z 1-z 2)*a/2 + b/2
  rcases mul_eq_zero.mp e with h|h
  · refine ⟨σ,?_⟩
    intro i
    change x i = z i
    fin_cases i
    · exact ez
    · exact sub_eq_zero.mp h
    · change x 2 = z 2; linarith
  · refine ⟨(Equiv.swap 1 2).trans σ,?_⟩
    intro i
    change x i = z (Equiv.swap 1 2 i)
    fin_cases i
    · exact ez
    · exact sub_eq_zero.mp h
    · change x 2 = z 1; linarith

def perm (π : Equiv.Perm J) : Data X a :=
  { d with
    F := d.F ∘ π
    flat := fun i => d.flat (π i)
    cover := by rw [d.cover,Set.range_comp,Equiv.range_eq_univ,Set.image_univ] }

def flip : Data X a :=
  { d with
    p := d.q, q := d.p, b := d.c, c := d.b
    pu := d.qu, qu := d.pu, pb := d.pc, pc := d.pb
    param := by rw [add_comm,d.param]
    cover := by
      rw [d.cover]
      ext x
      simp only [mem_union,mem_insert_iff,mem_singleton_iff]
      tauto }

lemma match_G (e : Data Y a) : ∃ e' : Data Y a, ∀ i, d.G i = e'.G i := by
  obtain ⟨π,hπ⟩ := match_three d.G e.G (d.G1.trans e.G1.symm) (d.G2.trans e.G2.symm)
    (by linarith [d.G2,e.G2,d.degenerate,e.degenerate])
  exact ⟨e.perm π,hπ⟩

lemma fixed_gram (e : Data Y a) (h : ∀ i, d.G i = e.G i) (i j : J) :
    ⟪d.F i,d.F j⟫ = ⟪e.F i,e.F j⟫ := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl|rfl|rfl <;>
    simp only [d.unit,e.unit,d.e01,d.e02,d.e10,d.e12,d.e20,d.e21,
      e.e01,e.e02,e.e10,e.e12,e.e20,e.e21,h]

lemma outer (i j : J) :
    d.R i * d.R j = 7/3 * ⟪d.F i,d.F j⟫ - d.L i*d.L j -
      ∑ k, ⟪d.F k,d.F i⟫ * ⟪d.F k,d.F j⟫ := by
  have h := d.quad _ _ (d.flat i) (d.flat j)
  rw [real_inner_comm (d.F i) d.S,real_inner_comm (d.F j) d.S,
      real_inner_comm (d.F i) d.D,real_inner_comm (d.F j) d.D] at h
  unfold L R
  linarith

lemma match_R (e : Data Y a) :
    ∃ e' : Data Y a, (∀ i, d.G i = e'.G i) ∧ ∀ i,d.R i = e'.R i := by
  obtain ⟨f,h⟩ := d.match_G e
  have eq (i j : J) : d.R i*d.R j = f.R i*f.R j := by
    simp only [d.outer i j,f.outer i j,d.fixed_gram f h,d.LF,f.LF,h]
  by_cases h0 : ∀ i, d.R i = f.R i
  · exact ⟨f,h,h0⟩
  simp only [not_forall] at h0
  obtain ⟨i,hi⟩ := h0
  have hn : d.R i = -f.R i :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq,sq,eq i i])).resolve_left hi
  have hz : f.R i ≠ 0 := by intro he; exact hi (by rw [hn,he,neg_zero])
  refine ⟨f.flip,?_,?_⟩
  · intro j
    rw [h j]
    simp only [G,L,S,flip,add_comm f.p f.q]
  · intro j
    have h1 := eq i j
    rw [hn] at h1
    have hv : d.R j = -f.R j := mul_left_cancel₀ hz (by linarith)
    rw [hv]
    simp only [R,D,flip,inner_sub_right]
    ring

lemma extend (e : Data Y a) (hb : d.b = e.b) (hc : d.c = e.c) (x y : E)
    (f : ∀ i, ⟪x,d.F i⟫ = ⟪y,e.F i⟫)
    (p : ⟪x,d.p⟫ = ⟪y,e.p⟫) (q : ⟪x,d.q⟫ = ⟪y,e.q⟫) (u : ⟪x,d.u⟫ = ⟪y,e.u⟫)
    (j : I) : ⟪x,d.code j⟫ = ⟪y,e.code j⟫ := by
  fin_cases j
  · exact f 0
  · exact f 1
  · exact f 2
  · change ⟪x,d.p+d.b • d.u⟫ = ⟪y,e.p+e.b • e.u⟫
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hb,p,u]
  · change ⟪x,d.p-d.b • d.u⟫ = ⟪y,e.p-e.b • e.u⟫
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hb,p,u]
  · change ⟪x,d.q+d.c • d.u⟫ = ⟪y,e.q+e.c • e.u⟫
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hc,q,u]
  · change ⟪x,d.q-d.c • d.u⟫ = ⟪y,e.q-e.c • e.u⟫
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hc,q,u]

lemma gram (e : Data Y a) (h : ∀ i,d.G i = e.G i) (hr : ∀ i,d.R i = e.R i)
    (i j : I) : ⟪d.code i,d.code j⟫ = ⟪e.code i,e.code j⟫ := by
  have ht : d.t = e.t := by
    have hd := d.totalR
    simp_rw [hr] at hd
    linarith [e.totalR]
  have hb : d.b = e.b := (sq_eq_sq₀ d.pb.le e.pb.le).mp (by rw [d.bv,e.bv,ht])
  have hc : d.c = e.c := (sq_eq_sq₀ d.pc.le e.pc.le).mp (by rw [d.cv,e.cv,ht])
  have fp (k : J) : ⟪d.F k,d.p⟫ = ⟪e.F k,e.p⟫ := by
    rw [(d.innerPQ k).1,(e.innerPQ k).1,d.LF,e.LF,h,hr]
  have fq (k : J) : ⟪d.F k,d.q⟫ = ⟪e.F k,e.q⟫ := by
    rw [(d.innerPQ k).2,(e.innerPQ k).2,d.LF,e.LF,h,hr]
  apply d.extend e hb hc
  · intro k
    rw [real_inner_comm (d.F k),real_inner_comm (e.F k)]
    exact d.extend e hb hc _ _ (d.fixed_gram e h k) (fp k) (fq k)
      ((d.flat k).trans (e.flat k).symm) i
  · rw [real_inner_comm d.p,real_inner_comm e.p]
    refine d.extend e hb hc _ _ ?_ (by rw [d.pv,e.pv,ht]) (d.pq.trans e.pq.symm)
      (d.pu.trans e.pu.symm) i
    intro k
    rw [real_inner_comm (d.F k),real_inner_comm (e.F k),fp]
  · rw [real_inner_comm d.q,real_inner_comm e.q]
    refine d.extend e hb hc _ _ ?_ ?_ (by rw [d.qv,e.qv,ht]) (d.qu.trans e.qu.symm) i
    · intro k
      rw [real_inner_comm (d.F k),real_inner_comm (e.F k),fq]
    · rw [real_inner_comm d.p,real_inner_comm e.p,d.pq,e.pq]
  · rw [real_inner_comm d.u,real_inner_comm e.u]
    refine d.extend e hb hc _ _ ?_ ?_ ?_ (d.axis.trans e.axis.symm) i
    · intro k
      rw [real_inner_comm (d.F k),real_inner_comm (e.F k),d.flat,e.flat]
    · rw [real_inner_comm d.p,real_inner_comm e.p,d.pu,e.pu]
    · rw [real_inner_comm d.q,real_inner_comm e.q,d.qu,e.qu]

end Data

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

end M317Aux
open M317Aux

theorem verifiedM317 (hM303 : M303) : M317 := by
  intro X a hX h
  obtain ⟨d⟩ := build hX (hM303 X hX).1.1 h
  refine ⟨d.bounds.1,d.bounds.2,d.formula,?_⟩
  intro Y hY h'
  obtain ⟨e⟩ := build hY (hM303 Y hY).1.1 h'
  obtain ⟨f,hg,hr⟩ := d.match_R e
  obtain ⟨σ,hσ⟩ := d.labels
  obtain ⟨τ,hτ⟩ := f.labels
  apply same hX hY d.inj (fun i => τ (σ.symm i))
  intro i j
  have eq := d.gram f hg hr (σ.symm i) (σ.symm j)
  simpa only [hσ,hτ,σ.apply_symm_apply] using eq

end Sphere.Proofs
