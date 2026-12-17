import SphereTasks.Part1B
import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace
open Module

namespace Sphere.Proofs
open Sphere.Tasks

namespace M322Aux

abbrev P := Points 7

def base (a b m r z : ℝ) : P :=
  ![xyz 1 0 0,xyz (-a) 0 r,xyz (-a) 0 (-r),
    xyz b m z,xyz b m (-z),xyz b (-m) z,xyz b (-m) (-z)]

def A := (1 + Real.sqrt 14) / 6
def B := (2*A - 1) / 4
def M := Real.sqrt (7/12)
def R := Real.sqrt (1 - A^2)
def Z := Real.sqrt (1 - B^2 - M^2)

lemma reference : reference7 = base A B M R Z := rfl

-- Three sign characters on the four off-axis points. Each gives a
-- genuine design velocity, and only its own active-edge pattern.
def speed (x y u p q t d f g h : ℝ) : P :=
  ![0,xyz x y u,xyz (-x) y u,
    xyz (p+q+t) (-y/2+d+f) (-u/2+g+h),
    xyz (p-q-t) (-y/2-d-f) (-u/2+g-h),
    xyz (-p+q-t) (-y/2+d-f) (-u/2-g-h),
    xyz (-p-q+t) (-y/2-d+f) (-u/2-g+h)]

def mode (a b m r z l j k : ℝ) : P :=
  speed (2*z*r*m*j) (2*m*z*l) (2*z*a*m*j)
    ((a+b)*z*l) ((a*(a+b)-r^2)*m*j) ((m^2-z^2)*k)
    (-b*m*k) ((z^2*a-b*(a*(a+b)-r^2))*j) (b*z*k) ((m^2-b*(a+b))*l)

def gain1 (a b m r z : ℝ) := (2*m^2-a*(a+b))*z + r*(m^2-b*(a+b))
def gain2 (a b m r z : ℝ) := m*(a*(2*z^2-a*(a+b)+r^2) - (a-2*b)*(r*z))
def gain3 (a b m r z : ℝ) := b*(r*z) - a*(m^2-z^2)
def signs (l j k : ℝ) : Fin 4 → ℝ := ![l+j+k,-l+j-k,l-j-k,-l-j+k]

lemma gains : 0 < R ∧ 0 < gain1 A B M R Z ∧ 0 < gain2 A B M R Z ∧ gain3 A B M R Z < 0 := by
  have ha : 0.79 < A ∧ A < 0.8 := by
    unfold A
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
    constructor <;> nlinarith [Real.sqrt_nonneg (14:ℝ)]
  have hb : 0.14 < B ∧ B < 0.15 := by unfold B; constructor <;> linarith
  have hm : M^2 = 7/12 := Real.sq_sqrt (by norm_num)
  have hm' : 0 < M := by unfold M; positivity
  have hr : R^2 = 1-A^2 := Real.sq_sqrt (by nlinarith [ha.1,ha.2])
  have hz : Z^2 = 1-B^2-M^2 := Real.sq_sqrt (by nlinarith [hb.1,hb.2])
  have hr' : 0 < R := Real.sqrt_pos.mpr (by nlinarith [ha.1,ha.2])
  have hz' : 0 < Z := Real.sqrt_pos.mpr (by nlinarith [hb.1,hb.2])
  have hab : A*(A+B) < 0.76 := by nlinarith [ha.1,ha.2,hb.2]
  have hzz : 0.39 < Z^2 ∧ Z^2 < 0.4 := by constructor <;> nlinarith [hb.1,hb.2]
  have hrr : 0.36 < R^2 ∧ R^2 < 0.4 := by constructor <;> nlinarith [ha.1,ha.2]
  have hrz : R*Z < 0.4 := by nlinarith [sq_nonneg (R-Z)]
  have hprod : 0 < R*Z := mul_pos hr' hz'
  unfold gain1 gain2 gain3
  refine ⟨hr',?_,mul_pos hm' ?_,?_⟩
  · exact add_pos (mul_pos (by linarith) hz')
      (mul_pos hr' (by nlinarith [ha.2,hb.1,hb.2]))
  · have h1 : 0.38 < 2*Z^2-A*(A+B)+R^2 := by linarith
    have h2 := mul_lt_mul_of_pos_right (show A-2*B < 0.52 by linarith) hprod
    nlinarith [ha.1,hrr.1,hzz.1]
  · have h1 : 0.18 < M^2-Z^2 := by linarith
    nlinarith [hb.2,ha.1]

variable (a b m r z l j k : ℝ)

lemma speed_centered (x y u p q t d f g h : ℝ) : Centered (speed x y u p q t d f g h) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [speed,xyz,Fin.sum_univ_succ] <;> ring

lemma mode_tangent : Tangent (base a b m r z) (mode a b m r z l j k) := by
  intro i
  fin_cases i <;> simp [base,mode,speed,xyz,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring

lemma mode_moment : dSecond (base a b m r z) (mode a b m r z l j k) = 0 := by
  funext i u
  fin_cases i <;> fin_cases u <;>
    simp [dSecond,base,mode,speed,xyz,Fin.sum_univ_succ] <;> ring

lemma mode_edge :
    (fun i => edgeD (base a b m r z) (mode a b m r z l j k) (activeRef i).1 (activeRef i).2) =
      signs (gain1 a b m r z*l) (gain2 a b m r z*j) (gain3 a b m r z*k) := by
  funext i
  fin_cases i <;> simp [edgeD,activeRef,base,mode,speed,xyz,PiLp.inner_apply,
    Fin.sum_univ_succ,signs,gain1,gain2,gain3] <;> ring

lemma mode_lift (x y u : ℝ) :
    ∃ v,designVelocity v ∧ activeVariation v = signs x y u := by
  let l := x / gain1 A B M R Z
  let j := y / gain2 A B M R Z
  let k := u / gain3 A B M R Z
  refine ⟨mode A B M R Z l j k,⟨?_,speed_centered _ _ _ _ _ _ _ _ _ _,?_⟩,?_⟩
  · rw [reference];exact mode_tangent _ _ _ _ _ _ _ _
  · rw [reference];exact mode_moment _ _ _ _ _ _ _ _
  · unfold activeVariation
    rw [reference]
    have h := mode_edge A B M R Z l j k
    unfold l j k at h
    rwa [mul_div_cancel₀ _ gains.2.1.ne',mul_div_cancel₀ _ gains.2.2.1.ne',
      mul_div_cancel₀ _ gains.2.2.2.ne] at h

lemma lift_edges (z : Fin 4 → ℝ) (hs : (∑ i,z i) = 0) :
    ∃ v,designVelocity v ∧ activeVariation v = z := by
  obtain ⟨v,hv,he⟩ := mode_lift ((z 0 + z 2)/2) ((z 0 + z 1)/2) ((z 0 + z 3)/2)
  refine ⟨v,hv,he.trans ?_⟩
  simp [Fin.sum_univ_succ] at hs
  funext i
  fin_cases i <;> norm_num [signs] <;> linarith

variable {n : ℕ}

lemma map_rank {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ U]
    (T : Submodule ℝ U) (f : U →ₗ[ℝ] V) :
    finrank ℝ (T.map f) + finrank ℝ (T ⊓ f.ker : Submodule ℝ U) = finrank ℝ T := by
  have h := (f.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective T.subtype T.subtype_injective
      (f.ker.comap T.subtype)).finrank_eq,Submodule.map_comap_subtype] at h
  exact h

def radial (X : Points n) : Points n →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

lemma radial_ker (X v : Points n) :
    v ∈ (radial X).ker ↔ Tangent X v := LinearMap.mem_ker.trans funext_iff

lemma tangent_dim {X : Points n} (hx : Configuration X) :
    finrank ℝ (radial X).ker = 2*n := by
  have surj : Function.Surjective (radial X) := by
    intro r
    refine ⟨fun i => r i • X i,?_⟩
    funext i
    simp [radial,real_inner_smul_right,hx.2]
  have h := (radial X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at h
  simp [Points,E,finrank_pi_fintype] at h
  exact Nat.add_left_cancel (h.trans (by ring))

abbrev Output := E × (Fin 5 → ℝ)

def pick (A : Form3) : Fin 5 → ℝ := ![A 0 0,A 1 1,A 0 1,A 0 2,A 1 2]
def fill (x : Fin 5 → ℝ) : Form3 :=
  ![![x 0,x 2,x 3],![x 2,x 1,x 4],![x 3,x 4,-x 0-x 1]]

lemma picked (x : Fin 5 → ℝ) : pick (fill x) = x := by
  funext i;fin_cases i <;> rfl

lemma traceless (x : Fin 5 → ℝ) : tracelessSym (fill x) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [fill,Fin.sum_univ_succ]

def constraints : P →ₗ[ℝ] Output where
  toFun v := (∑ i,v i,pick (dSecond reference7 v))
  map_add' v w := by
    apply Prod.ext
    · simp [Finset.sum_add_distrib]
    · funext i
      fin_cases i <;> simp [pick,dSecond,mul_add,add_mul,
        Finset.sum_add_distrib] <;> ring
  map_smul' c v := by
    apply Prod.ext
    · simp [Finset.smul_sum]
    · funext i
      have h (a b : Fin 3) : dSecond reference7 (c • v) a b = c*dSecond reference7 v a b := by
        rw [dSecond,dSecond,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
        ring
      fin_cases i <;> simp [pick,h]

def activeMap : P →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := activeVariation v
  map_add' v w := by
    funext i
    simp [activeVariation,edgeD,inner_add_left,inner_add_right]
    ring
  map_smul' c v := by
    funext i
    simp [activeVariation,edgeD,real_inner_smul_left,real_inner_smul_right]
    ring

def firstThree : P →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v i := activeMap v i.castSucc
  map_add' v w := by funext i;simp
  map_smul' c v := by funext i;simp

def S : Submodule ℝ P := (radial reference7).ker ⊓ constraints.ker

lemma in_S {v} (hv : designVelocity v) : v ∈ S := by
  refine ⟨(radial_ker _ _).mpr hv.1,LinearMap.mem_ker.mpr ?_⟩
  change ((∑ i,v i),pick (dSecond reference7 v)) = _
  rw [hv.2.1,hv.2.2]
  exact Prod.ext rfl (by funext i;fin_cases i <;> rfl)

lemma dim_S (hM309 : M309) (hM320 : M320) : finrank ℝ S = 6 := by
  have ht : (radial reference7).ker.map constraints = ⊤ := by
    apply top_unique
    rintro ⟨b,x⟩ _
    obtain ⟨v,hv,hb,hx⟩ := hM309 _ ⟨hM320.1.2,hM320.2.1⟩ b _ (traceless x)
    refine ⟨v,(radial_ker _ _).mpr hv,?_⟩
    change ((∑ i,v i),pick (dSecond reference7 v)) = _
    rw [hb,hx,picked]
  have hh := map_rank (radial reference7).ker constraints
  have hd : finrank ℝ (⊤ : Submodule ℝ Output) = 8 := by simp [Output,E]
  rw [ht,hd,tangent_dim hM320.1] at hh
  change 8 + finrank ℝ S = 2 * 7 at hh
  omega

lemma dim_kernel (hM309 : M309) (hM320 : M320) :
    finrank ℝ (S ⊓ firstThree.ker : Submodule ℝ P) = 3 := by
  have ht : S.map firstThree = ⊤ := by
    apply top_unique
    intro x _
    let z : Fin 4 → ℝ := ![x 0,x 1,x 2,-x 0-x 1-x 2]
    obtain ⟨v,hv,he⟩ := lift_edges z (by simp [z,Fin.sum_univ_succ])
    refine ⟨v,in_S hv,?_⟩
    funext i
    change activeVariation v i.castSucc = x i
    rw [he]
    fin_cases i <;> rfl
  have h := map_rank S firstThree
  rw [ht,dim_S hM309 hM320] at h
  simp at h
  omega

def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

lemma skew_spin (w x y : E) : ⟪spin w x,y⟫ + ⟪x,spin w y⟫ = 0 := by
  simp [spin,xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def rot (X : Points n) : E →ₗ[ℝ] Points n where
  toFun w i := spin w (X i)
  map_add' x y := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring
  map_smul' a v := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring

lemma rot_injective : Function.Injective (rot reference7) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  rw [reference] at hw
  have h (i : Fin 7) (k : Fin 3) : spin w (base A B M R Z i) k = 0 :=
    congrArg (fun v : P => v i k) hw
  have h₁ := h 0 1
  have h₂ := h 0 2
  have h₃ := h 1 1
  simp [spin,base,xyz] at h₁ h₂ h₃
  have h₀ : w 0 = 0 := by
    have hp : w 0 * R = 0 := by rw [h₁] at h₃;linarith
    exact (mul_eq_zero.mp hp).resolve_right gains.1.ne'
  apply PiLp.ext
  intro i
  fin_cases i <;> simpa [h₁,h₂,h₀]

lemma design_form {n : ℕ} (X : Points n)
    (hd : ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (n : ℝ)/3 else 0)
    (u v : E) :
    ∑ i, ⟪X i,u⟫ * ⟪X i,v⟫ = (n:ℝ)/3 * ⟪u,v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have ht (b : Fin 3) :
      ∑ i, X i a * u a * (X i b * v b) =
        (if a = b then (n:ℝ)/3 else 0) * (u a * v b) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [ht,ite_mul]

lemma rot_design (hM320 : M320) (w : E) : designVelocity (rot reference7 w) := by
  have hx := hM320.2.1
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := skew_spin w (reference7 i) (reference7 i)
    rw [real_inner_comm (reference7 i)] at h
    change ⟪reference7 i,spin w (reference7 i)⟫ = 0
    linarith
  · change ∑ i,spin w (reference7 i) = 0
    rw [← map_sum,hx.1,map_zero]
  · let e (a : Fin 3) := EuclideanSpace.single a (1:ℝ)
    have he (v : E) (a : Fin 3) : ⟪v,e a⟫ = v a := by
      simp [e,EuclideanSpace.inner_single_right]
    have hs (v : E) (a : Fin 3) : spin w v a = -⟪v,spin w (e a)⟫ := by
      rw [← he]
      exact eq_neg_of_add_eq_zero_left (skew_spin w v (e a))
    funext a b
    have h : dSecond reference7 (rot reference7 w) a b =
        -(∑ i,⟪reference7 i,e a⟫ * ⟪reference7 i,spin w (e b)⟫) -
        (∑ i,⟪reference7 i,spin w (e a)⟫ * ⟪reference7 i,e b⟫) := by
      rw [← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change reference7 i a * spin w (reference7 i) b + spin w (reference7 i) a * reference7 i b = _
      rw [he,he,hs,hs]
      ring
    rw [h,design_form reference7 hx.2,design_form reference7 hx.2]
    change _ = (0 : ℝ)
    linarith [skew_spin w (e a) (e b)]

lemma active_rot (w : E) : activeMap (rot reference7 w) = 0 := by
  funext i
  exact skew_spin w _ _

lemma kernel_eq (hM309 : M309) (hM320 : M320) :
    S ⊓ firstThree.ker = (rot reference7).range := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro v ⟨w,rfl⟩
    refine ⟨in_S (rot_design hM320 w),LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact congrFun (active_rot w) i.castSucc
  · rw [dim_kernel hM309 hM320,LinearMap.finrank_range_of_inj rot_injective]
    simp [E]

lemma first_zero (hM309 : M309) (hM320 : M320)
    {v : P} (hv : v ∈ S) (hz : firstThree v = 0) :
    Rotational reference7 v ∧ activeMap v = 0 := by
  have h : v ∈ (rot reference7).range := by
    rw [← kernel_eq hM309 hM320]
    exact ⟨hv,LinearMap.mem_ker.mpr hz⟩
  obtain ⟨w,rfl⟩ := h
  exact ⟨⟨spin w,skew_spin w,fun _ => rfl⟩,active_rot w⟩

lemma balance (hM309 : M309) (hM320 : M320) {v : P} (hv : designVelocity v) :
    ∑ i,activeVariation v i = 0 := by
  let z := activeVariation v
  let y : Fin 4 → ℝ := ![z 0,z 1,z 2,-z 0-z 1-z 2]
  have hy : ∑ i,y i = 0 := by simp [y,Fin.sum_univ_succ]
  obtain ⟨u,hu,he⟩ := lift_edges y hy
  have hh : firstThree (v-u) = 0 := by
    rw [map_sub,sub_eq_zero]
    funext i
    change z i.castSucc = activeVariation u i.castSucc
    rw [he]
    fin_cases i <;> rfl
  have h1 := (first_zero hM309 hM320 (S.sub_mem (in_S hv) (in_S hu)) hh).2
  rw [map_sub,sub_eq_zero] at h1
  change activeVariation v = activeVariation u at h1
  rwa [h1,he]

end M322Aux

open M322Aux

theorem verifiedM322 (hM309 : M309) (hM310 : M310) (hM320 : M320) (hM129 : M129) : M322 := by
  refine ⟨fun v hv => ⟨balance hM309 hM320 hv,fun hz => ?_⟩,lift_edges⟩
  exact (first_zero hM309 hM320 (in_S hv) (funext fun i => hz i.castSucc)).1

end Sphere.Proofs
