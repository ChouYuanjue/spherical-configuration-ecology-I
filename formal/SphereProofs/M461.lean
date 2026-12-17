/- Formal proof by GPT-6.2 Astra Ultra, including the earlier faithful-action argument. -/
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs.M461Work
open Sphere.Tasks
open scoped RealInnerProductSpace
open Real Module
noncomputable section
variable {n : ℕ}

private abbrev B : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun _ _
private abbrev e (i : Fin 3) : E := B i
private abbrev R (a : ℝ) := turn a 1 1

private lemma coords (x : E) : x = xyz (x 0) (x 1) (x 2) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private lemma xyz_eq (x y z : ℝ) (v : E) :
    xyz x y z = v ↔ x = v 0 ∧ y = v 1 ∧ z = v 2 := by
  constructor
  · intro h
    exact ⟨congrArg (fun u : E => u 0) h, congrArg (fun u : E => u 1) h,
      congrArg (fun u : E => u 2) h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact (coords _).symm

private lemma ip (u v : E) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_three]
  ring

private lemma ecoord (i j : Fin 3) : e i j = if i = j then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply,eq_comm]

private lemma e0 : e 0 = xyz 1 0 0 := by
  symm; apply (xyz_eq _ _ _ _).mpr; norm_num [ecoord]
private lemma e1 : e 1 = xyz 0 1 0 := by
  symm; apply (xyz_eq _ _ _ _).mpr; norm_num [ecoord]
private lemma e2 : e 2 = xyz 0 0 1 := by
  symm; apply (xyz_eq _ _ _ _).mpr; norm_num [ecoord]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma rot_add (a b : ℝ) : R a ∘ R b = R (a+b) := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn, xyz0, xyz1, xyz2, Real.cos_add, Real.sin_add] <;> ring

private lemma rot_zero : R 0 = id := by
  funext x
  simpa [turn] using (coords x).symm

private lemma rot_period : R (2*π) = id := by
  funext x
  simpa [turn] using (coords x).symm

private lemma pres_comp {X : Points n} {f g : E → E} (hf : Preserves X f) (hg : Preserves X g) :
    Preserves X (f ∘ g) := by
  unfold Preserves at *
  rw [Set.image_comp,hg,hf]

private lemma pres_id (X : Points n) : Preserves X id := Set.image_id _

private lemma pres_inv {X : Points n} {f g : E → E} (h : Function.LeftInverse g f)
    (hf : Preserves X f) : Preserves X g := by
  unfold Preserves at *
  rw [← hf,← Set.image_comp,h.id,Set.image_id, hf]

private lemma rot_neg {X : Points n} {a : ℝ} (h : Preserves X (R a)) : Preserves X (R (-a)) := by
  apply pres_inv _ h
  intro x
  change (R (-a) ∘ R a) x = x
  rw [rot_add,neg_add_cancel,rot_zero]; rfl

private lemma rot_nat {X : Points n} {a : ℝ} (h : Preserves X (R a)) (m : ℕ) :
    Preserves X (R ((m : ℝ)*a)) := by
  induction m with
  | zero => simpa [rot_zero] using pres_id X
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← rot_add]
    exact pres_comp ih h

private lemma rot_int {X : Points n} {a : ℝ} (h : Preserves X (R a)) (m : ℤ) :
    Preserves X (R ((m : ℝ)*a)) := by
  cases m with
  | ofNat m => exact rot_nat h m
  | negSucc m =>
    have eq : ((Int.negSucc m : ℤ) : ℝ)*a = -(((m+1:ℕ):ℝ)*a) := by push_cast; ring
    rw [eq]
    exact rot_neg (rot_nat h (m+1))

set_option maxHeartbeats 450000 in
private def linear (a s b : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s b
  map_add' x y := by
    apply (xyz_eq _ _ _ _).mpr
    simp only [turn,PiLp.add_apply,xyz0,xyz1,xyz2]
    constructor <;> [ring; constructor <;> ring]
  map_smul' r x := by
    apply (xyz_eq _ _ _ _).mpr
    simp only [turn,RingHom.id_apply,PiLp.smul_apply,smul_eq_mul,xyz0,xyz1,xyz2]
    constructor <;> [ring; constructor <;> ring]

private lemma turnO (a s b : ℝ) (hs : Sign s) (hb : Sign b) :
    ∃ Q : O, (Q : E → E) = turn a s b := by
  let T := linear a s b
  have si : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have bi : b^2 = 1 := by rcases hb with rfl|rfl <;> norm_num
  have h (x : E) : ‖T x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,ip,ip]
    have ht : (T x) 0 = Real.cos a*x 0 - Real.sin a*(s*x 1) := rfl
    have hu : (T x) 1 = Real.sin a*x 0 + Real.cos a*(s*x 1) := rfl
    have hv : (T x) 2 = b*x 2 := rfl
    change (T x) 0 * (T x) 0 + (T x) 1 * (T x) 1 + (T x) 2 * (T x) 2 = _
    rw [ht,hu,hv]
    linear_combination (x 0^2 + s^2*x 1^2)*Real.sin_sq_add_cos_sq a +
      x 1^2*si + x 2^2*bi
  let L : E →ₗᵢ[ℝ] E := ⟨T,h⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective L.injective),rfl⟩

private lemma angle_low {X : Points n} (hf : (FullGroup X).Finite) (hh : ¬hasHigh X) :
    ∀ a ∈ Set.Ico (0:ℝ) (2*π), Preserves X (R a) → a = 0 ∨ a = π := by
  let S : Set ℝ := {a | a ∈ Set.Ioo (0:ℝ) (2*π) ∧ Preserves X (R a)}
  have hi : Set.InjOn R S := by
    intro s hs t ht eq
    have e₀ := congrArg (fun g : E → E => (g (e 0)) 0) eq
    have e₁ := congrArg (fun g : E → E => (g (e 0)) 1) eq
    have cs : cos s = cos t := by simpa [turn,ecoord,xyz0,xyz1] using e₀
    have sn : sin s = sin t := by simpa [turn,ecoord,xyz0,xyz1] using e₁
    have hcos : cos (s-t) = 1 := by rw [cos_sub,cs,sn]; nlinarith [sin_sq_add_cos_sq t]
    have hzero := (cos_eq_one_iff_of_lt_of_lt (show -(2*π) < s-t by
      have h₁ := hs.1.1; have h₂ := ht.1.2; linarith) (show s-t < 2*π by
      have h₁ := hs.1.2; have h₂ := ht.1.1; linarith)).mp hcos
    linarith
  have hmap : Set.MapsTo R S (FullGroup X) := fun a ha =>
    show R a ∈ FullGroup X from ⟨turnO a 1 1 (Or.inl rfl) (Or.inl rfl),ha.2⟩
  have hS : S.Finite := hf.of_injOn hmap hi
  by_cases hs : S.Nonempty
  · obtain ⟨d,hd,least⟩ := Set.exists_min_image S id hS hs
    have hp : 0 < d := hd.1.1
    have hq : d < 2*π := hd.1.2
    have div (y : ℝ) (hy : Preserves X (R y)) : (⌊y/d⌋ : ℝ) * d = y := by
      let k := ⌊y/d⌋
      let z := y - (k : ℝ)*d
      have hlo : 0 ≤ z := sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _))
      have hhi : z < d := by
        have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (y/d))
        change y - (k : ℝ)*d < d
        linarith
      by_contra he
      have hpos : 0 < z := lt_of_le_of_ne hlo (Ne.symm (sub_ne_zero.mpr (Ne.symm he)))
      have hz : Preserves X (R z) := by
        unfold z
        rw [sub_eq_add_neg,← rot_add]
        exact pres_comp hy (rot_neg (rot_int hd.2 k))
      exact (not_le_of_gt hhi) (least z ⟨⟨hpos,hhi.trans hq⟩,hz⟩)
    have dk := div (2*π) (by rw [rot_period]; exact pres_id _)
    let k := ⌊(2*π)/d⌋.toNat
    have hpos : 0 ≤ ⌊(2*π)/d⌋ := Int.floor_nonneg.mpr (by positivity)
    have kcast : (k : ℝ) = (⌊(2*π)/d⌋ : ℝ) := by
      have hh := Int.toNat_of_nonneg hpos
      exact_mod_cast hh
    have hk : (k:ℝ)*d = 2*π := kcast ▸ dk
    have hk2r : (1:ℝ) < k := by
      apply (mul_lt_mul_iff_of_pos_right hp).mp
      simpa only [one_mul,hk] using hq
    have hk2 : 2 ≤ k := by exact_mod_cast hk2r
    have hkd : 2*π/(k:ℝ) = d := (div_eq_iff (by positivity)).mpr (by nlinarith only [hk])
    have hkle : k ≤ 2 := by
      by_contra! b
      exact hh ⟨k,b, hk2,LinearIsometryEquiv.refl ℝ E,by simpa [hkd] using hd.2⟩
    have hdpi : d = π := by have h2 : k = 2 := hkle.antisymm hk2; simp [h2] at hk; linarith
    intro a ha hv
    have hm := div a hv
    have hm' : (⌊a/d⌋ : ℝ)*π = a := by simpa only [← hdpi] using hm
    have pp := pi_pos
    have h1 : (0:ℝ) ≤ (⌊a/d⌋ : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right pp).mp; simpa only [hm',zero_mul] using ha.1
    have h2 : (⌊a/d⌋ : ℝ) < 2 := by
      apply (mul_lt_mul_iff_of_pos_right pp).mp; simpa only [hm'] using ha.2
    have h3 : (0:ℤ) ≤ ⌊a/d⌋ ∧ ⌊a/d⌋ < 2 := ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    have h4 : ⌊a/d⌋ = 0 ∨ ⌊a/d⌋ = 1 := by omega
    rcases h4 with h4|h4
    · left; simpa [h4] using hm'.symm
    · right; simpa [h4] using hm'.symm
  · intro a ha hv
    by_cases hn : a = 0
    · exact Or.inl hn
    · exact (hs ⟨a,⟨lt_of_le_of_ne ha.1 (Ne.symm hn),ha.2⟩,hv⟩).elim

/-- A spanning configuration has only finitely many symmetries: their restrictions
to the configuration inject into the finite type of relabelings. -/
private lemma finite_full {n : ℕ} {X : Points n} (hspan : FullRank X) :
    (FullGroup X).Finite := by
  classical
  have point (g : FullGroup X) (i : Fin n) : ∃ j, X j = g.val (X i) := by
    have hmem : g.val (X i) ∈ g.val '' Set.range X := ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [g.property.2] at hmem
    exact hmem
  let index (g : FullGroup X) (i : Fin n) : Fin n := (point g i).choose
  have index_spec (g : FullGroup X) (i : Fin n) : X (index g i) = g.val (X i) :=
    (point g i).choose_spec
  have inj : Function.Injective index := by
    intro g h eq
    obtain ⟨a, ha⟩ := g.property.1
    obtain ⟨b, hb⟩ := h.property.1
    have hrest (i : Fin n) : a (X i) = b (X i) := by
      calc
        a (X i) = g.val (X i) := congrFun ha _
        _ = X (index g i) := (index_spec g i).symm
        _ = X (index h i) := congrArg X (congrFun eq i)
        _ = h.val (X i) := index_spec h i
        _ = b (X i) := (congrFun hb _).symm
    have full : a.toLinearEquiv.toLinearMap = b.toLinearEquiv.toLinearMap :=
      LinearMap.ext_on_range hspan hrest
    apply Subtype.ext
    funext x
    exact (congrFun ha x).symm.trans
      ((congrArg (fun L : E →ₗ[ℝ] E => L x) full).trans (congrFun hb x))
  letI : Finite (FullGroup X) := Finite.of_injective index inj
  exact Set.toFinite _

private def det (Q : O) : ℝ := LinearMap.det Q.toLinearMap

private lemma det_adj (F : E →ₗ[ℝ] E) : F.adjoint.det = F.det := by
  rw [← LinearMap.det_toMatrix B.toBasis F.adjoint, LinearMap.toMatrix_adjoint B B]
  simp [Matrix.det_conjTranspose,LinearMap.det_toMatrix]

private lemma det_replace {P Q : O} (h : (P : E → E) = Q) : det P = det Q := by
  have hh : P.toLinearMap = Q.toLinearMap := LinearMap.ext (congrFun h)
  unfold det; rw [hh]

private lemma dtrans (P Q : O) : det (P.trans Q) = det Q * det P := LinearMap.det_comp _ _

private lemma did : det (LinearIsometryEquiv.refl ℝ E) = 1 := LinearMap.det_id

private lemma dprod (Q : O) : det Q * det Q.symm = 1 := by
  have h := congrArg det Q.symm_trans_self
  rw [dtrans,did] at h
  exact h

private lemma fixed_vec (Q : O) (hq : det Q = 1) : ∃ v : E, ‖v‖ = 1 ∧ Q v = v := by
  let F := Q.toLinearMap - LinearMap.id
  have hs : F.adjoint = -(Q.symm.toLinearMap.comp F) := by
    ext x
    simp [F,LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  have he := det_adj F
  rw [hs,show -(Q.symm.toLinearMap.comp F) = (-1:ℝ) • (Q.symm.toLinearMap.comp F) by simp,
    LinearMap.det_smul,LinearMap.det_comp,finrank_euclideanSpace_fin] at he
  have hh := dprod Q
  rw [hq,one_mul] at hh
  change LinearMap.det Q.symm.toLinearMap = 1 at hh
  rw [hh,one_mul] at he
  have hz : F.det = 0 := by nlinarith
  have hn := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hfix : Q v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  refine ⟨‖v‖⁻¹ • v, ?_, by rw [map_smul,hfix]⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private def move (Q : O) (X : Points n) : Points n := fun i => Q (X i)
private def conj (P Q : O) : O := (P.symm.trans Q).trans P

private lemma conj_det (P Q : O) : det (conj P Q) = det Q := by
  rw [conj,dtrans,dtrans,← mul_assoc,mul_comm (det P) (det Q),mul_assoc,dprod,mul_one]

private lemma move_pres (P Q : O) (X : Points n) :
    Preserves (move P X) (conj P Q) ↔ Preserves X Q := by
  have h : Set.range (move P X) = P '' Set.range X := by rw [← Set.range_comp];rfl
  have hc : (conj P Q : E → E) ∘ P = P ∘ Q := by ext x; simp [conj]
  unfold Preserves
  rw [h,← Set.image_comp,hc,Set.image_comp]
  exact Set.image_injective.mpr P.injective |>.eq_iff

private lemma high_move (X : Points n) (P : O) : hasHigh (move P X) → hasHigh X := by
  rintro ⟨k,hk,hb,Q,hQ⟩
  exact ⟨k,hk,hb,P.trans Q,hQ⟩

private lemma full_move {X : Points n} (h : FullRank X) (Q : O) : FullRank (move Q X) := by
  unfold FullRank at *
  have hh : Set.range (move Q X) = Q '' Set.range X := by rw [← Set.range_comp];rfl
  rw [hh]
  change Submodule.span ℝ (Q.toLinearMap '' Set.range X) = ⊤
  rw [← Submodule.map_span Q.toLinearMap,h,Submodule.map_top,
    LinearMap.range_eq_top.mpr Q.surjective]

private lemma axis_basis {v : E} (hv : ‖v‖ = 1) : ∃ P : O, P v = e 2 := by
  let s : Set (Fin 3) := {2}
  have hh : Orthonormal ℝ (s.domRestrict (fun _ => v)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have he : i = j := Subtype.ext (i.property.trans j.property.symm)
    rw [he,if_pos rfl]
    simpa [real_inner_self_eq_norm_sq,hv]
  obtain ⟨b,hb⟩ := hh.exists_orthonormalBasis_extension_of_card_eq
    (show finrank ℝ E = Fintype.card (Fin 3) from finrank_euclideanSpace_fin)
  refine ⟨b.repr,?_⟩
  rw [← hb 2 (by simp [s])]
  rw [b.repr_self]
  exact (EuclideanSpace.basisFun_apply _ _ _).symm

private def mat (Q : O) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => Q (e j) i

private lemma matrix_det (Q : O) : det Q = (mat Q).det := by
  rw [det,← LinearMap.det_toMatrix B.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (B.repr (Q (e j))) i = _
  rw [EuclideanSpace.basisFun_repr]
  rfl

private lemma block (Q : O) (hq : det Q = 1) {b : ℝ}
    (hb : Sign b) (h : Q (e 2) = b • e 2) :
    ∃ a ∈ Set.Ico (0:ℝ) (2*π), (Q : E → E) = turn a b b := by
  let p := Q (e 0) 0
  let q := Q (e 0) 1
  let r := Q (e 1) 0
  let s := Q (e 1) 1
  have bb : b*b = 1 := by rcases hb with rfl|rfl <;> norm_num
  have bn : b ≠ 0 := by intro he; simp [he] at bb
  have hz (i : Fin 3) (hi : i ≠ 2) : Q (e i) 2 = 0 := by
    have hh := Q.inner_map_map (e i) (e 2)
    rw [h] at hh
    simp only [real_inner_smul_right,EuclideanSpace.inner_basisFun_real,ecoord,if_neg hi] at hh
    exact (mul_eq_zero.mp hh).resolve_left bn
  have h0 := hz 0 (by decide)
  have h1 := hz 1 (by decide)
  have hu : p*p+q*q=1 := by
    have hh := Q.inner_map_map (e 0) (e 0)
    rw [ip, h0] at hh
    have he : ⟪e 0,e 0⟫ = 1 := by rw [ip]; norm_num [e0,e1,xyz0,xyz1,xyz2]
    rw [he] at hh
    simpa only [zero_mul,add_zero] using hh
  have huv : p*r+q*s=0 := by
    have hh := Q.inner_map_map (e 0) (e 1)
    rw [ip, h0, h1] at hh
    have he : ⟪e 0,e 1⟫ = 0 := by rw [ip]; norm_num [e0,e1,xyz0,xyz1,xyz2]
    rw [he] at hh
    simpa only [zero_mul,add_zero] using hh
  have hd : p*s-q*r=b := by
    rw [matrix_det,Matrix.det_fin_three] at hq
    have hz0 : mat Q 2 0 = 0 := h0
    have hz1 : mat Q 2 1 = 0 := h1
    have hb' : mat Q 2 2 = b := by change (Q (e 2)) 2 = _; rw [h,e2]; simp [PiLp.smul_apply,xyz2]
    have hb0 : mat Q 0 2 = 0 := by change (Q (e 2)) 0 = _; rw [h,e2]; simp [PiLp.smul_apply,xyz0]
    have hb1 : mat Q 1 2 = 0 := by change (Q (e 2)) 1 = _; rw [h,e2]; simp [PiLp.smul_apply,xyz1]
    rw [hz0,hz1,hb',hb0,hb1] at hq
    simp only [mul_zero,zero_mul,sub_zero,add_zero] at hq
    change p*s*b-r*q*b=1 at hq
    have hh : b*(p*s-q*r)=1 := by linear_combination hq
    apply mul_left_cancel₀ bn
    exact hh.trans bb.symm
  have hr : r = -(b*q) := by
    linear_combination r*(1-hu) + p*huv - q*hd
  have hs : s = b*p := by
    linear_combination s*(1-hu) + q*huv + p*hd
  let z : ℂ := ⟨p,q⟩
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change p*p+q*q=1^2
    simpa using hu
  have hc : cos (Complex.arg z) = p := by simpa [hn,z] using Complex.norm_mul_cos_arg z
  have hh : sin (Complex.arg z) = q := by simpa [hn,z] using Complex.norm_mul_sin_arg z
  let a := if Complex.arg z < 0 then Complex.arg z + 2*π else Complex.arg z
  have ha : a ∈ Set.Ico (0:ℝ) (2*π) := by
    have lo := Complex.neg_pi_lt_arg z
    have hi := Complex.arg_le_pi z
    have pp := pi_pos
    dsimp [a]; split_ifs <;> constructor <;> linarith
  have ca : cos a = p := by dsimp [a]; split_ifs <;> simpa [hc]
  have sa : sin a = q := by dsimp [a]; split_ifs <;> simpa [hh]
  refine ⟨a,ha,?_⟩
  have ee : Q.toLinearMap = linear a b b := by
    apply B.toBasis.ext
    intro j
    change Q (e j) = turn a b b (e j)
    fin_cases j
    · change Q (e 0) = turn a b b (e 0)
      symm; apply (xyz_eq _ _ _ _).mpr
      exact ⟨by change cos a * e 0 0 - sin a*(b*e 0 1) = p; rw [ca,e0,xyz0,xyz1]; ring,
        by change sin a * e 0 0 + cos a*(b*e 0 1) = q; rw [sa,e0,xyz0,xyz1]; ring,
        by change b*e 0 2 = Q (e 0) 2; rw [h0,e0,xyz2,mul_zero]⟩
    · change Q (e 1) = turn a b b (e 1)
      symm; apply (xyz_eq _ _ _ _).mpr
      constructor
      · change cos a * e 1 0 - sin a*(b*e 1 1) = r
        rw [hr,ca,sa,e1,xyz0,xyz1]; ring
      · constructor
        · change sin a * e 1 0 + cos a*(b*e 1 1) = s
          rw [hs,ca,sa,e1,xyz0,xyz1]; ring
        · change b*e 1 2 = Q (e 1) 2
          rw [h1,e1,xyz2,mul_zero]
    · change Q (e 2) = turn a b b (e 2)
      rw [h,e2]; symm; apply (xyz_eq _ _ _ _).mpr
      norm_num [PiLp.smul_apply,xyz0,xyz1,xyz2]
  exact funext (LinearMap.congr_fun ee)
private lemma half_pi : halfTurn (e 2) = R π := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [halfTurn,turn,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,ecoord,xyz0,xyz1,xyz2, EuclideanSpace.inner_single_right] <;> ring

private lemma half_map (P : O) (u x : E) : P (halfTurn u x) = halfTurn (P u) (P x) := by
  simp [halfTurn,P.inner_map_map]

private lemma half_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    halfTurn u (halfTurn u x) = x := by
  have h : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have h₁ : ⟪halfTurn u x,u⟫ = ⟪x,u⟫ := by
    rw [halfTurn, inner_sub_left, real_inner_smul_left,h,mul_one];ring
  change (2*⟪halfTurn u x,u⟫) • u - halfTurn u x = x
  rw [h₁,halfTurn,sub_sub_cancel]

private lemma half_not_id {u : E} (hu : ‖u‖ = 1) : halfTurn u ≠ id := by
  obtain ⟨P,hP⟩ := axis_basis hu
  intro he
  have he' : halfTurn (e 2) (e 0) = e 0 := by
    rw [← hP,← P.apply_symm_apply (e 0),← half_map,he];rfl
  have eq := congrArg (fun x : E => x 0) he'
  norm_num [halfTurn,PiLp.sub_apply,PiLp.smul_apply,ecoord,ip] at eq

private lemma proper_half {X : Points n} (hX : FullRank X) (hh : ¬hasHigh X)
    {Q : O} (hq : det Q = 1) (hQ : Preserves X Q) :
    (Q : E → E) = id ∨ ∃ u, ‖u‖ = 1 ∧ (Q : E → E) = halfTurn u := by
  obtain ⟨u,hu,hfix⟩ := fixed_vec Q hq
  obtain ⟨P,hPu⟩ := axis_basis hu
  let A := conj P Q
  have hdet : det A = 1 := (conj_det _ _).trans hq
  have hp : A (e 2) = (1:ℝ) • e 2 := by
    rw [← hPu]; simp [A,conj,hfix]
  obtain ⟨a,ha,hA⟩ := block A hdet (Or.inl rfl) hp
  have hR : Preserves (move P X) (R a) := by
    change Preserves (move P X) (turn a 1 1)
    rw [← hA]
    exact (move_pres P Q X).mpr hQ
  rcases angle_low (finite_full (full_move hX P)) (fun h => hh (high_move X P h)) a ha hR with rfl|rfl
  · left
    funext x
    apply P.injective
    have eq := congrFun (hA.trans rot_zero) (P x)
    simpa [A,conj] using eq
  · right
    refine ⟨u,hu,?_⟩
    funext x
    apply P.injective
    have eq := congrFun (hA.trans half_pi.symm) (P x)
    simpa [A,conj,← hPu,← half_map] using eq

private lemma part_alt {X : Points n} (g : E → E) :
    g ∈ properPart X ↔ ∃ Q : O, det Q = 1 ∧ (Q : E → E) = g ∧ Preserves X g := by
  constructor <;> rintro ⟨Q,hd,he,hp⟩ <;> exact ⟨Q,hd,he.symm,hp⟩

private lemma part_id (X : Points n) : id ∈ properPart X :=
  (part_alt _).mpr ⟨LinearIsometryEquiv.refl ℝ E,did,rfl,pres_id _⟩

private lemma part_comp {X : Points n} {g f : E → E}
    (hg : g ∈ properPart X) (hf : f ∈ properPart X) : g ∘ f ∈ properPart X := by
  obtain ⟨P,hP,rfl,hp⟩ := (part_alt g).mp hg
  obtain ⟨Q,hQ,rfl,hq⟩ := (part_alt f).mp hf
  exact (part_alt _).mpr ⟨Q.trans P,by rw [dtrans,hP,hQ,mul_one],rfl,pres_comp hp hq⟩

private lemma part_half {X : Points n} (hx : FullRank X) (hh : ¬hasHigh X)
    {g : E → E} (hg : g ∈ properPart X) :
    g = id ∨ ∃ u, ‖u‖ = 1 ∧ g = halfTurn u := by
  obtain ⟨Q,hQ,rfl,hp⟩ := (part_alt g).mp hg
  exact proper_half hx hh hQ hp

private lemma part_sq {X : Points n} {g : E → E}
    (hx : FullRank X) (hh : ¬hasHigh X) (hg : g ∈ properPart X) :
    ∀ x, g (g x) = x := by
  rcases part_half hx hh hg with rfl|⟨u,hu,rfl⟩
  · exact fun _ => rfl
  · exact half_sq hu

private lemma commute_pt {X : Points n} {g f : E → E}
    (hx : FullRank X) (hh : ¬hasHigh X)
    (hg : g ∈ properPart X) (hf : f ∈ properPart X) (x : E) : g (f x) = f (g x) := by
  have ee := part_sq hx hh (part_comp hg hf) (f (g x))
  change g (f (g (f (f (g x))))) = _ at ee
  rw [part_sq hx hh hf,part_sq hx hh hg] at ee
  exact ee

private lemma half_axis {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : ∀ x, halfTurn u (halfTurn v x) = halfTurn v (halfTurn u x)) :
    halfTurn u = halfTurn v ∨ ⟪u,v⟫ = 0 := by
  by_cases hz : ⟪u,v⟫ = 0
  · exact Or.inr hz
  left
  have hself : halfTurn v v = v := by
    simp [halfTurn,real_inner_self_eq_norm_sq,hv,two_smul]
  have eq := hc v
  rw [hself] at eq
  have hz' : (2*⟪halfTurn u v,v⟫) • v = (2:ℝ) • halfTurn u v := by
    have tmp := congrArg (fun x : E => x + halfTurn u v) eq.symm
    change (((2*⟪halfTurn u v,v⟫) • v) - halfTurn u v) + halfTurn u v = _ at tmp
    rw [sub_add_cancel,← two_smul ℝ] at tmp
    exact tmp
  let k := ⟪halfTurn u v,v⟫
  let j := ⟪v,u⟫
  have nz : j ≠ 0 := by dsimp [j]; rwa [real_inner_comm]
  have hk : k • v = halfTurn u v := by
    have tmp := congrArg (fun x : E => (1/2:ℝ) • x) hz'
    change (1/2:ℝ) • ((2*k) • v) = (1/2:ℝ) • ((2:ℝ) • halfTurn u v) at tmp
    rw [smul_smul,smul_smul] at tmp
    rw [show (1/2:ℝ)*(2*k)=k by ring,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at tmp
    exact tmp
  let c := (k+1)/(2*j)
  have rel : u = c • v := by
    have r : (2*j) • u = (k+1) • v := by
      change k • v = (2*j) • u-v at hk
      rw [eq_sub_iff_add_eq] at hk
      calc (2*j) • u = k • v + v := hk.symm
           _ = (k+1) • v := by rw [add_smul,one_smul]
    have tmp := congrArg (fun x : E => (2*j)⁻¹ • x) r
    change (2*j)⁻¹ • ((2*j) • u) = (2*j)⁻¹ • ((k+1) • v) at tmp
    rw [smul_smul,smul_smul,inv_mul_cancel₀ (show 2*j ≠ 0 from mul_ne_zero (by norm_num) nz),
       one_smul,mul_comm ((2*j)⁻¹),← div_eq_mul_inv] at tmp
    exact tmp
  have ha : |c| = 1 := by
    have hn := congrArg norm rel
    rwa [hu,norm_smul,hv,mul_one,Real.norm_eq_abs,eq_comm] at hn
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp ha with hp|hm
  · have he : u = v := by
      change u = c • v at rel
      simpa [hp] using rel
    rw [he]
  · have he : u = -v := by
      change u = c • v at rel
      simpa [hm] using rel
    rw [he]
    funext x
    simp [halfTurn,inner_neg_right,smul_neg,neg_smul]
private lemma frame {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (hz : ⟪u,v⟫=0) :
    ∃ P : O, P u = e 2 ∧ P v = e 0 := by
  let t : Set (Fin 3) := {0,2}
  let f : Fin 3 → E := fun i => if i = 0 then v else u
  have he : Orthonormal ℝ (t.domRestrict f) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have wi : i.val = 0 ∨ i.val = 2 := by simpa only [t,Set.mem_insert_iff,Set.mem_singleton_iff] using i.property
    have wj : j.val = 0 ∨ j.val = 2 := by simpa only [t,Set.mem_insert_iff,Set.mem_singleton_iff] using j.property
    have h' : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans hz
    rcases i with ⟨i,hi⟩; rcases j with ⟨j,hj⟩
    rcases wi with rfl|rfl <;> rcases wj with rfl|rfl <;>
      simp [Set.domRestrict,f,hz,h',real_inner_self_eq_norm_sq,hu,hv]
  obtain ⟨b,hb⟩ := he.exists_orthonormalBasis_extension_of_card_eq
    (show finrank ℝ E = Fintype.card (Fin 3) from finrank_euclideanSpace_fin)
  have h2 : b 2 = u := by simpa [f] using hb 2 (by simp [t])
  have h0 : b 0 = v := by simpa [f] using hb 0 (by simp [t])
  exact ⟨b.repr,by simpa [← h2,EuclideanSpace.basisFun_apply] using b.repr_self 2,
    by simpa [← h0,EuclideanSpace.basisFun_apply] using b.repr_self 0⟩

private lemma half_sub {X : Points n} (P : O) {u : E} (h : halfTurn u ∈ properPart X) :
    halfTurn (P u) ∈ properPart (move P X) := by
  obtain ⟨Q,hQ,hc,hp⟩ := (part_alt _).mp h
  have hQ' : Preserves X Q := hc.symm ▸ hp
  have hg : (conj P Q : E → E) = halfTurn (P u) := by
    funext x
    change P (Q (P.symm x)) = _
    rw [congrFun hc,half_map,P.apply_symm_apply]
  exact (part_alt _).mpr ⟨conj P Q,(conj_det _ _).trans hQ,hg,hg ▸ (move_pres P Q X).mpr hQ'⟩

private lemma part_move_back {X : Points n} (P : O) {g : E → E}
    (hg : g ∈ properPart (move P X)) :
    ∃ b ∈ properPart X, ∀ x, g (P x) = P (b x) := by
  obtain ⟨Q,hQ,rfl,hp⟩ := (part_alt _).mp hg
  let A := conj P.symm Q
  have hp' : Preserves (move P X) Q := hp
  have he : move P.symm (move P X) = X := by funext j; simp [move]
  have hm := (move_pres P.symm Q (move P X)).mpr hp'
  rw [he] at hm
  exact ⟨A,(part_alt _).mpr ⟨A,(conj_det _ _).trans hQ,rfl,hm⟩,
    fun x => by simp [A,conj]⟩

private lemma std_half (i : Fin 3) (x : E) :
    halfTurn (e i) x = xyz (if i = 0 then x 0 else -x 0)
      (if i = 1 then x 1 else -x 1) (if i = 2 then x 2 else -x 2) := by
  symm
  apply (xyz_eq _ _ _ _).mpr
  fin_cases i <;> norm_num [halfTurn,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,ip,ecoord] <;> ring

private lemma std_C2 : C2 = {id,halfTurn (e 2)} := by
  ext g
  unfold C2
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · have h : (0 : Fin 2).val = 0 := rfl
      simp [h,rot_zero]
    · have h : (1 : Fin 2).val = 1 := rfl
      have e' : turn ((1 : Fin 2).val * π) 1 1 = halfTurn (e 2) := by simpa [h] using half_pi.symm
      exact Set.mem_insert_of_mem _ (e' ▸ Set.mem_singleton _)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact ⟨0,by simpa using rot_zero.symm⟩
    · exact ⟨1,by simpa using half_pi⟩

private lemma std_x : turn 0 (-1) (-1) = halfTurn (e 0) := by
  funext x; rw [std_half]; simp [turn]
private lemma std_y : turn π (-1) (-1) = halfTurn (e 1) := by
  funext x; rw [std_half]; simp [turn]
private lemma std_mul : halfTurn (e 0) ∘ halfTurn (e 2) = halfTurn (e 1) := by
  funext x
  simp only [Function.comp_apply,std_half,ite_true,show (0:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide,if_false,xyz0,xyz1,xyz2,neg_neg]

private lemma std_D2 : D2 = {id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)} := by
  ext g
  unfold D2
  constructor
  · rintro ⟨j,s,hs,rfl⟩
    rcases hs with rfl|rfl <;> fin_cases j
    · have h : turn ((0 : Fin 2).val * π) 1 1 = id := by simpa using rot_zero
      change turn ((0 : Fin 2).val * π) 1 1 ∈ {id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)}
      simpa only [h] using (by simp : id ∈ ({id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)} : Set (E → E)))
    · have h : turn ((1 : Fin 2).val * π) 1 1 = halfTurn (e 2) := by simpa using half_pi.symm
      change turn ((1 : Fin 2).val * π) 1 1 ∈ {id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)}
      simpa only [h] using (by simp : halfTurn (e 2) ∈ ({id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)} : Set (E → E)))
    · have h : turn ((0 : Fin 2).val * π) (-1) (-1) = halfTurn (e 0) := by simpa using std_x
      change turn ((0 : Fin 2).val * π) (-1) (-1) ∈ {id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)}
      simpa only [h] using (by simp : halfTurn (e 0) ∈ ({id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)} : Set (E → E)))
    · have h : turn ((1 : Fin 2).val * π) (-1) (-1) = halfTurn (e 1) := by simpa using std_y
      change turn ((1 : Fin 2).val * π) (-1) (-1) ∈ {id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)}
      simpa only [h] using (by simp : halfTurn (e 1) ∈ ({id,halfTurn (e 0),halfTurn (e 1),halfTurn (e 2)} : Set (E → E)))
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,1,Or.inl rfl,by simpa using rot_zero.symm⟩
    · exact ⟨0,-1,Or.inr rfl,by simpa using std_x.symm⟩
    · exact ⟨1,-1,Or.inr rfl,by simpa using std_y.symm⟩
    · exact ⟨1,1,Or.inl rfl,by simpa using half_pi⟩

private lemma three_axes {X : Points n} (hx : FullRank X) (hh : ¬hasHigh X)
    (hu : halfTurn (e 2) ∈ properPart X) (hv : halfTurn (e 0) ∈ properPart X) :
    properPart X = D2 := by
  rw [std_D2]
  apply Set.Subset.antisymm
  · intro g hg
    rcases part_half hx hh hg with rfl|⟨a,ha,rfl⟩
    · simp
    have hU : ‖e 2‖ = 1 := B.orthonormal.norm_eq_one 2
    have hV : ‖e 0‖ = 1 := B.orthonormal.norm_eq_one 0
    rcases half_axis ha hU (commute_pt hx hh hg hu) with h|h₂
    · rw [h]; simp
    rcases half_axis ha hV (commute_pt hx hh hg hv) with h|h₀
    · rw [h]; simp
    rw [EuclideanSpace.inner_basisFun_real] at h₂ h₀
    have he : a = a 1 • e 1 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [PiLp.smul_apply,ecoord,h₂,h₀]
    have hab : |a 1| = 1 := by
      have H := congrArg norm he
      have H' : ‖e 1‖ = 1 := B.orthonormal.norm_eq_one 1
      simpa [ha,H',norm_smul,Real.norm_eq_abs] using H.symm
    rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp hab with h|h
    · have : a = e 1 := by simpa [h] using he
      rw [this]; simp
    · have : a = -e 1 := by simpa [h] using he
      have eq : halfTurn a = halfTurn (e 1) := by
        rw [this]; funext x; simp [halfTurn,inner_neg_right,smul_neg,neg_smul]
      rw [eq]; simp
  · intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact part_id _
    · exact hv
    · rw [← std_mul]; exact part_comp hv hu
    · exact hu

private lemma proper_classes {X : Points n} (hx : FullRank X) (hh : ¬hasHigh X) :
    properType X C1 ∨ properType X C2 ∨ properType X D2 := by
  classical
  by_cases h : ∃ u, ‖u‖ = 1 ∧ halfTurn u ∈ properPart X
  · obtain ⟨u,hu,hgu⟩ := h
    by_cases hnext : ∃ v, ‖v‖ = 1 ∧ halfTurn v ∈ properPart X ∧ halfTurn v ≠ halfTurn u
    · obtain ⟨v,hv,hgv,hne⟩ := hnext
      have hz := (half_axis hv hu (commute_pt hx hh hgv hgu)).resolve_left hne
      obtain ⟨P,hP,hP'⟩ := frame hu hv ((real_inner_comm _ _).trans hz)
      refine Or.inr (Or.inr ⟨P,?_⟩)
      apply three_axes (full_move hx P) (fun h => hh (high_move X P h))
      · simpa [hP] using half_sub P hgu
      · simpa [hP'] using half_sub P hgv
    · obtain ⟨P,hP⟩ := axis_basis hu
      refine Or.inr (Or.inl ⟨P,?_⟩)
      rw [std_C2]
      apply Set.Subset.antisymm
      · intro g hg
        obtain ⟨b,hb,eq⟩ := part_move_back P hg
        rcases part_half hx hh hb with h|⟨v,hv,h⟩
        · have : g = id := by
            funext y
            obtain ⟨x,rfl⟩ := P.surjective y
            simp [eq,h]
          simp [this]
        · have he : halfTurn v = halfTurn u := by
            by_contra hn
            exact hnext ⟨v,hv,h ▸ hb,hn⟩
          have : g = halfTurn (e 2) := by
            funext y
            obtain ⟨x,rfl⟩ := P.surjective y
            rw [eq,h,he,half_map,hP]
          simp [this]
      · intro g hg
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
        rcases hg with rfl|rfl
        · exact part_id _
        · change halfTurn (e 2) ∈ properPart (move P X)
          simpa [hP] using half_sub P hgu
  · left
    refine ⟨LinearIsometryEquiv.refl ℝ E,?_⟩
    change properPart X = {id}
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hg
      rcases part_half hx hh hg with e|⟨u,hu,e⟩
      · exact e
      · exact (h ⟨u,hu,e ▸ hg⟩).elim
    · rintro rfl
      exact part_id _

end
end Sphere.Proofs.M461Work

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM461 (hM411 : M411) : M461 := by
  intro n hn X hX
  have hr := (hM411 n hn X hX).1
  exact ⟨M461Work.finite_full hr,M461Work.proper_classes hr⟩

end Sphere.Proofs
