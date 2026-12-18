import SphereTasks.Part6
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Module
import SphereWork.M858.CircleAngles

/-! Horizontal coordinates and the Householder frame adapt M440 PR #808
by qq290637843, CC BY-NC 4.0. The final cap is non-strict here. -/
noncomputable section
namespace Sphere.Proofs.M858Work.Cap
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

def north : E := xyz 0 0 1

lemma coord_inner (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero, RCLike.inner_apply, conj_trivial]
  change y 0*x 0 + (y 1*x 1 + y 2*x 2) = _
  ring

lemma unit_inner_bounds {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    -1 ≤ ⟪x,y⟫ ∧ ⟪x,y⟫≤1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx,hy,one_mul] at h
  exact abs_le.mp h

lemma inner_north (x : E) : ⟪x,north⟫ = x 2 := by
  rw [coord_inner]
  change x 0 * (0:ℝ) + x 1 * 0 + x 2 * 1 = x 2
  ring

lemma norm_north : ‖north‖ = 1 := by
  have hs : ‖north‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_north]; rfl
  nlinarith [norm_nonneg north]

lemma align_axis (u : E) (hu : ‖u‖ = 1) :
    ∃ H : E → E,
      (∀ x y, ⟪H x,H y⟫ = ⟪x,y⟫) ∧ H u = north ∧
      (∀ (x y : E) (t : ℝ), H (x - t • y) = H x - t • H y) := by
  by_cases h : u = north
  · exact ⟨id,fun _ _ => rfl,h,fun _ _ _ => rfl⟩
  let v := u - north
  let β := 2 / ⟪v,v⟫
  let H (x : E) := x - (β * ⟪x,v⟫) • v
  have hv : v ≠ 0 := sub_ne_zero.mpr h
  have hvn : ⟪v,v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have hb : β * ⟪v,v⟫ = 2 := div_mul_cancel₀ _ hvn
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x y
    simp only [H, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm y v]
    calc
      _ = ⟪x,y⟫ + β * ⟪x,v⟫ * ⟪y,v⟫ * (β * ⟪v,v⟫ - 2) := by ring
      _ = _ := by rw [hb]; ring
  · have hu' : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
    have hn' : ⟪north,north⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq,norm_north]; norm_num
    have he : ⟪v,v⟫ = 2*⟪u,v⟫ := by
      dsimp [v]
      simp only [inner_sub_left,inner_sub_right,hu',hn']
      rw [real_inner_comm north u]
      ring
    have h1 : β * ⟪u,v⟫ = 1 := by rw [he, mul_comm (2 : ℝ), ← mul_assoc] at hb; linarith
    rw [show H u = u - (β * ⟪u,v⟫) • v by rfl, h1, one_smul]
    exact sub_sub_cancel _ _
  · intro x y t
    simp only [H, inner_sub_left, real_inner_smul_left, mul_sub, sub_smul, mul_left_comm]
    module

def horizontal (x : E) : ℂ := ⟨x 0,x 1⟩
lemma horizontal_norm {x : E} {z : ℝ} (hx : ‖x‖^2 = 1) (hz : x 2 = z) :
    ‖horizontal x‖ = Real.sqrt (1-z^2) := by
  have hs : ‖horizontal x‖^2 = 1-z^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [← real_inner_self_eq_norm_sq, coord_inner, hz] at hx
    change x 0*x 0 + x 1*x 1 = _
    nlinarith
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]


lemma unit_rescale (x : E) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma short_contact : sevenCut < Real.cos (2*Real.pi/5) := by
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_lt_four
  have hp : (0:ℝ) < Real.pi / 10 := by positivity
  have hx0 : Real.pi / 10 ≤ (2/5:ℝ) := by linarith
  have hc : (Real.pi/10)^3 ≤ (2/5:ℝ)^3 := pow_le_pow_left₀ hp.le hx0 3
  have hs := Real.sin_gt_sub_cube hp
  have he : Real.cos (2*Real.pi/5) = Real.sin (Real.pi/10) := by
    rw [← Real.sin_pi_div_two_sub]
    congr 1
    ring
  rw [he]
  unfold sevenCut
  norm_num at hc ⊢
  linarith only [hpi1,hc,hs]

lemma cos_gap_bound (m : ℕ) (hm : 5 ≤ m) :
    sevenCut < Real.cos (2*Real.pi/(m:ℝ)) := by
  have hmR : (5:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := Real.pi_pos
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith
  have ha : 2*Real.pi/(m:ℝ) ≤ 2*Real.pi/5 := by gcongr
  have hc : Real.cos (2*Real.pi/5) ≤ Real.cos (2*Real.pi/(m:ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ha
  exact short_contact.trans_le hc

lemma maxLe_ne {n : ℕ} {X : Points n} {s : ℝ} (h : MaxLe X s)
    (i j : Fin n) (hne : i ≠ j) : ⟪X i,X j⟫ ≤ s := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact h i j hij
  · simpa only [real_inner_comm (X i) (X j)] using h j i hji

lemma horizontal_of_plane_unit (H : E → E) (u x : E)
    (hH : ∀ p q, ⟪H p,H q⟫ = ⟪p,q⟫) (hHu : H u = north)
    (hx : ‖x‖ = 1) (hp : ⟪x,u⟫ = 0) :
    H x 2 = 0 ∧ ‖horizontal (H x)‖ = 1 := by
  have hz : H x 2 = 0 := by rw [← inner_north, ← hHu, hH, hp]
  have hn : ‖H x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,hH,real_inner_self_eq_norm_sq,hx,one_pow]
  exact ⟨hz,by simpa using horizontal_norm hn hz⟩

/-- Five distinct labels with unit vectors in one plane cannot meet the cap. -/
lemma plane_five (X : Points 5) (u : E) (hu : ‖u‖ = 1)
    (hX : UnitPoints X) (hperp : ∀ i, ⟪X i,u⟫ = 0) :
    ¬MaxLe X sevenCut := by
  classical
  intro hx
  obtain ⟨H,hH,hHu,_⟩ := align_axis u hu
  let Z (i : Fin 5) := horizontal (H (X i))
  have horiz (i : Fin 5) : H (X i) 2 = 0 ∧ ‖Z i‖ = 1 :=
    horizontal_of_plane_unit H u (X i) hH hHu (hX i) (hperp i)
  obtain ⟨σ,g,hg,hgs,he⟩ := cyclic_gaps (n := 4) (fun i => (Z i).arg)
    (fun _ => (Complex.neg_pi_lt_arg _).le) (fun _ => Complex.arg_le_pi _)
  have hs : ∃ i : Fin 5, g i ≤ 2/5 := by
    by_contra! hn
    have ht : (∑ _ : Fin 5, (2/5:ℝ)) < ∑ i, g i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn i)
    have hs5 : (∑ _ : Fin 5, (2/5:ℝ)) = 2 := by norm_num [Finset.sum_const,nsmul_eq_mul]
    rw [hs5,hgs] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨i,hi⟩ := hs
  let j := finRotate 5 i
  have hne : i ≠ j := by
    intro hn
    have hn' : finRotate 5 i = i := hn.symm
    rw [finRotate_apply] at hn'
    have hz := congrArg Fin.val hn'
    rw [Fin.val_add] at hz
    simp at hz
    omega
  have eij : ⟪X (σ i),X (σ j)⟫ = Real.cos (Real.pi*g i) := by
    rw [← hH,coord_inner,(horiz (σ i)).1,(horiz (σ j)).1,mul_zero,add_zero]
    change (Z (σ i)).re*(Z (σ j)).re + (Z (σ i)).im*(Z (σ j)).im = _
    rw [complex_dot,(horiz (σ i)).2,(horiz (σ j)).2,one_mul,one_mul,he i]
  have hcos : Real.cos (2*Real.pi/5) ≤ Real.cos (Real.pi*g i) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hg i)) (by linarith [Real.pi_pos])
    linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  have less := maxLe_ne hx (σ i) (σ j) (fun h => hne (σ.injective h))
  rw [eij] at less
  exact (not_le_of_gt (short_contact.trans_le hcos)) less

lemma no_five_latitude (D : Points 5) (hD : Configuration D) (hb : MaxLe D sevenCut)
    (t : ℝ) (ht : ∀ i, D i 2 = t) : False := by
  let r := Real.sqrt (1-t^2)
  have hs (i : Fin 5) : D i 0 ^ 2 + D i 1 ^ 2 = 1-t^2 := by
    have hi : ⟪D i,D i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hD.2,one_pow]
    rw [coord_inner,ht i] at hi
    nlinarith only [hi]
  have hn : 0 ≤ 1-t^2 := by rw [← hs 0]; positivity
  have hr2 : r^2 = 1-t^2 := Real.sq_sqrt hn
  have hr : 0 < r := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _) _
    intro hz
    change 0 = r at hz
    have hzero (i : Fin 5) : D i 0 = 0 ∧ D i 1 = 0 := by
      have hh := hs i
      rw [← hr2,← hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
      constructor <;> nlinarith [sq_nonneg (D i 0),sq_nonneg (D i 1)]
    have he : D 0 = D 1 := by
      ext i
      fin_cases i
      · exact (hzero 0).1.trans (hzero 1).1.symm
      · exact (hzero 0).2.trans (hzero 1).2.symm
      · exact (ht 0).trans (ht 1).symm
    exact (by decide : (0:Fin 5) ≠ 1) (hD.1 he)
  let P (i : Fin 5) : E := xyz (D i 0/r) (D i 1/r) 0
  have hxy (i : Fin 5) : D i 0 ^ 2 + D i 1 ^ 2 = r^2 := (hs i).trans hr2.symm
  have hP (i : Fin 5) : ‖P i‖ = 1 := by
    have hh : ‖P i‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,coord_inner]
      change D i 0/r*(D i 0/r)+D i 1/r*(D i 1/r)+0*0=1
      field_simp [hr.ne']
      nlinarith only [hxy i]
    nlinarith [norm_nonneg (P i)]
  have hrel (i j : Fin 5) : ⟪D i,D j⟫ = r^2*⟪P i,P j⟫+t^2 := by
    rw [coord_inner,coord_inner,ht,ht]
    change D i 0*D j 0+D i 1*D j 1+t*t =
      r^2*(D i 0/r*(D j 0/r)+D i 1/r*(D j 1/r)+0*0)+t^2
    field_simp [hr.ne']
    ring
  have hPC : MaxLe P sevenCut := by
    intro i j hi
    have h := hb i j hi
    have hpi : ⟪P i,P j⟫ ≤ 1 := (unit_inner_bounds (hP i) (hP j)).2
    have hd : ⟪P i,P j⟫ ≤ ⟪D i,D j⟫ := by
      rw [hrel,hr2]
      nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hpi)]
    exact hd.trans h
  have hperp (i : Fin 5) : ⟪P i,north⟫ = 0 := by rw [inner_north]; rfl
  exact plane_five P north norm_north hP hperp hPC


/-- Five points of the required cap cannot lie in a common affine plane. -/
lemma no_five_affine_plane (D : Points 5) (hD : Configuration D) (hcap : MaxLe D sevenCut)
    (u : E) (hu : u≠0) (e : ℝ) (h : ∀ i, ⟪D i,u⟫ = e) : False := by
  let v : E := ‖u‖⁻¹ • u
  obtain ⟨H,hH,hHv,hlin⟩ := align_axis v (unit_rescale u hu)
  have hHin : Function.Injective H := by
    intro x y hh
    have hz : H (x-y)=0 := by
      simpa only [one_smul,hh,sub_self] using hlin x y 1
    have hn : ‖x-y‖^2=0 := by
      rw [← real_inner_self_eq_norm_sq,← hH,hz]
      simp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))
  let Y : Points 5 := H ∘ D
  have hY : Configuration Y := by
    refine ⟨hHin.comp hD.1,fun i => ?_⟩
    have hn : ‖Y i‖^2 = 1 := by
      change ‖H (D i)‖^2=1
      rw [← real_inner_self_eq_norm_sq,hH,real_inner_self_eq_norm_sq,hD.2 i,one_pow]
    nlinarith [norm_nonneg (Y i)]
  have hcap' : MaxLe Y sevenCut := by
    intro i j hij
    change ⟪H (D i),H (D j)⟫≤_
    rw [hH]
    exact hcap _ _ hij
  have ht (i : Fin 5) : Y i 2 = ‖u‖⁻¹ * e := by
    change H (D i) 2 = _
    rw [← inner_north,← hHv,hH]
    change ⟪D i,(‖u‖⁻¹:ℝ) • u⟫ = _
    rw [real_inner_smul_right,h]
  exact no_five_latitude Y hY hcap' _ ht

end Sphere.Proofs.M858Work.Cap
