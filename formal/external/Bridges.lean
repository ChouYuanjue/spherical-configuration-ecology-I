import SphereTasks.Part6B
import SphereTasks.Part5C
import SphereAudit
import SphereFinite
import Mathlib.Tactic.FinCases

noncomputable section
open Real
open scoped BigOperators RealInnerProductSpace
namespace Sphere.External
open Sphere.Tasks

/- Mathematical input expected from the seven-point project. The declarations
are local definitions: no external axiom is added by importing this file. -/
def unitInjective {n : ℕ} (X : Points n) := (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

def sourceBipyramid : Points 7 := fun i =>
  let cyl := fun r a z : ℝ => xyz (r * cos a) (r * sin a) z
  if i.val < 5 then cyl 1 (2 * π * (i.val : ℝ) / 5) 0
  else if i.val = 5 then cyl 0 0 1 else cyl 0 0 (-1)

def coulomb (X : Points 7) := ∑ i : Fin 7, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹

def SevenInput : Prop :=
  unitInjective sourceBipyramid ∧
  (∀ X : Points 7, unitInjective X → coulomb sourceBipyramid ≤ coulomb X) ∧
  (∀ X : Points 7, unitInjective X → coulomb X = coulomb sourceBipyramid →
    ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7), ∀ i, X i = Q (sourceBipyramid (σ i)))

private theorem source_order (i : Fin 7) :
    sourceBipyramid i = bipyramid (i + 2) := by
  fin_cases i <;> simp [sourceBipyramid, bipyramid, polar] <;>
    congr 2 <;> ring

theorem coulomb_eq (X : Points 7) (hx : Configuration X) :
    Energy (dot (rieszFamily 1)) X = coulomb X := by
  rw [← chord_energy_eq X hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
  have hd : 0 < ‖X i - X j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne (Finset.mem_Ioi.mp hj).ne))
  change exp ((-1 / 2) * log (2 - 2 * (1 - ‖X i - X j‖ ^ 2 / 2))) = _
  rw [show 2 - 2 * (1 - ‖X i - X j‖ ^ 2 / 2) = ‖X i - X j‖ ^ 2 by ring, log_pow]
  rw [show (-1 / 2 : ℝ) * (↑(2 : ℕ) * log ‖X i - X j‖) = -log ‖X i - X j‖ by push_cast; ring,
    exp_neg, exp_log hd]

theorem seven_global (inp : SevenInput) : M608 := by
  obtain ⟨hp, hm, hu⟩ := inp
  have hp' : Configuration sourceBipyramid := ⟨hp.2,hp.1⟩
  let σ := Equiv.addRight (2 : Fin 7)
  have hr : shape sourceBipyramid = shape bipyramid :=
    (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E, σ, source_order⟩
  have hp'' (i : Fin 7) : bipyramid i = sourceBipyramid (σ.symm i) := by
    rw [source_order]
    change bipyramid i = bipyramid (σ (σ.symm i))
    rw [σ.apply_symm_apply]
  have hb : Configuration bipyramid := by
    refine ⟨fun i j h => ?_, fun i => by rw [hp'']; exact hp.1 _⟩
    rw [hp'',hp''] at h
    exact σ.symm.injective (hp.2 h)
  have he : Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid := by
    rw [← coulomb_eq sourceBipyramid hp']
    exact energy_eq_of_shape_eq (dot (rieszFamily 1))
      (fun x y => by unfold dot; rw [real_inner_comm])
      (fun Q x y => by unfold dot; rw [Q.inner_map_map]) hr.symm
  refine ⟨⟨hb, fun X hx => ?_⟩, fun X hx => ?_⟩
  · rw [he, coulomb_eq X hx]
    exact hm X ⟨hx.2,hx.1⟩
  · have hl := hx.2 _ hb
    rw [he, coulomb_eq X hx.1] at hl
    have hc : unitInjective X := ⟨hx.1.2,hx.1.1⟩
    exact ((shape_eq_iff _ _).mpr (hu X hc (le_antisymm hl (hm X hc)))).trans hr

/-- An equality configuration has a pair of antipodes, in either label order. -/
theorem has_antipodes (X : Points 7) (hx : Configuration X)
    (hr : shape X = shape bipyramid) : (-1 : ℝ) ∈ InnerValues X := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp hr
  let i := σ.symm 0
  let j := σ.symm 1
  have hij : i ≠ j := σ.symm.injective.ne (by decide)
  have hp : bipyramid 1 = -bipyramid 0 := by
    simp [bipyramid, xyz]
    ext k
    fin_cases k <;> simp
  have hneg : X j = -X i := by
    rw [h i,h j]
    simp only [i,j,σ.apply_symm_apply,hp,map_neg]
  have hdot : ⟪X i,X j⟫ = -1 := by
    rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, hx.2]
    norm_num
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i,j,hlt,hdot.symm⟩
  · exact ⟨j,i,hgt,by rw [real_inner_comm,hdot]⟩

theorem seven_tasks (inp : SevenInput) : M636 ∧ M637 ∧ M638 := by
  have h := seven_global inp
  let e := Energy (dot (rieszFamily 1)) (n := 7)
  have rigid (X : Points 7) (hx : Configuration X) (he : e X = e bipyramid) :
      shape X = shape bipyramid :=
    h.2 _ ⟨hx,fun Y hy => he.le.trans (h.1.2 Y hy)⟩
  have strict (X : Points 7) (hx : Configuration X) (lo : ℝ) (ht : -1 < lo)
      (hb : ∀ t ∈ InnerValues X, lo ≤ t) : e bipyramid < e X := by
    refine lt_of_le_of_ne (h.1.2 X hx) fun he => ?_
    exact ht.not_ge (hb _ (has_antipodes X hx (rigid X hx he.symm)))
  exact ⟨fun X hx hb => strict X hx (-9/10) (by norm_num) hb,
    fun X hx hb _ => strict X hx (-99/100) (by norm_num) hb,
    h.1.1, fun X hx _ => ⟨h.1.2 X hx,rigid X hx⟩⟩

#print axioms seven_tasks
/- Nonnegative-exponent input. This uses the unscaled kernel of
ThomsonCompact.Statement.E, not the separate showcase's scaled energy. -/
def square (a : ℝ) : Points 8 :=
  let r := √(1-a)
  let h := √a
  let d := r / √2
  ![xyz r 0 h, xyz 0 r h, xyz (-r) 0 h, xyz 0 (-r) h,
    xyz d d (-h), xyz (-d) d (-h), xyz (-d) (-d) (-h), xyz d (-d) (-h)]

def externalE (s : ℝ) (Y : Points 8) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

def EightInput : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ a ∈ Set.Ioo (0 : ℝ) 1,
    unitInjective (square a) ∧ ∀ Y : Points 8, unitInjective Y →
      externalE s (square a) ≤ externalE s Y ∧
      (externalE s Y = externalE s (square a) →
        ∃ Q : O, ∃ σ : Equiv.Perm (Fin 8), ∀ i, Y i = Q (square a (σ i)))

theorem square_eq {a : ℝ} (ha : 0 ≤ a) : square a = antiprism a := by
  have hc : cos (3 * (π / 2)) = 0 := by
    rw [show 3 * (π / 2) = π + π / 2 by ring, cos_add]
    simp
  have hs : sin (3 * (π / 2)) = -1 := by
    rw [show 3 * (π / 2) = π + π / 2 by ring, sin_add]
    simp
  have hd : (√(2 : ℝ))⁻¹ = √2 / 2 := by
    have hpos : 0 < √(2 : ℝ) := by positivity
    apply (inv_eq_iff_eq_inv.mpr ?_)
    rw [inv_div]
    exact (eq_div_iff hpos.ne').mpr (by rw [← sq, sq_sqrt (by norm_num)])
  funext i
  fin_cases i <;> norm_num [square, antiprism, polar, neg_sq, sq_sqrt ha,
    cos_add, sin_add, cos_pi_div_four, sin_pi_div_four, hc, hs,
    show 2 * (π / 2) = π by ring]
  all_goals simp only [div_eq_mul_inv,hd]

def scale (p : ℝ) := if p = 0 then 2 else 2 ^ p / p
def offset (p : ℝ) := if p = 0 then log 2 else -(1/p)

theorem per_edge {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < d) :
    rieszNormal p (1 - d^2/2) =
    scale p * (if 2*p = 0 then -log d else d ^ (-(2*p))) + offset p := by
  unfold rieszNormal
  rw [show 1 - (1 - d^2 / 2) = d^2 / 2 by ring]
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [scale, offset, mul_zero, ite_true]
    rw [log_div (by positivity) (by norm_num), log_pow]
    push_cast
    ring
  · have hp' : 2*p ≠ 0 := by positivity
    simp only [scale, offset, ite_eq_right h.ne', ite_eq_right hp']
    rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul, show -(2*p) = 2 * (-p) by ring, rpow_mul hd.le,
      rpow_two]
    ring

theorem external_eq {p : ℝ} (hp : 0 ≤ p) (Y : Points 8) (hy : Configuration Y) :
    Energy (dot (rieszNormal p)) Y =
      scale p * externalE (2*p) Y + (∑ i : Fin 8, ∑ j : Fin 8 with i < j, offset p) := by
  rw [← chord_energy_eq Y hy]
  unfold Energy externalE
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact per_edge hp (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne (Finset.mem_filter.mp hj).2.ne)))

theorem eight_global (inp : EightInput) {p : ℝ} (hp : 0 ≤ p) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, UniqueMin (rieszNormal p) (antiprism a) := by
  obtain ⟨a,ha,hx,hm⟩ := inp (2*p) (by positivity)
  rw [square_eq ha.1.le] at hx hm
  have hcfg : Configuration (antiprism a) := ⟨hx.2,hx.1⟩
  have hc : 0 < scale p := by
    rcases hp.eq_or_lt with h | h
    · subst p
      norm_num [scale]
    · rw [scale, ite_eq_right h.ne']
      exact div_pos (rpow_pos_of_pos (by norm_num) _) h
  refine ⟨a,ha,⟨hcfg,fun Y hy => ?_⟩,fun Y hy => ?_⟩
  · rw [external_eq hp _ hcfg,external_eq hp _ hy]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hm Y ⟨hy.2,hy.1⟩).1 hc.le) _
  · obtain ⟨hle,hr⟩ := hm Y ⟨hy.1.2,hy.1.1⟩
    have hge := hy.2 _ hcfg
    rw [external_eq hp _ hy.1, external_eq hp _ hcfg, add_le_add_iff_right,
        mul_le_mul_iff_right₀ hc] at hge
    exact (shape_eq_iff _ _).mpr (hr (le_antisymm hge hle))

/-- The family optimum is already a global optimum. There is no need to
identify the height by solving the external stationarity equation. -/
theorem eight_best (inp : EightInput) {p h : ℝ} (hp : 0 ≤ p) (hh : bestRieszHeight p h) :
    UniqueMin (rieszNormal p) (antiprism h) := by
  obtain ⟨a, ha, hm⟩ := eight_global inp hp
  have hmin : Minimum (dot (rieszNormal p)) (antiprism h) :=
    ⟨hh.2.1,fun X hx => (hh.2.2 a ha).trans (hm.1.2 _ hx)⟩
  exact ⟨hmin,fun X hx => (hm.2 X hx).trans (hm.2 _ hmin).symm⟩

theorem eight_tasks (inp : EightInput) : M593 ∧ M594 ∧ M595 := by
  have allCases (p h : ℝ) (hp : 0 ≤ p) (hh : bestRieszHeight p h)
      (X : Points 8) (hx : Configuration X) :
      Energy (dot (rieszNormal p)) (antiprism h) ≤ Energy (dot (rieszNormal p)) X ∧
      (Energy (dot (rieszNormal p)) (antiprism h) = Energy (dot (rieszNormal p)) X →
        shape X = shape (antiprism h)) := by
    have hmin := eight_best inp hp hh
    refine ⟨hmin.1.2 _ hx,fun he => hmin.2 X ⟨hx,fun Y hy => ?_⟩⟩
    exact he.ge.trans (hmin.1.2 Y hy)
  exact ⟨fun h hh => allCases 0 h le_rfl hh,
    fun p h hp hh X hx => (allCases p h hp.le hh X hx).1,
    fun p h hp hh X hx => (allCases p h hp.le hh X hx).2⟩

#print axioms eight_tasks
end Sphere.External
