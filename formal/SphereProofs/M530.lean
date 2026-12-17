import SphereTasks.Part5
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace BigOperators Topology

set_option maxHeartbeats 800000

namespace M530Work

-- The code isolation and coordinates are adapted from SphereProofs/M517.lean
-- (revision 780a844, CC BY-NC 4.0).
private def codePoly (m : ℝ) : ℝ := 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1

private lemma codeRoot_exists : ∃ m : ℝ, isCodeRoot m := by
  let a : ℝ := 0.21013831273060308
  let b : ℝ := 0.21013831273060309
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have hfa : -codePoly a < 0 := by dsimp [codePoly, a]; norm_num
  have hfb : 0 < -codePoly b := by dsimp [codePoly, b]; norm_num
  have hcont : Continuous (fun m : ℝ => -codePoly m) := by
    dsimp [codePoly]
    fun_prop
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    intermediate_value_Icc hab hcont.continuousOn ⟨hfa.le, hfb.le⟩
  have hpoly : codePoly m = 0 := by linarith
  have hne_a : m ≠ a := by
    intro heq
    rw [heq] at hpoly
    dsimp [codePoly, a] at hpoly
    norm_num at hpoly
  have hne_b : m ≠ b := by
    intro heq
    rw [heq] at hpoly
    dsimp [codePoly, b] at hpoly
    norm_num at hpoly
  exact ⟨m, lt_of_le_of_ne hm_mem.1 hne_a.symm, lt_of_le_of_ne hm_mem.2 hne_b, hpoly⟩

private lemma codeRoot_unique {m₁ m₂ : ℝ} (h₁ : isCodeRoot m₁) (h₂ : isCodeRoot m₂) :
    m₁ = m₂ := by
  have hdiff : (m₁ - m₂) * (3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3) = 0 := by
    calc
      (m₁ - m₂) * (3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3) =
          (3 * m₁ ^ 3 - 9 * m₁ ^ 2 - 3 * m₁ + 1) -
            (3 * m₂ ^ 3 - 9 * m₂ ^ 2 - 3 * m₂ + 1) := by ring
      _ = 0 := by rw [h₁.2.2, h₂.2.2, sub_self]
  have hneg : 3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3 < 0 := by
    nlinarith [h₁.1, h₁.2.1, h₂.1, h₂.2.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hneg.ne)

private lemma codeM_spec : isCodeRoot codeM ∧ ∀ m, isCodeRoot m → m = codeM := by
  obtain ⟨m₀, hm₀⟩ := codeRoot_exists
  have hset : {m : ℝ | isCodeRoot m} = {m₀} := by
    ext m
    exact ⟨fun hm => codeRoot_unique hm hm₀, fun hm => hm ▸ hm₀⟩
  have hcm : codeM = m₀ := by
    unfold codeM
    rw [hset, csInf_singleton]
  refine ⟨hcm ▸ hm₀, fun m hm => (codeRoot_unique hm hm₀).trans hcm.symm⟩

private lemma depth_rels {m : ℝ} (hm : isCodeRoot m) :
    let b := gapDepth m (2 * Real.pi / 3)
    0 < b ∧ b < 1 ∧ (3 * b ^ 2 - 1) / 2 = m ∧
      Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - b ^ 2) / 2 = m * (1 + b) := by
  obtain ⟨hl, hu, hp⟩ := hm
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 / 4 := by linarith
  have hm₂ : m ^ 2 ≤ 1 / 16 := by nlinarith
  let b := gapDepth m (2 * Real.pi / 3)
  have hd : 0 < 1 + 3 * m ^ 2 := by positivity
  have hb : b * (1 + 3 * m ^ 2) = 1 - 5 * m ^ 2 := by
    apply (eq_div_iff hd.ne').mp
    dsimp only [b, gapDepth]
    rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    apply (div_eq_div_iff (by nlinarith) hd.ne').mpr
    ring
  have hb_pos : 0 < b := by nlinarith
  have hb_lt : b < 1 := by nlinarith
  have hb₂ : 3 * b ^ 2 = 1 + 2 * m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      3 * b ^ 2 * (1 + 3 * m ^ 2) ^ 2 = 3 * (b * (1 + 3 * m ^ 2)) ^ 2 := by ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 -
            2 * (m - 1) * (3 * m + 1) * (3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1) := by
        rw [hb]; ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 := by rw [hp]; ring
  refine ⟨hb_pos, hb_lt, by linarith, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - m ^ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2)]
  nlinarith [hb, hb₂]

private lemma optSeven_0 : optSeven 0 = xyz 0 0 1 := by
  simp [optSeven, gapPoints]

private lemma optSeven_1 : optSeven 1 = polar codeM 0 := by
  simp [optSeven, gapPoints]

private lemma optSeven_2 :
    optSeven 2 = polar (-gapDepth codeM (2 * Real.pi / 3)) (Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_3 : optSeven 3 = polar codeM (2 * Real.pi / 3) := by
  simp [optSeven, gapPoints]

private lemma optSeven_4 :
    optSeven 4 = polar (-gapDepth codeM (2 * Real.pi / 3)) Real.pi := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_5 : optSeven 5 = polar codeM (4 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_6 :
    optSeven 6 = polar (-gapDepth codeM (2 * Real.pi / 3)) (5 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private structure Frame (X : Points 7) (m b r R : ℝ) : Prop where
  north : X 0 = xyz 0 0 1
  u : X 1 = xyz r 0 m
  v : X 3 = xyz (-r/2) (r*Real.sqrt 3/2) m
  w : X 5 = xyz (-r/2) (-r*Real.sqrt 3/2) m
  a : X 4 = xyz (-R) 0 (-b)
  c : X 6 = xyz (R/2) (-R*Real.sqrt 3/2) (-b)
  e : X 2 = xyz (R/2) (R*Real.sqrt 3/2) (-b)

private lemma coordinates :
    let b := gapDepth codeM (2 * Real.pi / 3)
    Frame optSeven codeM b (Real.sqrt (1-codeM^2)) (Real.sqrt (1-b^2)) := by
  have eq3 : 2*Real.pi/3 = Real.pi - Real.pi/3 := by ring
  have eq4 : 4*Real.pi/3 = 2*Real.pi - (Real.pi - Real.pi/3) := by ring
  have eq5 : 5*Real.pi/3 = 2*Real.pi - Real.pi/3 := by ring
  refine ⟨optSeven_0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [optSeven_1, optSeven_2, optSeven_3, optSeven_4, optSeven_5, optSeven_6,
      polar, neg_sq, eq3, eq4, eq5, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi, Real.cos_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Real.sin_zero, Real.cos_zero]
    congr 1 <;> ring

private lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

private structure Table (X : Points 7) (m b : ℝ) : Prop where
  h01 : ⟪X 0, X 1⟫ = m
  h02 : ⟪X 0, X 2⟫ = -b
  h03 : ⟪X 0, X 3⟫ = m
  h04 : ⟪X 0, X 4⟫ = -b
  h05 : ⟪X 0, X 5⟫ = m
  h06 : ⟪X 0, X 6⟫ = -b
  h12 : ⟪X 1, X 2⟫ = m
  h13 : ⟪X 1, X 3⟫ = (3*m^2-1)/2
  h14 : ⟪X 1, X 4⟫ = -m*b - 2*m*(1+b)
  h15 : ⟪X 1, X 5⟫ = (3*m^2-1)/2
  h16 : ⟪X 1, X 6⟫ = m
  h23 : ⟪X 2, X 3⟫ = m
  h24 : ⟪X 2, X 4⟫ = m
  h25 : ⟪X 2, X 5⟫ = -m*b - 2*m*(1+b)
  h26 : ⟪X 2, X 6⟫ = m
  h34 : ⟪X 3, X 4⟫ = m
  h35 : ⟪X 3, X 5⟫ = (3*m^2-1)/2
  h36 : ⟪X 3, X 6⟫ = -m*b - 2*m*(1+b)
  h45 : ⟪X 4, X 5⟫ = m
  h46 : ⟪X 4, X 6⟫ = m
  h56 : ⟪X 5, X 6⟫ = m

private lemma Frame.table {X : Points 7} {m b r R : ℝ} (H : Frame X m b r R)
    (hr : r^2 = 1-m^2) (hR : R^2 = 1-b^2) (hb : (3*b^2-1)/2 = m)
    (hc : r*R/2 = m*(1+b)) : Table X m b := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · rw [H.north, H.u, inner_xyz]
    ring
  · rw [H.north, H.e, inner_xyz]
    ring
  · rw [H.north, H.v, inner_xyz]
    ring
  · rw [H.north, H.a, inner_xyz]
    ring
  · rw [H.north, H.w, inner_xyz]
    ring
  · rw [H.north, H.c, inner_xyz]
    ring
  · rw [H.u, H.e, inner_xyz]
    linear_combination hc
  · rw [H.u, H.v, inner_xyz]
    linear_combination - (1/2) * hr
  · rw [H.u, H.a, inner_xyz]
    linear_combination - 2 * hc
  · rw [H.u, H.w, inner_xyz]
    linear_combination - (1/2) * hr
  · rw [H.u, H.c, inner_xyz]
    linear_combination hc
  · rw [H.e, H.v, inner_xyz]
    linear_combination hc + R * r / 4 * h3
  · rw [H.e, H.a, inner_xyz]
    linear_combination - (1/2) * hR + hb
  · rw [H.e, H.w, inner_xyz]
    linear_combination - 2 * hc - R * r / 4 * h3
  · rw [H.e, H.c, inner_xyz]
    linear_combination - (1/2) * hR + hb - R * R / 4 * h3
  · rw [H.v, H.a, inner_xyz]
    linear_combination hc
  · rw [H.v, H.w, inner_xyz]
    linear_combination - (1/2) * hr - r * r / 4 * h3
  · rw [H.v, H.c, inner_xyz]
    linear_combination - 2 * hc - r * R / 4 * h3
  · rw [H.a, H.w, inner_xyz]
    linear_combination hc
  · rw [H.a, H.c, inner_xyz]
    linear_combination - (1/2) * hR + hb
  · rw [H.w, H.c, inner_xyz]
    linear_combination hc + r * R / 4 * h3

private structure Window (m b x y : ℝ) : Prop where
  ml : 0.21 < m
  mu : m < 0.22
  bl : 0.68 < b
  bu : b < 0.70
  xl : 0.72 < x
  xu : x < 0.76
  yl : 1.32 < y
  yu : y < 1.38

private lemma assembly :
    ∃ b x y r R, Window codeM b x y ∧ Frame optSeven codeM b r R ∧ 0 < r ∧
      Table optSeven codeM b := by
  let b := gapDepth codeM (2*Real.pi/3)
  let r := Real.sqrt (1-codeM^2)
  let R := Real.sqrt (1-b^2)
  have hm : isCodeRoot codeM := codeM_spec.1
  have hm1 : 0.21 < codeM := by linarith [hm.1]
  have hm2 : codeM < 0.22 := by linarith [hm.2.1]
  obtain ⟨hb0, hb1, hb, hc⟩ := depth_rels hm
  change (3*b^2-1)/2 = codeM at hb
  change 0 < b at hb0
  have hb2 : 0.68 < b := by nlinarith
  have hb3 : b < 0.70 := by nlinarith
  have hr : r^2 = 1-codeM^2 := Real.sq_sqrt (by nlinarith)
  have hR : R^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith)
  have hr1 : 0.975 < r := by nlinarith
  have hr2 : r < 0.98 := by nlinarith
  have hR1 : 0.715 < R := by nlinarith
  have hR2 : R < 0.734 := by nlinarith
  have H : Frame optSeven codeM b r R := coordinates
  refine ⟨b, R/r, r/R, r, R, ?_, H, hr0, H.table hr hR hb hc⟩
  refine ⟨hm1, hm2, hb2, hb3, (lt_div_iff₀ hr0).mpr ?_, (div_lt_iff₀ hr0).mpr ?_,
    (lt_div_iff₀ hR0).mpr ?_, (div_lt_iff₀ hR0).mpr ?_⟩ <;> linarith

private lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

private lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

private lemma xyz_north_norm : ‖xyz 0 0 1‖ = 1 := by
  have hsq : ‖xyz 0 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    norm_num
  nlinarith [norm_nonneg (xyz 0 0 1)]

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma optSeven_norm (i : Fin 7) : ‖optSeven i‖ = 1 := by
  have hm := codeM_spec.1
  have hm2 : codeM ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2.1]
  obtain ⟨hb0, hb1, _, _⟩ := depth_rels hm
  have hb2 : (-gapDepth codeM (2 * Real.pi / 3)) ^ 2 ≤ 1 := by nlinarith
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0]; exact xyz_north_norm
  · rw [optSeven_1]; exact polar_norm hm2
  · rw [optSeven_2]; exact polar_norm hb2
  · rw [optSeven_3]; exact polar_norm hm2
  · rw [optSeven_4]; exact polar_norm hb2
  · rw [optSeven_5]; exact polar_norm hm2
  · rw [optSeven_6]; exact polar_norm hb2

private noncomputable def layer (X : Points 7) (i : Fin 7) (t : ℝ) :=
  Finset.univ.filter fun j => i ≠ j ∧ ⟪X i,X j⟫ = t

private lemma inLayer {X : Points 7} {i j : Fin 7} {t : ℝ} :
    j ∈ layer X i t ↔ i ≠ j ∧ ⟪X i,X j⟫ = t := by simp [layer]

private noncomputable def kick (i : Fin 7) (d : E) : Points 7 :=
  fun j => if j=i then d else 0

private lemma tangentKick {X : Points 7} {i : Fin 7} {d : E} (h : ⟪X i,d⟫=0) :
    Tangent X (kick i d) := by
  intro j
  by_cases h₁ : j=i
  · subst j; simpa [kick] using h
  · simp [kick,h₁]

private lemma groupedKick (X : Points 7) (i : Fin 7) (d : E) (t : ℝ) :
    groupedD X (kick i d) t = ∑ j ∈ layer X i t, ⟪d,X j⟫ := by
  unfold groupedD edgeD
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_add_distrib),Finset.sum_add_distrib]
  let A := fun a b : Fin 7 => if a < b ∧ ⟪X a,X b⟫=t then ⟪d,X b⟫ else 0
  let B := fun a b : Fin 7 => if a < b ∧ ⟪X a,X b⟫=t then ⟪d,X a⟫ else 0
  have h₁ : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b ∧ ⟪X a,X b⟫=t),
      ⟪kick i d a,X b⟫) = ∑ b, A i b := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_filter]
      simp only [kick,ite_true,A]
    · intro a _ h
      simp [kick,h]
    · simp
  have h₂ : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b ∧ ⟪X a,X b⟫=t),
      ⟪X a,kick i d b⟫) = ∑ a, B a i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter, Finset.sum_eq_single i]
    · simp only [kick,ite_true,B,real_inner_comm d (X a)]
    · intro b _ h
      simp [kick,h]
    · simp
  rw [h₁,h₂,← Finset.sum_add_distrib,layer,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [A,B]
  rw [real_inner_comm (X j) (X i)]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,h.ne]
  · subst j; simp
  · simp [h,h.not_gt,h.ne']

private lemma killExtreme {X : Points 7} {i : Fin 7} (d : E) {t : ℝ}
    (h : ∀ j, i ≠ j → ⟪X i,X j⟫ ≠ t) : groupedD X (kick i d) t = 0 := by
  rw [groupedKick]
  have he : layer X i t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    exact h j (inLayer.mp hj).1 (inLayer.mp hj).2
  rw [he,Finset.sum_empty]

-- A unique edge in the star of a vertex detects a single-vertex tangent.
private def Isolated (X : Points 7) (i j : Fin 7) :=
  i ≠ j ∧ ⟪X i,X j⟫^2 < 1 ∧ ∀ k, i ≠ k → k ≠ j → ⟪X i,X k⟫ ≠ ⟪X i,X j⟫

private def Duo (X : Points 7) :=
  ∃ i j k l, Isolated X i j ∧ Isolated X k l ∧
    ∀ u, i ≠ u → ⟪X i,X u⟫ ≠ ⟪X k,X l⟫

private lemma detect {X : Points 7} (hX : Configuration X)
    {i j : Fin 7} (h : Isolated X i j) :
    ∃ d : E, Tangent X (kick i d) ∧ groupedD X (kick i d) ⟪X i,X j⟫ ≠ 0 := by
  let d := X j - ⟪X i,X j⟫ • X i
  have hi : ⟪X i,d⟫=0 := by
    unfold d
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hX.2,one_pow,mul_one,sub_self]
  have hl : layer X i ⟪X i,X j⟫ = {j} := by
    ext k
    rw [inLayer,Finset.mem_singleton]
    exact ⟨fun h' => Classical.byContradiction fun hh => h.2.2 _ h'.1 hh h'.2, by rintro rfl;exact ⟨h.1,rfl⟩⟩
  refine ⟨d,tangentKick hi,?_⟩
  rw [groupedKick,hl,Finset.sum_singleton]
  unfold d
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hX.2,one_pow]
  linarith only [h.2.1]

private lemma duoRank {X : Points 7} (hX : Configuration X) (h : Duo X) : EdgeRank X 2 := by
  obtain ⟨i,j,k,l,h₁,h₂,h₃⟩ := h
  obtain ⟨u,hu,hu'⟩ := detect hX h₁
  obtain ⟨v,hv,hv'⟩ := detect hX h₂
  refine ⟨![kick i u,kick k v],?_,?_⟩
  · intro a
    fin_cases a
    · exact hu
    · exact hv
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fin.sum_univ_two] at hg
    change g 0 • groupedD X (kick i u)+g 1 • groupedD X (kick k v)=0 at hg
    have hv₀ := congrFun hg ⟪X k,X l⟫
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,killExtreme u h₃,mul_zero,zero_add,
      Pi.zero_apply] at hv₀
    have he := (mul_eq_zero.mp hv₀).resolve_right hv'
    rw [he,zero_smul,add_zero] at hg
    have hu₀ := congrFun hg ⟪X i,X j⟫
    fin_cases a
    · exact (mul_eq_zero.mp (show g 0 * groupedD X (kick i u) ⟪X i,X j⟫=0 from hu₀)).resolve_right hu'
    · exact he

private lemma duoShape {X Y : Points 7} (h : Duo X) (he : shape X = shape Y) : Duo Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp he
  have h₀ (i j) : ⟪X i,X j⟫=⟪Y (σ i),Y (σ j)⟫ := by rw [hσ i,hσ j,Q.inner_map_map]
  have hi (i j) (h : Isolated X i j) : Isolated Y (σ i) (σ j) := by
    refine ⟨σ.injective.ne h.1,by rw [← h₀]; exact h.2.1,?_⟩
    intro k
    obtain ⟨a,rfl⟩ := σ.surjective k
    rw [← h₀,← h₀]
    exact fun ha hb => h.2.2 _ (fun e => ha (congrArg σ e)) (fun e => hb (congrArg σ e))
  obtain ⟨i,j,k,l,h₁,h₂,h₃⟩ := h
  refine ⟨σ i,σ j,σ k,σ l,hi _ _ h₁,hi _ _ h₂,?_⟩
  intro a
  obtain ⟨b,rfl⟩ := σ.surjective a
  rw [← h₀,← h₀]
  exact fun hh => h₃ _ (fun e => hh (congrArg σ e))

private lemma duoOpen {X : Points 7} (h : Duo X) : ∀ᶠ Y in 𝓝 X, Duo Y := by
  have ht (i j : Fin 7) : Continuous (fun Y : Points 7 => ⟪Y i,Y j⟫) :=
    (continuous_apply i).inner (continuous_apply j)
  have hn (i j k l : Fin 7) (h : ⟪X i,X j⟫ ≠ ⟪X k,X l⟫) :
      ∀ᶠ Y in 𝓝 X, ⟪Y i,Y j⟫ ≠ ⟪Y k,Y l⟫ := by
    exact (isClosed_eq (ht i j) (ht k l)).isOpen_compl.mem_nhds h
  have hi (i j : Fin 7) (h : Isolated X i j) : ∀ᶠ Y in 𝓝 X, Isolated Y i j := by
    have h₁ : ∀ᶠ Y in 𝓝 X, ⟪Y i,Y j⟫^2 < 1 :=
      ((ht i j).pow 2).continuousAt.eventually (isOpen_Iio.mem_nhds h.2.1)
    have h₂ : ∀ᶠ Y in 𝓝 X, ∀ k, i ≠ k → k ≠ j → ⟪Y i,Y k⟫ ≠ ⟪Y i,Y j⟫ := by
      rw [eventually_all]
      intro k
      by_cases ha : i=k
      · simp [ha]
      by_cases hb : k=j
      · simp [hb]
      exact (hn _ _ _ _ (h.2.2 k ha hb)).mono fun _ he _ _ => he
    exact (h₁.and h₂).mono fun _ hy => ⟨h.1,hy⟩
  obtain ⟨i,j,k,l,h₁,h₂,h₃⟩ := h
  have hh : ∀ᶠ Y in 𝓝 X, ∀ u, i ≠ u → ⟪Y i,Y u⟫ ≠ ⟪Y k,Y l⟫ := by
    rw [eventually_all]
    intro u
    by_cases ha : i=u
    · simp [ha]
    exact (hn _ _ _ _ (h₃ u ha)).mono fun _ he _ => he
  filter_upwards [hi _ _ h₁,hi _ _ h₂,hh] with Y h₁' h₂' hh'
  exact ⟨i,j,k,l,h₁',h₂',hh'⟩

private lemma codeDuo : Duo optSeven := by
  obtain ⟨b,x,y,r,R,B,_,_,T⟩ := assembly
  have h₁ : -1 < -codeM*b - 2*codeM*(1+b) := by
    linarith only [B.mu,mul_le_mul B.mu.le B.bu.le (by linarith [B.bl]) (by norm_num)]
  have h₂ : -codeM*b - 2*codeM*(1+b) < -b := by
    linarith only [B.ml,B.bu,mul_le_mul B.ml.le B.bl.le (by norm_num) (by linarith [B.ml])]
  have h₃ : -b < (3*codeM^2-1)/2 := by linarith only [B.bl,sq_nonneg codeM]
  have h₄ : (3*codeM^2-1)/2 < codeM := by nlinarith only [B.ml,B.mu]
  have h₅ : codeM < 1 := by linarith [B.mu]
  have h₆ : ⟪optSeven 2,optSeven 0⟫ = -b := by rw [real_inner_comm,T.h02]
  have h₇ : ⟪optSeven 1,optSeven 0⟫ = codeM := by rw [real_inner_comm,T.h01]
  have h₈ : ⟪optSeven 2,optSeven 1⟫ = codeM := by rw [real_inner_comm,T.h12]
  refine ⟨1,4,2,0,⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩,?_⟩
  · rw [T.h14]
    have hh : -codeM*b - 2*codeM*(1+b) < 1 := by linarith only [h₂,h₃,h₄,h₅]
    nlinarith only [h₁,hh]
  · intro k hi hk
    rcases fin7_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
    all_goals
      simp only [h₇,T.h12,T.h13,T.h14,T.h15,T.h16]; linarith only [h₂,h₃,h₄]
  · rw [h₆]
    nlinarith only [B.bl,B.bu]
  · intro k hi hk
    rcases fin7_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
    all_goals
      simp only [h₆,h₈,T.h23,T.h24,T.h25,T.h26]; linarith only [h₂,h₃,h₄]
  · intro k hi
    rcases fin7_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
    all_goals
      simp only [h₆,h₇,T.h12,T.h13,T.h14,T.h15,T.h16]; linarith only [h₂,h₃,h₄]

private lemma codeCap : Configuration optSeven ∧ MaxLe optSeven codeM := by
  obtain ⟨b,x,y,r,R,B,_,_,T⟩ := assembly
  have h₁ : -codeM*b - 2*codeM*(1+b) ≤ codeM := by
    linarith only [B.ml,mul_pos (by linarith [B.ml] : 0 < codeM) (by linarith [B.bl] : 0 < b)]
  have h₂ : (3*codeM^2-1)/2 ≤ codeM := by nlinarith only [B.ml,B.mu]
  have h₃ : -b ≤ codeM := by linarith only [B.ml,B.bl]
  have hm : MaxLe optSeven codeM := by
    intro i j hij
    rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases fin7_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hij
    all_goals
      simp only [T.h01,T.h02,T.h03,T.h04,T.h05,T.h06,T.h12,T.h13,T.h14,T.h15,T.h16,
        T.h23,T.h24,T.h25,T.h26,T.h34,T.h35,T.h36,T.h45,T.h46,T.h56];
      first | exact le_rfl | exact h₁ | exact h₂ | exact h₃
  refine ⟨⟨?_,optSeven_norm⟩,hm⟩
  intro i j he
  by_contra hn
  have hh : ⟪optSeven i,optSeven j⟫ ≤ codeM := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact hm _ _ h
    · rw [real_inner_comm]; exact hm _ _ h
  rw [he,real_inner_self_eq_norm_sq,optSeven_norm j,one_pow] at hh
  linarith [B.mu]

-- The elementary exponential lower bound is adapted from SphereProofs/M507.lean
-- (revision 780a844, CC BY-NC 4.0).
private lemma exp_ge_sq_div_four (t : ℝ) (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : (1 : ℝ) + t / 2 ≤ Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have h2 := sq_le_sq' (by linarith [Real.exp_pos (t/2)]) h1
  have hsq : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hsq] at h2
  nlinarith [sq_nonneg (t / 2)]

private noncomputable def countPairs (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ _ ∈ Finset.univ.filter (fun j => i<j), (1:ℝ)

private noncomputable def expMass {n : ℕ} (M H : ℝ) (X : Points n) :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j), Real.exp (H*(⟪X i,X j⟫-M))

private lemma capSum {n : ℕ} (f : ℝ → ℝ) (M c H : ℝ) (X : Points n) :
    Energy (dot (cappedPot f M c H)) X = Energy (dot f) X + c/H * expMass M H X := by
  simp only [Energy,dot,cappedPot,Finset.sum_add_distrib,expMass,Finset.mul_sum]

private lemma massHi {n : ℕ} {M H : ℝ} {X : Points n} (hx : MaxLe X M) (hH : 0 < H) :
    expMass M H X ≤ countPairs n := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hH.le
    (sub_nonpos.mpr (hx _ _ (Finset.mem_filter.mp hj).2)))

set_option maxHeartbeats 150000 in
private lemma massLo {n : ℕ} {M H : ℝ} {X : Points n} {i j : Fin n} (hij : i < j) :
    Real.exp (H*(⟪X i,X j⟫-M)) ≤ expMass M H X := by
  calc
    _ ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), Real.exp (H*(⟪X i,X l⟫-M)) :=
      Finset.single_le_sum (f := fun l => Real.exp (H*(⟪X i,X l⟫-M)))
        (fun l _ => (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩)
    _ ≤ _ := Finset.single_le_sum (f := fun a : Fin n =>
        ∑ l ∈ Finset.univ.filter (fun l => a < l), Real.exp (H*(⟪X a,X l⟫-M))) (fun a _ =>
      Finset.sum_nonneg fun l _ => (Real.exp_pos _).le) (Finset.mem_univ i)

private lemma contE {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun X : Points n => Energy (dot f) X) := by
  unfold Energy dot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hf.comp ((continuous_apply i).inner (continuous_apply j))

private lemma capLimit {n : ℕ} {f : ℝ → ℝ} {M c : ℝ} {H : ℕ → ℝ} {X : ℕ → Points n}
    {x W : Points n} (hf : Continuous f) (hc : 0 < c) (hM : M < 1) (hW : Configuration W)
    (hw : MaxLe W M) (hH : Tendsto H atTop atTop)
    (hX : ∀ i, Minimum (dot (cappedPot f M c (H i))) (X i))
    (hx : Tendsto X atTop (𝓝 x)) : capMin f M x := by
  let E₀ : Points n → ℝ := fun Y => Energy (dot f) Y
  have hE : Tendsto (fun i => E₀ (X i)) atTop (𝓝 (E₀ x)) := ((contE hf).tendsto x).comp hx
  have hlow : ∀ᶠ i in atTop, E₀ x - 1 < E₀ (X i) :=
    hE.eventually (isOpen_Ioi.mem_nhds (by linarith : E₀ x - 1 < E₀ x))
  have hu (Y : Points n) (hy : Configuration Y) (hm : MaxLe Y M) (i : ℕ)
      (hi : 0 < H i) :
      E₀ (X i) + c/H i * expMass M (H i) (X i) ≤ E₀ Y + c/H i * countPairs n := by
    have h := (hX i).2 Y hy
    rw [capSum,capSum] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (massHi hm hi)
      (div_nonneg hc.le hi.le)))
  have hsmall : Tendsto (fun i => c/H i * countPairs n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop hH).mul_const (countPairs n)
  have hunit (i : Fin n) : ‖x i‖=1 := by
    have ht := ((continuous_apply i).tendsto x).comp hx
    exact tendsto_nhds_unique ht.norm (by
      simpa only [Function.comp_def,fun j => (hX j).1.2 i] using
        (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))
  have hfeas : MaxLe x M := by
    intro i j hij
    by_contra! h
    let δ := (⟪x i,x j⟫-M)/2
    have hδ : 0 < δ := by unfold δ; linarith
    have ht : Tendsto (fun k => ⟪X k i,X k j⟫) atTop (𝓝 ⟪x i,x j⟫) :=
      (show Continuous (fun Y : Points n => ⟪Y i,Y j⟫) from
        (continuous_apply i).inner (continuous_apply j)).continuousAt.tendsto.comp hx
    have h₁ : ∀ᶠ k in atTop, M+δ < ⟪X k i,X k j⟫ :=
      ht.eventually (isOpen_Ioi.mem_nhds (by change M+δ < ⟪x i,x j⟫; unfold δ;linarith))
    have h₂ : ∀ᶠ k in atTop, c/H k * countPairs n < 1 :=
      hsmall.eventually (isOpen_Iio.mem_nhds zero_lt_one)
    have hp : 0 < c*δ^2/4 := by positivity
    have h₃ := hH.eventually (eventually_gt_atTop ((E₀ W-E₀ x+2)/(c*δ^2/4)))
    obtain ⟨k,hk,hk',hk'',hk''',hk₀⟩ := (h₁.and (h₂.and (h₃.and
      (hlow.and (hH.eventually (eventually_gt_atTop 0)))))).exists
    have h₄ := exp_ge_sq_div_four (H k*δ) (mul_pos hk₀ hδ).le
    have h₅ := (h₄.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hk] : δ ≤ ⟪X k i,X k j⟫-M) hk₀.le))).trans
        (massLo hij)
    have h₆ := mul_le_mul_of_nonneg_left h₅ (div_pos hc hk₀).le
    rw [show c/H k*((H k*δ)^2/4)=(c*δ^2/4)*H k by field_simp] at h₆
    linarith only [h₆,hk',hk''',(div_lt_iff₀ hp).mp hk'',hu W hW hw k hk₀]
  have hi : Function.Injective x := by
    intro i j h
    by_contra hn
    have hb : ⟪x i,x j⟫ ≤ M := by
      rcases lt_or_gt_of_ne hn with h'|h'
      · exact hfeas _ _ h'
      · rw [real_inner_comm]; exact hfeas _ _ h'
    rw [h,real_inner_self_eq_norm_sq,hunit,one_pow] at hb
    exact hM.not_ge hb
  refine ⟨⟨hi,hunit⟩,hfeas,?_⟩
  intro Y hy hm
  have hh : Tendsto (fun i => E₀ Y + c/H i * countPairs n) atTop (𝓝 (E₀ Y)) := by
    simpa using hsmall.const_add (E₀ Y)
  apply le_of_tendsto_of_tendsto hE hh
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with i hi
  have hm' : 0 ≤ expMass M (H i) (X i) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  exact (le_add_of_nonneg_right (mul_nonneg (div_pos hc hi).le hm')).trans (hu Y hy hm i hi)

private lemma eventuallyPenalty {n : ℕ} {f : ℝ → ℝ} {M c : ℝ} {W : Points n}
    (hf : Continuous f) (hc : 0 < c) (hM : M < 1) (hW : Configuration W) (hw : MaxLe W M)
    (P : Points n → Prop) (h : ∀ X, capMin f M X → ∀ᶠ Y in 𝓝 X, P Y) :
    ∀ᶠ H in atTop, ∀ X, Minimum (dot (cappedPot f M c H)) X → P X := by
  by_contra hn
  have bad (k : ℕ) : ∃ H : ℝ, ∃ X : Points n, k ≤ H ∧
      Minimum (dot (cappedPot f M c H)) X ∧ ¬ P X := by
    by_contra! hh
    apply hn
    filter_upwards [eventually_ge_atTop (k:ℝ)] with H hH X hX
    exact hh H X hH hX
  choose H X hX using bad
  have hH : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun k => (hX k).1) tendsto_natCast_atTop_atTop
  have hK (j : ℕ) : X j ∈ Metric.closedBall (0 : Points n) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => ((hX j).2.1.1.2 i).le
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall (0 : Points n) 1).tendsto_subseq hK
  have hh := capLimit hf hc hM hW hw (hH.comp hφ.tendsto_atTop)
    (fun j => (hX (φ j)).2.1) hx
  obtain ⟨j,hj⟩ := (hx.eventually (h _ hh)).exists
  exact (hX (φ j)).2.2 hj

private lemma polarCont {z a : ℝ → ℝ} (hz : Continuous z) (ha : Continuous a) :
    Continuous (fun x => polar (z x) (a x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun x => ![Real.sqrt (1-z x^2)*Real.cos (a x),
      Real.sqrt (1-z x^2)*Real.sin (a x),z x])
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private lemma centerLimit : Tendsto (fun δ : ℝ => gapLine (codeM+δ) 0) (𝓝 0) (𝓝 optSeven) := by
  have hb : Continuous (fun t => gapDepth t (2*Real.pi/3)) := by
    let a : ℝ → ℝ := fun t => (1-t^2)*Real.cos (2*Real.pi/3/2)^2
    have ha : Continuous a := by unfold a;fun_prop
    have hh : Continuous (fun t : ℝ => t^2) := by fun_prop
    refine (ha.sub hh).div (ha.add hh) ?_
    intro t
    change (1-t^2)*Real.cos (2*Real.pi/3/2)^2+t^2 ≠ 0
    rw [show 2*Real.pi/3/2=Real.pi/3 by ring,Real.cos_pi_div_three]
    nlinarith [sq_nonneg t]
  have hw : Continuous (fun M => gapLine M 0) := by
    apply continuous_pi
    intro i
    rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [gapLine,gapPoints,neg_zero,mul_zero,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,add_zero] <;> norm_num
    all_goals first | exact continuous_const | exact polarCont continuous_id continuous_const | exact polarCont hb.neg continuous_const
  have ht : Tendsto (fun δ : ℝ => codeM+δ) (𝓝 0) (𝓝 codeM) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_add codeM
  have he : gapLine codeM 0 = optSeven := by
    unfold gapLine optSeven
    congr 1
    funext i
    fin_cases i <;> simp
  rw [← he]
  exact (hw.tendsto codeM).comp ht

end M530Work
open M530Work

theorem verifiedM530 (hM526 : M526) (hM529 : M529) (hM523 : M523) : M530 := by
  intro s c hs hc
  have hs' : 0 < s := by linarith [hM523.1]
  have h₁ := hM526 s hs
  have h₂ := hM529 s c hs' hc
  have h₃ : ∀ᶠ δ in 𝓝[>] (0:ℝ), Duo (gapLine (codeM+δ) 0) :=
    (centerLimit.eventually (duoOpen codeDuo)).filter_mono nhdsWithin_le_nhds
  have h₄ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 0.1 :=
    (show ∀ᶠ δ in 𝓝 (0:ℝ), δ < 0.1 from isOpen_Iio.mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h₁,h₂,h₃,h₄,self_mem_nhdsWithin] with δ hδ hδ' hD hlt hpos
  change 0 < δ at hpos
  have hM : codeM+δ < 1 := by linarith [codeM_spec.1.2.1]
  have hW : MaxLe optSeven (codeM+δ) :=
    fun i j hij => (codeCap.2 i j hij).trans (le_add_of_nonneg_right hpos.le)
  have hf : Continuous (softExp s) := by unfold softExp; fun_prop
  have hp := eventuallyPenalty hf hc hM codeCap.1 hW Duo (fun X hX =>
    duoOpen (duoShape hD ((hδ X hX.1).mp hX).symm))
  filter_upwards [hδ',hp] with H hH hH'
  obtain ⟨X,hX,ht⟩ := hH
  rw [ite_eq_right (not_lt.mpr hs)] at ht
  exact ⟨X,hX,ht,duoRank hX.1.1.1 (hH' X hX.1.1)⟩

end Sphere.Proofs
