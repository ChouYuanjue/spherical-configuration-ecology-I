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

set_option maxHeartbeats 1600000

namespace M531Work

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

private abbrev Grid := Fin 7 → Fin 7 → ℝ
private abbrev Labels := Equiv.Perm (Fin 7)
private noncomputable def gram (X : Points 7) (σ : Labels) : Grid :=
  fun i j => ⟪X (σ i),X (σ j)⟫

-- The first seven labels distinguish the two far, two polar, two upper-ring
-- and one unsaturated lower-ring value. No distinction is needed above them.
private def tags : Fin 7 → Fin 7 → ℕ := ![
  ![7,7,2,7,3,7,3],
  ![7,7,7,5,0,4,7],
  ![2,7,7,7,7,1,7],
  ![7,5,7,7,7,4,0],
  ![3,0,7,7,7,7,6],
  ![7,4,1,4,7,7,7],
  ![3,7,7,0,6,7,7]]

private def src : Fin 6 → Fin 7 := ![5,2,1,1,4,4]
private def dst : Fin 6 → Fin 7 := ![2,0,4,3,0,6]
private def extra : Fin 6 → Fin 7 := ![5,2,3,1,6,4]

private lemma tagOrder : ∀ a b : Fin 6, a ≤ b → ∀ j : Fin 7,
    tags (src a) j = tags (src b) (dst b) → src a = src b ∧ j = dst b := by decide
private lemma tagLater : ∀ a b : Fin 6, a < b → src a = src b → dst b = extra a ∧
    extra a ≠ src a := by decide
private lemma tagNE : ∀ a : Fin 6, src a ≠ dst a := by decide

private def Separated (G : Grid) : Prop :=
  ∀ i j k l, tags i j ≠ tags k l → G i j ≠ G k l
private noncomputable def minor (G : Grid) (a : Fin 6) : ℝ :=
  let i := src a
  let j := dst a
  let k := extra a
  (if k=i then 1 else 1-(G i k)^2)*(1-(G i j)^2) - (G k j-G i k*G i j)^2
private def LocalRank (G : Grid) : Prop :=
  Separated G ∧ ∀ a, 0 < minor G a

private noncomputable def tang (u x : E) : E := x - ⟪u,x⟫ • u

private lemma evalTang (u x y : E) : ⟪tang u x,y⟫=⟪x,y⟫-⟪u,x⟫*⟪u,y⟫ := by
  rw [tang,inner_sub_left,real_inner_smul_left]

private lemma rowDir {X : Points 7} (hX : Configuration X) (σ : Labels)
    (a : Fin 6) (ha : 0 < minor (gram X σ) a) :
    ∃ d : E, ⟪X (σ (src a)),d⟫ = 0 ∧ ⟪d,X (σ (dst a))⟫ ≠ 0 ∧
    (extra a ≠ src a → ⟪d,X (σ (extra a))⟫ = 0) := by
  let u := X (σ (src a))
  let x := X (σ (dst a))
  let y := X (σ (extra a))
  let c := if extra a = src a then (1:ℝ) else 1-⟪u,y⟫^2
  let l := ⟪y,x⟫-⟪u,y⟫*⟪u,x⟫
  have hn (i : Fin 7) : ⟪X i,X i⟫=1 := by rw [real_inner_self_eq_norm_sq,hX.2,one_pow]
  have hu : ⟪u,u⟫=1 := hn _
  have hx : ⟪x,x⟫=1 := hn _
  have hy : ⟪y,y⟫=1 := hn _
  refine ⟨c • tang u x - l • tang u y,?_,?_,?_⟩
  · change ⟪u,_⟫=0
    simp only [inner_sub_right,real_inner_smul_right,tang,hu,mul_one,sub_self,mul_zero]
  · change ⟪_,x⟫ ≠ 0
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,evalTang,evalTang,hx]
    change c*(1-⟪u,x⟫*⟪u,x⟫)-l*l ≠ 0
    change 0 < c*(1-⟪u,x⟫^2)-l^2 at ha
    linarith only [ha]
  · intro h
    change ⟪_,y⟫=0
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,evalTang,evalTang,hy,
      real_inner_comm y x]
    unfold c l
    rw [ite_eq_right h]
    ring

private lemma rowTest {X : Points 7} (hX : Configuration X) {σ : Labels}
    (h : LocalRank (gram X σ)) (a : Fin 6) :
    ∃ v : Points 7, Tangent X v ∧ groupedD X v (gram X σ (src a) (dst a)) ≠ 0 ∧
      ∀ b, a < b → groupedD X v (gram X σ (src b) (dst b)) = 0 := by
  obtain ⟨d,hd,hd',hd''⟩ := rowDir hX σ a (h.2 a)
  have hh {b} (hb : a ≤ b) {i}
      (hi : i ∈ layer X (σ (src a)) (gram X σ (src b) (dst b))) :
      src a=src b ∧ i=σ (dst b) := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    have h' := tagOrder a b hb j (Classical.byContradiction
      (fun hn => h.1 _ _ _ _ hn (inLayer.mp hi).2))
    exact ⟨h'.1,congrArg σ h'.2⟩
  refine ⟨kick (σ (src a)) d,tangentKick hd,?_,?_⟩
  · have ht : layer X (σ (src a)) (gram X σ (src a) (dst a))={σ (dst a)} := by
      apply Finset.ext
      intro i
      rw [Finset.mem_singleton]
      exact ⟨fun hi => (hh le_rfl hi).2, by rintro rfl;exact inLayer.mpr ⟨σ.injective.ne (tagNE a),rfl⟩⟩
    rw [groupedKick,ht,Finset.sum_singleton]
    exact hd'
  · intro b hb
    rw [groupedKick]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨he,he'⟩ := hh hb.le hi
    obtain ⟨hu,hu'⟩ := tagLater a b hb he
    rw [he',hu]
    exact hd'' hu'

private lemma rankSix {X : Points 7} (hX : Configuration X) {σ : Labels}
    (h : LocalRank (gram X σ)) : EdgeRank X 6 := by
  choose v hv using rowTest hX h
  refine ⟨v,fun i => (hv i).1,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices hh : ∀ m : ℕ, ∀ a : Fin 6, 6-a.val ≤ m → g a=0 from hh 6 i (by omega)
  intro m
  induction m with
  | zero => intro a ha;omega
  | succ m ih =>
    intro a ha
    have hz := congrFun hg (gram X σ (src a) (dst a))
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
    rw [Finset.sum_eq_single a] at hz
    · exact (mul_eq_zero.mp hz).resolve_right (hv a).2.1
    · intro b _ hb
      rcases hb.lt_or_gt with h'|h'
      · rw [(hv b).2.2 a h',mul_zero]
      · rw [ih b (by omega),zero_mul]
    · simp

private def Ready (X : Points 7) := ∃ σ : Labels, LocalRank (gram X σ)

private lemma continuousGram (σ : Labels) (i j : Fin 7) :
    Continuous (fun X : Points 7 => gram X σ i j) :=
  (continuous_apply (σ i)).inner (continuous_apply (σ j))

private lemma contMinor (σ : Labels) (a : Fin 6) :
    Continuous (fun X : Points 7 => minor (gram X σ) a) := by
  have h (i j : Fin 7) := continuousGram σ i j
  unfold minor
  dsimp only
  split_ifs <;> fun_prop

private lemma readyOpen {X : Points 7} (h : Ready X) : ∀ᶠ Y in 𝓝 X, Ready Y := by
  obtain ⟨σ,h₁,h₂⟩ := h
  have hh : ∀ᶠ Y in 𝓝 X, Separated (gram Y σ) := by
    unfold Separated
    simp only [eventually_all]
    intro i j k l ht
    exact (show ∀ᶠ Y in 𝓝 X, gram Y σ i j ≠ gram Y σ k l from
      (isClosed_eq (continuousGram σ i j) (continuousGram σ k l)).isOpen_compl.mem_nhds
        (h₁ _ _ _ _ ht))
  have hu : ∀ᶠ Y in 𝓝 X, ∀ a, 0 < minor (gram Y σ) a :=
    eventually_all.mpr fun a => (contMinor σ a).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (h₂ a))
  exact (hh.and hu).mono fun _ hy => ⟨σ,hy⟩

private lemma readyShape {X Y : Points 7} (h : LocalRank (gram X (Equiv.refl _)))
    (he : shape X=shape Y) : Ready Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp he
  have hg : gram X (Equiv.refl _) = gram Y σ := by
    funext i j
    change ⟪X i,X j⟫=⟪Y (σ i),Y (σ j)⟫
    rw [hσ i,hσ j,Q.inner_map_map]
  exact ⟨σ,hg ▸ h⟩

private lemma minorBounds {m b x y : ℝ} (B : Window m b x y) :
    let F := -m*b-2*m*(1+b)
    let U := (3*m^2-1)/2
    0 < 1-F^2 ∧ 0 < 1-b^2 ∧ 0 < 1-U^2 ∧ 0 < 1-m^2 ∧
    0 < (1-U^2)*(1-F^2)-(m-U*F)^2 ∧ 0 < (1-m^2)*(1-b^2)-(-b-m*(-b))^2 := by
  let F := -m*b-2*m*(1+b)
  let U := (3*m^2-1)/2
  have hm : 0 < m := by linarith [B.ml]
  have hb : 0 < b := by linarith [B.bl]
  have hf : 0.84 < -F ∧ -F < 0.91 := by
    unfold F
    constructor <;> linarith only [B.ml,B.mu,mul_le_mul B.mu.le B.bu.le hb.le (by norm_num),
      mul_le_mul B.ml.le B.bl.le (by norm_num) hm.le]
  have hu : 0.42 < -U ∧ -U < 0.44 := by
    unfold U
    constructor <;> nlinarith only [B.ml,B.mu]
  have hf' : 0.17 < 1-F^2 := by nlinarith only [hf.1,hf.2]
  have hu' : 0.80 < 1-U^2 := by nlinarith only [hu.1,hu.2]
  have hb' : 0.51 < 1-b^2 := by nlinarith only [B.bl,B.bu]
  have hm' : 0.95 < 1-m^2 := by nlinarith only [B.ml,B.mu]
  have ht : -0.21 < m-U*F ∧ m-U*F < 0 := by
    constructor <;> linarith only [B.ml,B.mu,
      mul_le_mul hu.1.le hf.1.le (by norm_num) (by linarith [hu.1]),
      mul_le_mul hu.2.le hf.2.le (by linarith [hf.1]) (by norm_num)]
  have ht' : -0.56 < -b-m*(-b) ∧ -b-m*(-b) < 0 := by
    constructor <;> linarith only [B.bl,B.bu,
      mul_le_mul B.ml.le B.bl.le (by norm_num) hm.le,
      mul_le_mul B.mu.le B.bu.le hb.le (by norm_num)]
  change 0 < 1-F^2 ∧ 0 < 1-b^2 ∧ 0 < 1-U^2 ∧ 0 < 1-m^2 ∧
    0 < (1-U^2)*(1-F^2)-(m-U*F)^2 ∧ 0 < (1-m^2)*(1-b^2)-(-b-m*(-b))^2
  refine ⟨by linarith only [hf'],by linarith only [hb'],by linarith only [hu'],
    by linarith only [hm'],?_,?_⟩
  · have hh : (m-U*F)^2 < 0.21^2 := by nlinarith only [ht.1,ht.2]
    linarith only [hh,mul_le_mul hu'.le hf'.le (by norm_num) (by linarith [hu'])]
  · have hh : (-b-m*(-b))^2 < 0.56^2 := by nlinarith only [ht'.1,ht'.2]
    linarith only [hh,mul_le_mul hm'.le hb'.le (by norm_num) (by linarith [hm'])]

private lemma minorOpt (a : Fin 6) : 0 < minor (gram optSeven (Equiv.refl _)) a := by
  obtain ⟨b,x,y,r,R,B,_,_,T⟩ := assembly
  obtain ⟨hF,hb,hU,hm,h₁,h₂⟩ := minorBounds B
  have h₅₂ : ⟪optSeven 5,optSeven 2⟫= -codeM*b-2*codeM*(1+b) := by
    rw [real_inner_comm,T.h25]
  have h₂₀ : ⟪optSeven 2,optSeven 0⟫= -b := by rw [real_inner_comm,T.h02]
  have h₄₀ : ⟪optSeven 4,optSeven 0⟫= -b := by rw [real_inner_comm,T.h04]
  have h₆₀ : ⟪optSeven 6,optSeven 0⟫= -b := by rw [real_inner_comm,T.h06]
  rcases (by omega : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5) with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    norm_num [minor,src,dst,extra,gram,optSeven_norm,h₅₂,h₂₀,h₄₀,h₆₀,T.h13,T.h14,T.h34,T.h46]
  all_goals try rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
  all_goals linarith only [hF,hb,hU,hm,h₁,h₂]

private noncomputable def den (m x : ℝ) := (1-m^2)*x^2+m^2
private noncomputable def dep (m x : ℝ) := ((1-m^2)*x^2-m^2)/den m x

private structure Entry (m x d r R : ℝ) : Prop where
  denpos : 0 < den m x
  eq : d = dep m x
  lo : 0.63 < d
  hi : d < 0.75
  pos : 0 < R
  sq : R^2 = 1-d^2
  join : r*R*x = m*(1+d)
  mixed : r*R*den m x = 2*m*(1-m^2)*x

private lemma makeEntry {m x : ℝ} (hm : 0.21 < m) (hm' : m < 0.22)
    (hx : 0.49 < x) (hx' : x < 0.52) :
    Entry m x (dep m x) (Real.sqrt (1-m^2)) (Real.sqrt (1-(dep m x)^2)) := by
  let d := dep m x
  let r := Real.sqrt (1-m^2)
  let R := Real.sqrt (1-d^2)
  have h₀ : 0 < m := by linarith
  have h₁ : 0 < x := by linarith
  have hr : 0.95 < 1-m^2 := by nlinarith
  have hr' : 1-m^2 < 0.96 := by nlinarith
  have ht : 0.22 < (1-m^2)*x^2 := by
    nlinarith only [mul_le_mul hr.le (mul_self_le_mul_self (by norm_num) hx.le)
      (by norm_num) (by linarith : 0 ≤ 1-m^2)]
  have ht' : (1-m^2)*x^2 < 0.26 := by
    nlinarith only [mul_le_mul hr'.le (mul_self_le_mul_self h₁.le hx'.le)
      (mul_self_nonneg _) (by norm_num)]
  have hd : 0 < den m x := by unfold den;linarith only [ht,sq_nonneg m]
  have hd₁ : 0.63 < d := by
    rw [show d=((1-m^2)*x^2-m^2)/den m x by rfl,lt_div_iff₀ hd]
    unfold den
    linarith only [ht,mul_self_le_mul_self h₀.le hm'.le]
  have hd₂ : d < 0.75 := by
    rw [show d=((1-m^2)*x^2-m^2)/den m x by rfl,div_lt_iff₀ hd]
    unfold den
    linarith only [ht',mul_self_le_mul_self (by norm_num) hm.le]
  have hd₃ : 0 < 1-d^2 := by nlinarith only [hd₁,hd₂]
  have hr₀ : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hR₀ : 0 < R := Real.sqrt_pos.mpr hd₃
  have hr₂ : r^2 = 1-m^2 := Real.sq_sqrt (by linarith)
  have hR₂ : R^2 = 1-d^2 := Real.sq_sqrt hd₃.le
  have hdep : d * den m x = (1-m^2)*x^2-m^2 := div_mul_cancel₀ _ hd.ne'
  have hmix : r*R*den m x = 2*m*(1-m^2)*x := by
    apply (sq_eq_sq₀ (by positivity) (mul_nonneg
      (mul_nonneg (by positivity) (by linarith)) h₁.le)).mp
    rw [mul_pow,mul_pow,hr₂,hR₂]
    have hh : d^2*(den m x)^2 = ((1-m^2)*x^2-m^2)^2 := by rw [← mul_pow,hdep]
    unfold den at hh ⊢
    linear_combination -(1-m^2)*hh
  refine ⟨hd,rfl,hd₁,hd₂,hR₀,hR₂,?_,hmix⟩
  change r*R*x=m*(1+d)
  apply mul_right_cancel₀ hd.ne'
  unfold den at hmix hdep ⊢
  linear_combination x*hmix-m*hdep

private structure Strip (m x g b d r R S : ℝ) : Prop where
  low : codeM < m
  high : m < 0.22
  xl : 0.49 < x
  xu : x < 0.5
  e : g=1-2*x^2
  gl : 0.50 < g
  gu : g < 0.52
  rr : r^2=1-m^2
  B : Entry m g b r R
  D : Entry m x d r S

private lemma makeStrip {m x : ℝ} (hm : codeM < m) (hm' : m < 0.22)
    (hx : 0.49 < x) (hx' : x < 0.5) :
    let g := 1-2*x^2
    let b := dep m g
    let d := dep m x
    Strip m x g b d (Real.sqrt (1-m^2)) (Real.sqrt (1-b^2)) (Real.sqrt (1-d^2)) := by
  have hl : 0.21 < m := by linarith [codeM_spec.1.1]
  have hg : 0.50 < 1-2*x^2 := by nlinarith
  have hg' : 1-2*x^2 < 0.52 := by nlinarith
  exact ⟨hm,hm',hx,hx',rfl,hg,hg',Real.sq_sqrt (by nlinarith),
    makeEntry hl hm' (by linarith) hg',makeEntry hl hm' hx (by linarith)⟩

private lemma Entry.eqn {m x d r R : ℝ} (h : Entry m x d r R) :
    d * den m x=(1-m^2)*x^2-m^2 := by
  rw [h.eq,dep,div_mul_cancel₀ _ h.denpos.ne']

private lemma Strip.polarSep {m x g b d r R S : ℝ} (h : Strip m x g b d r R S) : d < b := by
  have hm : 0.21 < m := by linarith [h.low,codeM_spec.1.1]
  have hg : x^2 < g^2 := by nlinarith only [h.xu,h.xl,h.gl]
  have ht := mul_lt_mul_of_pos_left hg (by nlinarith [h.high] : 0 < 1-m^2)
  have hb := h.B.eqn
  have hd := h.D.eqn
  apply lt_of_mul_lt_mul_right _ h.B.denpos.le
  unfold den at hb hd ⊢
  linarith only [hb,hd,mul_pos (sub_pos.mpr ht) (by linarith [h.D.hi] : 0 < 1-d)]

private lemma Strip.above {m x g b d r R S : ℝ} (h : Strip m x g b d r R S) :
    b*d-R*S*x > d^2-S^2*g := by
  have hd := h.polarSep
  have hr : R < S := by nlinarith only [h.B.sq,h.D.sq,h.D.lo,hd,h.B.pos,h.D.pos]
  have hg : x < g := by linarith [h.gl,h.xu]
  have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr h.D.pos)
    (by linarith [h.xl] : 0 < x)
  linarith only [ht,mul_lt_mul_of_pos_right hd (by linarith [h.D.lo] : 0 < d),
    mul_lt_mul_of_pos_left hg (pow_pos h.D.pos 2)]

private lemma Strip.lowEdge {m x g b d r R S : ℝ} (h : Strip m x g b d r R S) :
    d^2-S^2*g < m := by
  let z := gapDepth codeM (2*Real.pi/3)
  have hm := codeM_spec.1
  obtain ⟨hz,hz',hzz,_⟩ := depth_rels hm
  change 0 < z at hz
  change z < 1 at hz'
  change (3*z^2-1)/2=codeM at hzz
  have h₀ : 0 < codeM := by linarith [hm.1]
  have h₁ : codeM^2 < m^2 := (sq_lt_sq₀ h₀.le (h₀.trans h.low).le).mpr h.low
  have hm' : m^2 < 1 := by nlinarith only [h.high,h₀,h.low]
  have ht : (1-m^2)*x^2 < (1-codeM^2)*0.5^2 := by
    have hx : x^2 < 0.5^2 := by nlinarith only [h.xl,h.xu]
    linarith only [mul_lt_mul_of_pos_left hx (by linarith : 0 < 1-m^2),h₁]
  have he : z = dep codeM 0.5 := by
    unfold z gapDepth
    rw [show 2*Real.pi/3/2=Real.pi/3 by ring,Real.cos_pi_div_three]
    norm_num [dep,den]
  have hden : 0 < den codeM 0.5 := by unfold den;linarith only [sq_nonneg codeM]
  have hz₁ : z * den codeM 0.5=(1-codeM^2)*0.5^2-codeM^2 := by
    rw [he,dep,div_mul_cancel₀ _ hden.ne']
  have hd : d < z := by
    apply lt_of_mul_lt_mul_right _ h.D.denpos.le
    have hh := h.D.eqn
    unfold den at hh hz₁ ⊢
    linarith only [hh,hz₁,mul_pos (sub_pos.mpr ht) (sub_pos.mpr hz'),
      mul_pos (sub_pos.mpr h₁) (by linarith : 0 < 1+z)]
  have hd' := (sq_lt_sq₀ (by linarith [h.D.lo] : 0 ≤ d) hz.le).mpr hd
  linarith only [hzz,h.low,hd',h.D.sq,mul_lt_mul_of_pos_left h.gl (pow_pos h.D.pos 2)]

private lemma farDiff {m x g b d r R S : ℝ} (h : Strip m x g b d r R S) :
    (-m*b-r*R-(-m*d+r*S*(4*x^3-3*x))) * den m x * den m g =
      4*m*(1-m^2)*(1-x^2)*(1-4*x^2)*((1-m^2)*x^2*g-m^2) := by
  calc
    _ = (-m*(b*den m g) - r*R*den m g)*den m x -
        (-m*(d*den m x) + r*S*den m x*(4*x^3-3*x))*den m g := by ring
    _ = _ := by
      rw [h.B.eqn,h.B.mixed,h.D.eqn,h.D.mixed,h.e]
      unfold den
      ring

private lemma farStrict {m x g b d r R S : ℝ} (h : Strip m x g b d r R S) :
    -m*d+r*S*(4*x^3-3*x) < -m*b-r*R ∧ -m*b-r*R < -0.75 := by
  have hm : 0.21 < m := by linarith [h.low,codeM_spec.1.1]
  have hm₁ : 0 < m := by linarith
  have hm₂ : m^2 < 0.05 := by nlinarith [h.high]
  have hx₁ : 0.24 < x^2 := by nlinarith [h.xl]
  have hx₂ : x^2 < 0.25 := by nlinarith [h.xl,h.xu]
  have ht : 0.22 < (1-m^2)*x^2 := by
    linarith only [mul_le_mul (by linarith : 0.95 ≤ 1-m^2) hx₁.le
      (by norm_num) (by linarith)]
  have hu : 0 < (1-m^2)*x^2*g-m^2 := by
    linarith only [hm₂, mul_le_mul ht.le h.gl.le (by norm_num) (by linarith)]
  constructor
  · apply sub_pos.mp
    apply pos_of_mul_pos_left _ h.D.denpos.le
    apply pos_of_mul_pos_left _ h.B.denpos.le
    rw [farDiff h]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by linarith))
      (by linarith)) (by linarith)) hu
  · have hb : 0.63 < b := h.B.lo
    have hk : 0.1323 ≤ m*b :=
      by linarith only [mul_le_mul hm.le hb.le (by norm_num) hm₁.le]
    have hr : 0.65 < r*R := by
      apply lt_of_mul_lt_mul_right _ (by linarith [h.gl] : 0 ≤ g)
      linarith only [h.B.join,h.gu,hm,hk]
    linarith only [hr,hk]

private def Fits (A : Fin 7 → ℝ) (n : ℕ) (y : ℝ) : Prop :=
  if h : n < 7 then y = A ⟨n,h⟩ else A 6 < y

private lemma labelsSep {G : Grid} {A : Fin 7 → ℝ} (hA : StrictMono A)
    (h : ∀ i j, Fits A (tags i j) (G i j)) : Separated G := by
  have hh : ∀ i j, tags i j ≤ 7 := by decide
  have lt (i j k l : Fin 7) (hij : tags i j < tags k l) : G i j < G k l := by
    have hu := hh k l
    have hi : tags i j < 7 := by omega
    have h₁ := h i j
    have h₂ := h k l
    rw [Fits,dite_eq_left hi] at h₁
    rw [h₁]
    by_cases hn : tags k l < 7
    · rw [Fits,dite_eq_left hn] at h₂
      rw [h₂]
      exact hA hij
    · rw [Fits,dite_eq_right hn] at h₂
      exact (hA.monotone (show (⟨tags i j,hi⟩:Fin 7) ≤ 6 by omega)).trans_lt h₂
  intro i j k l hne
  rcases hne.lt_or_gt with ha|ha
  · exact (lt i j k l ha).ne
  · exact (lt k l i j ha).ne'

private noncomputable def levels (m x g b d r R S : ℝ) : Fin 7 → ℝ :=
  ![-m*d+r*S*(4*x^3-3*x), -m*b-r*R,-b,-d,
    m^2-r^2*g,m^2+r^2*(2*g^2-1),d^2-S^2*g]

private lemma levelsStrict {m x g b d r R S : ℝ} (h : Strip m x g b d r R S) :
    StrictMono (levels m x g b d r R S) := by
  have hF := farStrict h
  have hm : 0.21 < m := by linarith [h.low,codeM_spec.1.1]
  have hr : 0.95 < r^2 := by nlinarith only [hm,h.high,h.rr]
  have hru : r^2 ≤ 1 := by linarith only [h.rr,sq_nonneg m]
  have hg : -0.5 < 2*g^2-1 ∧ 2*g^2-1 < -0.45 := by
    constructor <;> nlinarith only [h.gl,h.gu]
  have h₁ : m^2-r^2*g < m^2+r^2*(2*g^2-1) := by
    linarith only [mul_pos (by linarith : 0 < r^2)
      (by linarith [h.gl] : 0 < 2*g^2-1+g)]
  have h₂ : m^2+r^2*(2*g^2-1) < 0 := by
    have hb := mul_lt_mul_of_pos_left hg.2 (by linarith : 0 < r^2)
    nlinarith only [hb,hr,hm,h.high]
  have h₃ : 0 < d^2-S^2*g := by
    have hb := mul_le_mul_of_nonneg_left h.gu.le (sq_nonneg S)
    nlinarith only [hb,h.D.sq,h.D.lo]
  have h₄ : -d < m^2-r^2*g := by
    linarith only [h.D.lo,sq_nonneg m,mul_le_mul hru h.gu.le
      (by linarith [h.gl]) (by norm_num)]
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hF.1
  · exact hF.2.trans (neg_lt_neg h.B.hi)
  · exact neg_lt_neg h.polarSep
  · exact h₄
  · exact h₁
  · exact h₂.trans h₃

private noncomputable def fan (m b d φ : ℝ) : Points 7 :=
  ![xyz 0 0 1,polar m 0,polar (-b) (Real.pi-2*φ),polar m (2*Real.pi-4*φ),
    polar (-d) (2*Real.pi-3*φ),polar m (2*Real.pi-2*φ),polar (-d) (2*Real.pi-φ)]

private lemma fanEq (m v : ℝ) :
    let φ := Real.pi/3+v/2
    let x := Real.cos φ
    gapLine m (-v) = fan m (dep m (1-2*x^2)) (dep m x) φ := by
  let φ := Real.pi/3+v/2
  have h₁ : gapDepth m (2*Real.pi/3+2*(-v))=dep m (1-2*(Real.cos φ)^2) := by
    have hh : Real.cos ((2*Real.pi/3+2*(-v))/2) = 1-2*(Real.cos φ)^2 := by
      rw [show (2*Real.pi/3+2*(-v))/2=Real.pi-2*φ by unfold φ;ring,
        Real.cos_pi_sub,Real.cos_two_mul]
      ring
    unfold gapDepth
    rw [hh]
    rfl
  have h₂ : gapDepth m (2*Real.pi/3 + - -v)=dep m (Real.cos φ) := by
    have hh : (2*Real.pi/3 + - -v)/2=φ := by unfold φ;ring
    unfold gapDepth
    rw [hh]
    rfl
  let A := 2*Real.pi/3+2*(-v)
  let B := 2*Real.pi/3 + - -v
  have hA : A/2=Real.pi-2*φ := by unfold A φ;ring
  have hC : A=2*Real.pi-4*φ := by unfold A φ;ring
  have hE : A+B/2=2*Real.pi-3*φ := by unfold A B φ;ring
  have hF : A+B=2*Real.pi-2*φ := by unfold A B φ;ring
  have hJ : A+B+B/2=2*Real.pi-φ := by unfold A B φ;ring
  change (![xyz 0 0 1,polar m 0,polar (-(gapDepth m A)) (A/2),polar m A,
    polar (-(gapDepth m B)) (A+B/2),polar m (A+B),polar (-(gapDepth m B)) (A+B+B/2)] : Points 7) =
    ![xyz 0 0 1,polar m 0,polar (-(dep m (1-2*(Real.cos φ)^2))) (Real.pi-2*φ),
      polar m (2*Real.pi-4*φ),polar (-(dep m (Real.cos φ))) (2*Real.pi-3*φ),
      polar m (2*Real.pi-2*φ),polar (-(dep m (Real.cos φ))) (2*Real.pi-φ)]
  change gapDepth m A = _ at h₁
  change gapDepth m B = _ at h₂
  rw [h₁,h₂,hJ,hF,hE,hA,hC]

private lemma fanFits {m x g b d r R S φ : ℝ} (h : Strip m x g b d r R S)
    (hx : Real.cos φ=x) (hr : r = Real.sqrt (1-m^2)) (hR : R = Real.sqrt (1-b^2))
    (hS : S = Real.sqrt (1-d^2)) :
    ∀ i j, Fits (levels m x g b d r R S) (tags i j)
      ⟪fan m b d φ i,fan m b d φ j⟫ := by
  have hg : Real.cos (2*φ) = -g := by rw [Real.cos_two_mul,hx,h.e];ring
  have h4 : Real.cos (4*φ) = 2*g^2-1 := by
    rw [show 4*φ=2*(2*φ) by ring,Real.cos_two_mul,hg]
    ring
  have h3 : Real.cos (3*φ) = 4*x^3-3*x := by rw [Real.cos_three_mul,hx]
  have hb : -m*b+r*R*g=m := by linarith only [h.B.join]
  have hd : -m*d+r*S*x=m := by linarith only [h.D.join]
  have hcos (t : ℝ) : Real.cos (-2*Real.pi+t)=Real.cos t := by
    rw [show -2*Real.pi+t=-(2*Real.pi-t) by ring,Real.cos_neg,Real.cos_two_pi_sub]
  have hneg (t : ℝ) : Real.cos (-Real.pi+t)= -Real.cos t := by
    rw [show -Real.pi+t= -(Real.pi-t) by ring,Real.cos_neg,Real.cos_pi_sub]
  have hp (z a : ℝ) : ⟪xyz 0 0 1,polar z a⟫=z := by simp [polar,inner_xyz]
  have hgt := h.lowEdge
  have hu (i j : Fin 7) (hij : i<j) :
      Fits (levels m x g b d r R S) (tags i j) ⟪fan m b d φ i,fan m b d φ j⟫ := by
    rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases fin7_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hij
    · change d^2-S^2*g < ⟪xyz 0 0 1,polar m 0⟫
      rw [hp]
      exact hgt
    · change ⟪xyz 0 0 1,polar (-b) (Real.pi-2*φ)⟫ = -b
      rw [hp]
    · change d^2-S^2*g < ⟪xyz 0 0 1,polar m (2*Real.pi-4*φ)⟫
      rw [hp]
      exact hgt
    · change ⟪xyz 0 0 1,polar (-d) (2*Real.pi-3*φ)⟫ = -d
      rw [hp]
    · change d^2-S^2*g < ⟪xyz 0 0 1,polar m (2*Real.pi-2*φ)⟫
      rw [hp]
      exact hgt
    · change ⟪xyz 0 0 1,polar (-d) (2*Real.pi-φ)⟫ = -d
      rw [hp]
    · change d^2-S^2*g < ⟪polar m 0,polar (-b) (Real.pi-2*φ)⟫
      rw [polar_inner,show 0-(Real.pi-2*φ) = -Real.pi+2*φ by ring,hneg,hg]
      simp only [neg_sq,← hr,← hR]
      linarith only [hgt,hb]
    · change ⟪polar m 0,polar m (2*Real.pi-4*φ)⟫ = m^2+r^2*(2*g^2-1)
      rw [polar_inner,show 0-(2*Real.pi-4*φ) = -2*Real.pi+4*φ by ring,hcos,h4]
      simp only [← hr]
      ring
    · change ⟪polar m 0,polar (-d) (2*Real.pi-3*φ)⟫ = -m*d+r*S*(4*x^3-3*x)
      rw [polar_inner,show 0-(2*Real.pi-3*φ) = -2*Real.pi+3*φ by ring,hcos,h3]
      simp only [neg_sq,← hr,← hS]
      ring
    · change ⟪polar m 0,polar m (2*Real.pi-2*φ)⟫ = m^2-r^2*g
      rw [polar_inner,show 0-(2*Real.pi-2*φ) = -2*Real.pi+2*φ by ring,hcos,hg]
      simp only [← hr]
      ring
    · change d^2-S^2*g < ⟪polar m 0,polar (-d) (2*Real.pi-φ)⟫
      rw [polar_inner,show 0-(2*Real.pi-φ) = -2*Real.pi+φ by ring,hcos,hx]
      simp only [neg_sq,← hr,← hS]
      linarith only [hgt,hd]
    · change d^2-S^2*g < ⟪polar (-b) (Real.pi-2*φ),polar m (2*Real.pi-4*φ)⟫
      rw [polar_inner,show (Real.pi-2*φ)-(2*Real.pi-4*φ) = -Real.pi+2*φ by ring,hneg,hg]
      simp only [neg_sq,← hR,← hr]
      linarith only [hgt,hb]
    · change d^2-S^2*g < ⟪polar (-b) (Real.pi-2*φ),polar (-d) (2*Real.pi-3*φ)⟫
      rw [polar_inner,show (Real.pi-2*φ)-(2*Real.pi-3*φ) = -Real.pi+φ by ring,hneg,hx]
      simp only [neg_sq,← hR,← hS]
      linarith only [h.above]
    · change ⟪polar (-b) (Real.pi-2*φ),polar m (2*Real.pi-2*φ)⟫ = -m*b-r*R
      rw [polar_inner,show (Real.pi-2*φ)-(2*Real.pi-2*φ) = -Real.pi by ring,Real.cos_neg,Real.cos_pi]
      simp only [neg_sq,← hR,← hr]
      ring
    · change d^2-S^2*g < ⟪polar (-b) (Real.pi-2*φ),polar (-d) (2*Real.pi-φ)⟫
      rw [polar_inner,show (Real.pi-2*φ)-(2*Real.pi-φ) = -Real.pi+(-φ) by ring,hneg,Real.cos_neg,hx]
      simp only [neg_sq,← hR,← hS]
      linarith only [h.above]
    · change d^2-S^2*g < ⟪polar m (2*Real.pi-4*φ),polar (-d) (2*Real.pi-3*φ)⟫
      rw [polar_inner,show (2*Real.pi-4*φ)-(2*Real.pi-3*φ) = -φ by ring,Real.cos_neg,hx]
      simp only [neg_sq,← hr,← hS]
      linarith only [hgt,hd]
    · change ⟪polar m (2*Real.pi-4*φ),polar m (2*Real.pi-2*φ)⟫ = m^2-r^2*g
      rw [polar_inner,show (2*Real.pi-4*φ)-(2*Real.pi-2*φ) = -(2*φ) by ring,Real.cos_neg,hg]
      simp only [← hr]
      ring
    · change ⟪polar m (2*Real.pi-4*φ),polar (-d) (2*Real.pi-φ)⟫ = -m*d+r*S*(4*x^3-3*x)
      rw [polar_inner,show (2*Real.pi-4*φ)-(2*Real.pi-φ) = -(3*φ) by ring,Real.cos_neg,h3]
      simp only [neg_sq,← hr,← hS]
      ring
    · change d^2-S^2*g < ⟪polar (-d) (2*Real.pi-3*φ),polar m (2*Real.pi-2*φ)⟫
      rw [polar_inner,show (2*Real.pi-3*φ)-(2*Real.pi-2*φ) = -φ by ring,Real.cos_neg,hx]
      simp only [neg_sq,← hS,← hr]
      linarith only [hgt,hd]
    · change ⟪polar (-d) (2*Real.pi-3*φ),polar (-d) (2*Real.pi-φ)⟫ = d^2-S^2*g
      rw [polar_inner,show (2*Real.pi-3*φ)-(2*Real.pi-φ) = -(2*φ) by ring,Real.cos_neg,hg]
      simp only [neg_sq,← hS]
      ring
    · change d^2-S^2*g < ⟪polar m (2*Real.pi-2*φ),polar (-d) (2*Real.pi-φ)⟫
      rw [polar_inner,show (2*Real.pi-2*φ)-(2*Real.pi-φ) = -φ by ring,Real.cos_neg,hx]
      simp only [neg_sq,← hr,← hS]
      linarith only [hgt,hd]
  have hh (i : Fin 7) : ‖fan m b d φ i‖=1 := by
    have hm : m^2 ≤ 1 := by nlinarith only [h.rr,sq_nonneg r]
    have hb' : (-b)^2 ≤ 1 := by nlinarith only [h.B.sq,sq_nonneg R]
    have hd' : (-d)^2 ≤ 1 := by nlinarith only [h.D.sq,sq_nonneg S]
    rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact xyz_north_norm
    · exact polar_norm hm
    · exact polar_norm hb'
    · exact polar_norm hm
    · exact polar_norm hd'
    · exact polar_norm hm
    · exact polar_norm hd'
  intro i j
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact hu i j hij
  · have he : ∀ k, tags k k=7 := by decide
    rw [he,real_inner_self_eq_norm_sq,hh,one_pow]
    change d^2-S^2*g < 1
    exact hgt.trans (by linarith [h.high])
  · have he : ∀ k l, tags k l=tags l k := by decide
    rw [he i j,real_inner_comm]
    exact hu j i hij

-- At the coalesced configuration only the six representative minors are
-- tested; separation is proved independently on the punctured branch.
private lemma depT {l : Filter ℝ} {a b : ℝ → ℝ} {u v : ℝ}
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) (h : den u v ≠ 0) :
    Tendsto (fun z => dep (a z) (b z)) l (𝓝 (dep u v)) := by
  have hs : Tendsto (fun z => (1-(a z)^2)*(b z)^2) l (𝓝 ((1-u^2)*v^2)) :=
    (tendsto_const_nhds.sub (ha.pow 2)).mul (hb.pow 2)
  exact (hs.sub (ha.pow 2)).div (hs.add (ha.pow 2)) h

private lemma polarT {l : Filter ℝ} {z a : ℝ → ℝ} {z₀ a₀ : ℝ}
    (hz : Tendsto z l (𝓝 z₀)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun k => polar (z k) (a k)) l (𝓝 (polar z₀ a₀)) := by
  let r (t : ℝ) := Real.sqrt (1-t^2)
  have hr : Tendsto (fun k => r (z k)) l (𝓝 (r z₀)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (hz.pow 2))
  have hvec : Tendsto (fun k => (![r (z k) * Real.cos (a k),r (z k) * Real.sin (a k),z k] : Fin 3 → ℝ))
      l (𝓝 (![r z₀*Real.cos a₀,r z₀*Real.sin a₀,z₀] : Fin 3 → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hr.mul ((Real.continuous_cos.tendsto _).comp ha)
    · exact hr.mul ((Real.continuous_sin.tendsto _).comp ha)
    · exact hz
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp hvec

private lemma fanT {l : Filter ℝ} {m b d φ : ℝ → ℝ} {M B D F : ℝ}
    (hm : Tendsto m l (𝓝 M)) (hb : Tendsto b l (𝓝 B)) (hd : Tendsto d l (𝓝 D))
    (hf : Tendsto φ l (𝓝 F)) :
    Tendsto (fun k => fan (m k) (b k) (d k) (φ k)) l (𝓝 (fan M B D F)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tendsto_const_nhds
  · exact polarT hm tendsto_const_nhds
  · exact polarT hb.neg (tendsto_const_nhds.sub (hf.const_mul 2))
  · exact polarT hm (tendsto_const_nhds.sub (hf.const_mul 4))
  · exact polarT hd.neg (tendsto_const_nhds.sub (hf.const_mul 3))
  · exact polarT hm (tendsto_const_nhds.sub (hf.const_mul 2))
  · exact polarT hd.neg (tendsto_const_nhds.sub hf)

private lemma fanLimit {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ => gapLine (codeM+δ) (-w δ)) (𝓝[>] 0) (𝓝 optSeven) := by
  let φ := fun d => Real.pi/3+w d/2
  let x := fun d => Real.cos (φ d)
  let g := fun d => 1-2*(x d)^2
  let F : ℝ := Real.pi/3+(0:ℝ)/2
  let u := Real.cos F
  let v := 1-2*u^2
  let l := 𝓝[>] (0:ℝ)
  have hδ : Tendsto (fun d : ℝ => d) l (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun d : ℝ => codeM+d) l (𝓝 codeM) := by simpa using hδ.const_add codeM
  have hf : Tendsto φ l (𝓝 F) := (hw.div_const 2).const_add (Real.pi/3)
  have hx : Tendsto x l (𝓝 u) := (Real.continuous_cos.tendsto _).comp hf
  have hg : Tendsto g l (𝓝 v) := tendsto_const_nhds.sub ((hx.pow 2).const_mul 2)
  have hu : u=1/2 := by simp [u,F,Real.cos_pi_div_three]
  have hv : v=1/2 := by unfold v;rw [hu];norm_num
  have hden : den codeM (1/2) ≠ 0 := by unfold den;nlinarith [sq_nonneg codeM]
  have e : gapLine codeM (-0) = optSeven := by
    unfold gapLine optSeven;congr 1; funext i; fin_cases i <;> simp
  have hfun : (fun d => gapLine (codeM+d) (-w d)) =
      (fun d => fan (codeM+d) (dep (codeM+d) (g d)) (dep (codeM+d) (x d)) (φ d)) :=
    funext (fun d => fanEq (codeM+d) (w d))
  rw [hfun,← e,fanEq codeM 0]
  have dv : den codeM v ≠ 0 := by rw [hv];exact hden
  have du : den codeM u ≠ 0 := by rw [hu];exact hden
  exact fanT hm (depT hm hg dv) (depT hm hx du) hf

private lemma branchLocal {w : ℝ → ℝ} (hw : Tendsto (fun δ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL))
    (hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < w δ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), LocalRank (gram (gapLine (codeM+δ) (-w δ)) (Equiv.refl _)) := by
  have hδ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw₀ : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using hw.mul hδ)
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact div_mul_cancel₀ _ (show 0 < d from hd).ne'
  have hφ : Tendsto (fun d => Real.pi/3+w d/2) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi/3)) := by
    simpa using (hw₀.div_const 2).const_add (Real.pi/3)
  have hx : Tendsto (fun d => Real.cos (Real.pi/3+w d/2)) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    simpa only [Function.comp_def,Real.cos_pi_div_three] using (Real.continuous_cos.tendsto _).comp hφ
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), codeM+d < 0.22 := by
    have hsmall : ∀ᶠ u in 𝓝 (0:ℝ), u < 0.22-codeM :=
      isOpen_Iio.mem_nhds (by linarith [codeM_spec.1.2.1] : 0 < 0.22-codeM)
    filter_upwards [hδ.eventually hsmall] with t ht
    change t < 0.22-codeM at ht
    linarith only [ht]
  have hh : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ a, 0 < minor (gram (gapLine (codeM+d) (-w d)) (Equiv.refl _)) a :=
    eventually_all.mpr (fun a => (((contMinor (Equiv.refl _) a).tendsto _).comp (fanLimit hw₀)).eventually
      (isOpen_Ioi.mem_nhds (minorOpt a)))
  have xl : ∀ᶠ t in 𝓝 (1/2:ℝ), 0.49<t := isOpen_Ioi.mem_nhds (by norm_num : (0.49:ℝ)<1/2)
  have pu : ∀ᶠ t in 𝓝 (Real.pi/3), t < Real.pi :=
    isOpen_Iio.mem_nhds (by linarith [Real.pi_pos] : Real.pi/3 < Real.pi)
  filter_upwards [hh,hm,hpos,self_mem_nhdsWithin,hx.eventually xl,hφ.eventually pu]
    with d hminor hm hd hd' hx hφ
  change 0 < d at hd'
  change 0.49 < Real.cos (Real.pi/3+w d/2) at hx
  change Real.pi/3+w d/2 < Real.pi at hφ
  let φ := Real.pi/3+w d/2
  let x := Real.cos φ
  have hxu : x < 0.5 := by
    have h := Real.strictAntiOn_cos
      (show Real.pi/3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (show φ ∈ Set.Icc 0 Real.pi by unfold φ; constructor <;> linarith [Real.pi_pos])
      (show Real.pi/3 < φ by unfold φ; linarith)
    simpa only [show (0.5:ℝ) = 1/2 by norm_num,Real.cos_pi_div_three] using h
  have h := makeStrip (m := codeM+d) (x := x) (by linarith only [hd']) hm hx hxu
  refine ⟨?_,hminor⟩
  rw [fanEq]
  exact labelsSep (levelsStrict h) (fanFits h rfl rfl rfl rfl)

end M531Work
open M531Work

theorem verifiedM531 (hM527 : M527) (hM529 : M529) : M531 := by
  intro s c hs hs' hc
  obtain ⟨w,hw,hsite⟩ := hM527 s hs hs'
  have hr := branchLocal hw (hsite.mono (fun _ h => h.1))
  have hδ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have sm : ∀ᶠ t in 𝓝 (0:ℝ), t < 1-codeM := isOpen_Iio.mem_nhds (by linarith [codeM_spec.1.2.1] : 0 < 1-codeM)
  have hm := hδ.eventually sm
  filter_upwards [hsite,hr,hM529 s c hs hc,hm,self_mem_nhdsWithin] with d hsite hr hpen hm hd
  change 0 < d at hd
  change d < 1-codeM at hm
  have hW : MaxLe optSeven (codeM+d) :=
    fun i j hij => (codeCap.2 i j hij).trans (le_add_of_nonneg_right hd.le)
  have hf : Continuous (softExp s) := by unfold softExp; fun_prop
  have hh := eventuallyPenalty hf hc (by linarith only [hm] : codeM+d < 1) codeCap.1 hW Ready
    (fun X hX => readyOpen (readyShape hr ((hsite.2 X hX.1).mp hX).symm))
  filter_upwards [hpen,hh] with H hpen hready
  obtain ⟨X,hX,hT⟩ := hpen
  obtain ⟨σ,hσ⟩ := hready X hX.1.1
  exact ⟨X,hX,by simpa only [if_pos hs'] using hT,rankSix hX.1.1.1 hσ⟩

end Sphere.Proofs
