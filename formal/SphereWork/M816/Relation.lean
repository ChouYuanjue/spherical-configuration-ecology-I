import SphereWork.M816.CurveDeriv

/-!
# M816：沿曲线求导

记 `uₖ` 为投影内积（`u₁ = ⟪p₂, p₃⟫` 等），`Tₖ` 为它们沿曲线的导数。
内积和不变给 `ΣTₖ = 0`，平面 Gram 行列式恒为零给 `Σ dₖ Tₖ = 0`（`dₖ` 为行列式的偏导数），
`u₃ = N/2 - r²` 给 `T₃ = ⟪e, u × p₃⟫/2`。能量写成 `uₖ` 的函数后，驻定前提给
`Σ Gₖ Tₖ = 0`，其中 `Gₖ = 2 g(⟪e, pₖ⟫) + g(uₖ + h²) + g(uₖ - h²)`，`g` 为势的导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

theorem inner_lt_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) : ⟪x, y⟫ < 1 := by
  have h := real_inner_self_pos.mpr (sub_ne_zero.mpr hxy)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hx, hy, real_inner_comm x y] at h
  linarith

/-- 构型中不同点的内积小于一，给出求导所需的范围。 -/
theorem canon_lt {e p1 p2 p3 u : E} {h : ℝ} (huu : ⟪u, u⟫ = 1) (he : ⟪e, u⟫ = 0)
    (h1 : ⟪p1, u⟫ = 0) (h2 : ⟪p2, u⟫ = 0) (h3 : ⟪p3, u⟫ = 0)
    (hY : Configuration (canon e p1 p2 p3 u h)) :
    ⟪e, p1⟫ < 1 ∧ ⟪e, p2⟫ < 1 ∧ ⟪e, p3⟫ < 1 ∧ ⟪p1, p2⟫ + h ^ 2 < 1 ∧ ⟪p1, p2⟫ - h ^ 2 < 1 ∧
      ⟪p1, p3⟫ + h ^ 2 < 1 ∧ ⟪p1, p3⟫ - h ^ 2 < 1 ∧ ⟪p2, p3⟫ + h ^ 2 < 1 ∧
      ⟪p2, p3⟫ - h ^ 2 < 1 := by
  have L : ∀ i j : Fin 7, i ≠ j →
      ⟪canon e p1 p2 p3 u h i, canon e p1 p2 p3 u h j⟫ < 1 := fun i j hij =>
    inner_lt_one (hY.2 i) (hY.2 j) (fun hh => hij (hY.1 hh))
  have l01 := L 0 1 (by decide)
  have l03 := L 0 3 (by decide)
  have l05 := L 0 5 (by decide)
  have l13 := L 1 3 (by decide)
  have l14 := L 1 4 (by decide)
  have l15 := L 1 5 (by decide)
  have l16 := L 1 6 (by decide)
  have l35 := L 3 5 (by decide)
  have l36 := L 3 6 (by decide)
  simp only [canon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_e_pm he] at l01 l03 l05
  simp only [canon, Matrix.cons_val_one, Matrix.cons_val, inner_pm huu h1 h2,
    inner_pm huu h1 h3, inner_pm huu h2 h3] at l13 l14 l15 l16 l35 l36
  refine ⟨l01, l03, l05, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

section rel

variable {e p1 p2 p3 u : E} {r : ℝ}

def U1f (e p1 p2 p3 u : E) (r t : ℝ) : ℝ :=
  ⟪P2t (lamOf p1 p2 u) r e u p3 t, P3t u p3 t⟫
def U2f (e p1 p2 p3 u : E) (r t : ℝ) : ℝ :=
  ⟪P1t (lamOf p1 p2 u) r e u p3 t, P3t u p3 t⟫
def U3f (e p1 p2 p3 u : E) (r t : ℝ) : ℝ :=
  ⟪P1t (lamOf p1 p2 u) r e u p3 t, P2t (lamOf p1 p2 u) r e u p3 t⟫

theorem U_zero (H : Hyp e p1 p2 p3 u r) :
    U1f e p1 p2 p3 u r 0 = ⟪p2, p3⟫ ∧ U2f e p1 p2 p3 u r 0 = ⟪p1, p3⟫ ∧
      U3f e p1 p2 p3 u r 0 = ⟪p1, p2⟫ := by
  simp only [U1f, U2f, U3f, P1t_zero H, P2t_zero H, P3t_zero, and_self]

theorem hasDerivAt_U (H : Hyp e p1 p2 p3 u r) :
    HasDerivAt (U1f e p1 p2 p3 u r) (deriv (U1f e p1 p2 p3 u r) 0) 0 ∧
      HasDerivAt (U2f e p1 p2 p3 u r) (deriv (U2f e p1 p2 p3 u r) 0) 0 ∧
      HasDerivAt (U3f e p1 p2 p3 u r) (deriv (U3f e p1 p2 p3 u r) 0) 0 := by
  have d1 := diff_P1t H (lamOf p1 p2 u)
  have d2 := diff_P2t H (lamOf p1 p2 u)
  have d3 := diff_P3t (u := u) (p3 := p3) 0
  refine ⟨?_, ?_, ?_⟩
  · exact (show DifferentiableAt ℝ (U1f e p1 p2 p3 u r) 0 from d2.inner ℝ d3).hasDerivAt
  · exact (show DifferentiableAt ℝ (U2f e p1 p2 p3 u r) 0 from d1.inner ℝ d3).hasDerivAt
  · exact (show DifferentiableAt ℝ (U3f e p1 p2 p3 u r) 0 from d1.inner ℝ d2).hasDerivAt

/-- 内积和、平面 Gram 行列式与 `u₃ = N/2 - r²` 在零附近成立。 -/
theorem ev_U (H : Hyp e p1 p2 p3 u r) : ∀ᶠ t in 𝓝 (0 : ℝ),
    U1f e p1 p2 p3 u r t + U2f e p1 p2 p3 u r t + U3f e p1 p2 p3 u r t =
        (1 / 4 - 3 * r ^ 2) / 2 ∧
      2 * (U3f e p1 p2 p3 u r t * U1f e p1 p2 p3 u r t * U2f e p1 p2 p3 u r t) -
          r ^ 2 * (U1f e p1 p2 p3 u r t * U1f e p1 p2 p3 u r t) -
          r ^ 2 * (U2f e p1 p2 p3 u r t * U2f e p1 p2 p3 u r t) -
          r ^ 2 * (U3f e p1 p2 p3 u r t * U3f e p1 p2 p3 u r t) = -(r ^ 2 * r ^ 2 * r ^ 2) ∧
      U3f e p1 p2 p3 u r t = Nt e u p3 t / 2 - r ^ 2 := by
  filter_upwards [ev_inner H] with t ⟨n1, n2, n12⟩
  have n3 := P3t_norm H t
  have hu := P12t_u H (lamOf p1 p2 u) t
  set P1 := P1t (lamOf p1 p2 u) r e u p3 t
  set P2 := P2t (lamOf p1 p2 u) r e u p3 t
  set P3 := P3t u p3 t
  have hsum : P1 + P2 + P3 = (-(1 / 2 : ℝ)) • e := Psum _ t
  have hss : ⟪P1 + P2 + P3, P1 + P2 + P3⟫ = 1 / 4 := by
    rw [hsum, real_inner_smul_left, real_inner_smul_right, H.hee]; norm_num
  have hg := gram_planar H.huu hu.1 hu.2 (P3t_u H t)
  simp only [U1f, U2f, U3f]
  refine ⟨?_, ?_, n12⟩
  · have hexp : ⟪P1 + P2 + P3, P1 + P2 + P3⟫ =
        ⟪P1, P1⟫ + ⟪P2, P2⟫ + ⟪P3, P3⟫ + 2 * (⟪P2, P3⟫ + ⟪P1, P3⟫ + ⟪P1, P2⟫) := by
      simp only [inner_add_left, inner_add_right, real_inner_comm P1 P2, real_inner_comm P1 P3,
        real_inner_comm P2 P3]
      ring
    rw [hexp, n1, n2, n3] at hss
    linarith
  · rw [n1, n2, n3] at hg
    linear_combination hg

/-- 沿曲线的三个切向关系。 -/
theorem tangent_rel (H : Hyp e p1 p2 p3 u r) :
    deriv (U1f e p1 p2 p3 u r) 0 + deriv (U2f e p1 p2 p3 u r) 0 +
        deriv (U3f e p1 p2 p3 u r) 0 = 0 ∧
      (2 * ⟪p1, p3⟫ * ⟪p1, p2⟫ - 2 * r ^ 2 * ⟪p2, p3⟫) * deriv (U1f e p1 p2 p3 u r) 0 +
        (2 * ⟪p2, p3⟫ * ⟪p1, p2⟫ - 2 * r ^ 2 * ⟪p1, p3⟫) * deriv (U2f e p1 p2 p3 u r) 0 +
        (2 * ⟪p2, p3⟫ * ⟪p1, p3⟫ - 2 * r ^ 2 * ⟪p1, p2⟫) * deriv (U3f e p1 p2 p3 u r) 0 = 0 ∧
      deriv (U3f e p1 p2 p3 u r) 0 = ⟪e, cross u p3⟫ / 2 := by
  obtain ⟨hU1, hU2, hU3⟩ := hasDerivAt_U H
  obtain ⟨z1, z2, z3⟩ := U_zero H
  refine ⟨?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun t => U1f e p1 p2 p3 u r t + U2f e p1 p2 p3 u r t +
        U3f e p1 p2 p3 u r t) 0 0 :=
      (hasDerivAt_const (0 : ℝ) ((1 / 4 - 3 * r ^ 2) / 2)).congr_of_eventuallyEq
        ((ev_U H).mono fun t ht => ht.1)
    exact ((hU1.add hU2).add hU3).unique hc
  · have hc : HasDerivAt (fun t => 2 * (U3f e p1 p2 p3 u r t * U1f e p1 p2 p3 u r t *
        U2f e p1 p2 p3 u r t) - r ^ 2 * (U1f e p1 p2 p3 u r t * U1f e p1 p2 p3 u r t) -
        r ^ 2 * (U2f e p1 p2 p3 u r t * U2f e p1 p2 p3 u r t) -
        r ^ 2 * (U3f e p1 p2 p3 u r t * U3f e p1 p2 p3 u r t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (-(r ^ 2 * r ^ 2 * r ^ 2))).congr_of_eventuallyEq
        ((ev_U H).mono fun t ht => ht.2.1)
    have hd := (((((hU3.mul hU1).mul hU2).const_mul 2).sub ((hU1.mul hU1).const_mul (r ^ 2))).sub
      ((hU2.mul hU2).const_mul (r ^ 2))).sub ((hU3.mul hU3).const_mul (r ^ 2))
    have := hd.unique hc
    simp only [Pi.mul_apply] at this
    rw [z1, z2, z3] at this
    linear_combination this
  · have hN := ((hasDerivAt_Nt H).div_const 2).sub_const (r ^ 2)
    have hc : HasDerivAt (U3f e p1 p2 p3 u r) (⟪e, cross u p3⟫ / 2) 0 :=
      hN.congr_of_eventuallyEq ((ev_U H).mono fun t ht => ht.2.2)
    exact hU3.unique hc

/-- 能量写成三个投影内积的函数。 -/
def Phi (f : ℝ → ℝ) (r h a b c : ℝ) : ℝ :=
  2 * f (-2 * (r ^ 2 + c + b)) + 2 * f (-2 * (c + r ^ 2 + a)) + 2 * f (-2 * (b + a + r ^ 2)) +
    f (r ^ 2 - h ^ 2) + f (r ^ 2 - h ^ 2) + f (r ^ 2 - h ^ 2) +
    2 * (f (c + h ^ 2) + f (c - h ^ 2)) + 2 * (f (b + h ^ 2) + f (b - h ^ 2)) +
    2 * (f (a + h ^ 2) + f (a - h ^ 2))

theorem energy_ev (H : Hyp e p1 p2 p3 u r) (f : ℝ → ℝ) (h : ℝ) :
    (fun t => Phi f r h (U1f e p1 p2 p3 u r t) (U2f e p1 p2 p3 u r t) (U3f e p1 p2 p3 u r t))
      =ᶠ[𝓝 0] fun t => Energy (dot f) (curve e p1 p2 p3 u r h t) := by
  filter_upwards [ev_inner H] with t ⟨n1, n2, _⟩
  have n3 := P3t_norm H t
  have hu := P12t_u H (lamOf p1 p2 u) t
  set P1 := P1t (lamOf p1 p2 u) r e u p3 t with hP1
  set P2 := P2t (lamOf p1 p2 u) r e u p3 t with hP2
  set P3 := P3t u p3 t with hP3
  have hex : ∀ x : E, ⟪e, x⟫ = -2 * ⟪P1 + P2 + P3, x⟫ := fun x => by
    rw [hP1, hP2, hP3, Psum, real_inner_smul_left]; ring
  have e1 : ⟪e, P1⟫ = -2 * (r ^ 2 + ⟪P1, P2⟫ + ⟪P1, P3⟫) := by
    rw [hex]; simp only [inner_add_left, n1, real_inner_comm P1 P2, real_inner_comm P1 P3]
  have e2 : ⟪e, P2⟫ = -2 * (⟪P1, P2⟫ + r ^ 2 + ⟪P2, P3⟫) := by
    rw [hex]; simp only [inner_add_left, n2, real_inner_comm P2 P3]
  have e3 : ⟪e, P3⟫ = -2 * (⟪P1, P3⟫ + ⟪P2, P3⟫ + r ^ 2) := by
    rw [hex]; simp only [inner_add_left, n3]
  show Phi f r h ⟪P2, P3⟫ ⟪P1, P3⟫ ⟪P1, P2⟫ = Energy (dot f) (canon e P1 P2 P3 u h)
  rw [energy_canon f h H.huu H.heu hu.1 hu.2 (P3t_u H t), e1, e2, e3, n1, n2, n3]
  rfl

end rel

/-- 势在三个内积处可导时，`Phi` 沿曲线的导数。 -/
theorem hasDerivAt_Phi {f g : ℝ → ℝ} {r h : ℝ} {a b c : ℝ → ℝ} {A B C : ℝ}
    (hfg : ∀ x, x < 1 → HasDerivAt f (g x) x) (ha : HasDerivAt a A 0) (hb : HasDerivAt b B 0)
    (hc : HasDerivAt c C 0) (l1 : -2 * (r ^ 2 + c 0 + b 0) < 1)
    (l2 : -2 * (c 0 + r ^ 2 + a 0) < 1) (l3 : -2 * (b 0 + a 0 + r ^ 2) < 1)
    (lcp : c 0 + h ^ 2 < 1) (lcm : c 0 - h ^ 2 < 1) (lbp : b 0 + h ^ 2 < 1)
    (lbm : b 0 - h ^ 2 < 1) (lap : a 0 + h ^ 2 < 1) (lam : a 0 - h ^ 2 < 1) :
    HasDerivAt (fun t => Phi f r h (a t) (b t) (c t))
      (2 * (g (-2 * (r ^ 2 + c 0 + b 0)) * (-2 * (C + B))) +
        2 * (g (-2 * (c 0 + r ^ 2 + a 0)) * (-2 * (C + A))) +
        2 * (g (-2 * (b 0 + a 0 + r ^ 2)) * (-2 * (B + A))) + 0 + 0 + 0 +
        2 * (g (c 0 + h ^ 2) * C + g (c 0 - h ^ 2) * C) +
        2 * (g (b 0 + h ^ 2) * B + g (b 0 - h ^ 2) * B) +
        2 * (g (a 0 + h ^ 2) * A + g (a 0 - h ^ 2) * A)) 0 := by
  have i1 : HasDerivAt (fun t => -2 * (r ^ 2 + c t + b t)) (-2 * (C + B)) 0 :=
    ((hc.const_add (r ^ 2)).add hb).const_mul (-2)
  have i2 : HasDerivAt (fun t => -2 * (c t + r ^ 2 + a t)) (-2 * (C + A)) 0 :=
    ((hc.add_const (r ^ 2)).add ha).const_mul (-2)
  have i3 : HasDerivAt (fun t => -2 * (b t + a t + r ^ 2)) (-2 * (B + A)) 0 :=
    ((hb.add ha).add_const (r ^ 2)).const_mul (-2)
  have j1 : HasDerivAt (fun t => f (-2 * (r ^ 2 + c t + b t)))
      (g (-2 * (r ^ 2 + c 0 + b 0)) * (-2 * (C + B))) 0 := HasDerivAt.comp (0 : ℝ) (hfg _ l1) i1
  have j2 : HasDerivAt (fun t => f (-2 * (c t + r ^ 2 + a t)))
      (g (-2 * (c 0 + r ^ 2 + a 0)) * (-2 * (C + A))) 0 := HasDerivAt.comp (0 : ℝ) (hfg _ l2) i2
  have j3 : HasDerivAt (fun t => f (-2 * (b t + a t + r ^ 2)))
      (g (-2 * (b 0 + a 0 + r ^ 2)) * (-2 * (B + A))) 0 := HasDerivAt.comp (0 : ℝ) (hfg _ l3) i3
  have pm : ∀ (q : ℝ → ℝ) (Q : ℝ), HasDerivAt q Q 0 → q 0 + h ^ 2 < 1 → q 0 - h ^ 2 < 1 →
      HasDerivAt (fun t => f (q t + h ^ 2) + f (q t - h ^ 2))
        (g (q 0 + h ^ 2) * Q + g (q 0 - h ^ 2) * Q) 0 := by
    intro q Q hq hp hm
    have e1 : HasDerivAt (fun t => f (q t + h ^ 2)) (g (q 0 + h ^ 2) * Q) 0 :=
      HasDerivAt.comp (0 : ℝ) (hfg _ hp) (hq.add_const (h ^ 2))
    have e2 : HasDerivAt (fun t => f (q t - h ^ 2)) (g (q 0 - h ^ 2) * Q) 0 :=
      HasDerivAt.comp (0 : ℝ) (hfg _ hm) (hq.sub_const (h ^ 2))
    exact e1.add e2
  have k := hasDerivAt_const (0 : ℝ) (f (r ^ 2 - h ^ 2))
  have t1 := j1.const_mul (2 : ℝ)
  have t2 := j2.const_mul (2 : ℝ)
  have t3 := j3.const_mul (2 : ℝ)
  have t7 := (pm c C hc lcp lcm).const_mul (2 : ℝ)
  have t8 := (pm b B hb lbp lbm).const_mul (2 : ℝ)
  have t9 := (pm a A ha lap lam).const_mul (2 : ℝ)
  exact (((((((t1.add t2).add t3).add k).add k).add k).add t7).add t8).add t9

section rel2

variable {e p1 p2 p3 u : E} {r : ℝ}

theorem curve_relation (H : Hyp e p1 p2 p3 u r) {h : ℝ} (hu1 : ‖u‖ = 1)
    (hrh : r ^ 2 + h ^ 2 = 1) (hY : Configuration (canon e p1 p2 p3 u h)) {f g : ℝ → ℝ}
    (hfg : ∀ x, x < 1 → HasDerivAt f (g x) x) (hS : Stat f (canon e p1 p2 p3 u h) u) :
    ∃ T1 T2 T3 : ℝ, T1 + T2 + T3 = 0 ∧ T3 = ⟪e, cross u p3⟫ / 2 ∧
      (2 * ⟪p1, p3⟫ * ⟪p1, p2⟫ - 2 * r ^ 2 * ⟪p2, p3⟫) * T1 +
        (2 * ⟪p2, p3⟫ * ⟪p1, p2⟫ - 2 * r ^ 2 * ⟪p1, p3⟫) * T2 +
        (2 * ⟪p2, p3⟫ * ⟪p1, p3⟫ - 2 * r ^ 2 * ⟪p1, p2⟫) * T3 = 0 ∧
      (2 * g (-2 * (r ^ 2 + ⟪p1, p2⟫ + ⟪p1, p3⟫)) + g (⟪p2, p3⟫ + h ^ 2) +
          g (⟪p2, p3⟫ - h ^ 2)) * T1 +
        (2 * g (-2 * (⟪p1, p2⟫ + r ^ 2 + ⟪p2, p3⟫)) + g (⟪p1, p3⟫ + h ^ 2) +
          g (⟪p1, p3⟫ - h ^ 2)) * T2 +
        (2 * g (-2 * (⟪p1, p3⟫ + ⟪p2, p3⟫ + r ^ 2)) + g (⟪p1, p2⟫ + h ^ 2) +
          g (⟪p1, p2⟫ - h ^ 2)) * T3 = 0 := by
  obtain ⟨hU1, hU2, hU3⟩ := hasDerivAt_U H
  obtain ⟨z1, z2, z3⟩ := U_zero H
  obtain ⟨hsumT, hgram, hT3⟩ := tangent_rel H
  refine ⟨_, _, _, hsumT, hT3, hgram, ?_⟩
  -- 能量
  obtain ⟨l1, l2, l3, l12p, l12m, l13p, l13m, l23p, l23m⟩ :=
    canon_lt H.huu H.heu H.h1u H.h2u H.h3u hY
  have he : e = (-2 : ℝ) • (p1 + p2 + p3) := by
    rw [eq_neg_of_add_eq_zero_left H.hsum]; module
  have a1 : ⟪e, p1⟫ = -2 * (r ^ 2 + ⟪p1, p2⟫ + ⟪p1, p3⟫) := by
    rw [he]
    simp only [real_inner_smul_left, inner_add_left, H.h11, real_inner_comm p1 p2,
      real_inner_comm p1 p3]
  have a2 : ⟪e, p2⟫ = -2 * (⟪p1, p2⟫ + r ^ 2 + ⟪p2, p3⟫) := by
    rw [he]
    simp only [real_inner_smul_left, inner_add_left, H.h22, real_inner_comm p2 p3]
  have a3 : ⟪e, p3⟫ = -2 * (⟪p1, p3⟫ + ⟪p2, p3⟫ + r ^ 2) := by
    rw [he]
    simp only [real_inner_smul_left, inner_add_left, H.h33]
  rw [a1, ← z2, ← z3] at l1
  rw [a2, ← z1, ← z3] at l2
  rw [a3, ← z1, ← z2] at l3
  rw [← z3] at l12p l12m
  rw [← z2] at l13p l13m
  rw [← z1] at l23p l23m
  have hdE := (curve_stat H hu1 hrh hY hS).congr_of_eventuallyEq (energy_ev H f h)
  have hd := hasDerivAt_Phi hfg hU1 hU2 hU3 l1 l2 l3 l12p l12m l13p l13m l23p l23m
  have hD := hd.unique hdE
  rw [z1, z2, z3] at hD
  linear_combination (1 / 2 : ℝ) * hD + 2 * (g (-2 * (r ^ 2 + ⟪p1, p2⟫ + ⟪p1, p3⟫)) +
    g (-2 * (⟪p1, p2⟫ + r ^ 2 + ⟪p2, p3⟫)) + g (-2 * (⟪p1, p3⟫ + ⟪p2, p3⟫ + r ^ 2))) * hsumT

end rel2

end Sphere.Work.M816
