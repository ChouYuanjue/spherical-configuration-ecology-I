import SphereWork.M816.Relation
import SphereWork.M816.Alg
import SphereWork.M816.Refl

/-!
# M816：合并

三个投影内积互异时，曲线给出的切向关系与 `G` 的凸性矛盾（`distinct_false`）。
否则两个内积相等，由 `refl_case` 得到与 `u` 垂直的第二镜面；按需要重排三对的次序。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

theorem distinct_false {e p1 p2 p3 u : E} {r h : ℝ} (H : Hyp e p1 p2 p3 u r) (hr : 0 < r)
    (hu1 : ‖u‖ = 1) (hrh : r ^ 2 + h ^ 2 = 1) (hY : Configuration (canon e p1 p2 p3 u h))
    {f g : ℝ → ℝ} (hfg : ∀ x, x < 1 → HasDerivAt f (g x) x)
    (hmono : StrictMonoOn g (Set.Iio 1)) (hconv : ConvexOn ℝ (Set.Iio 1) g)
    (hS : Stat f (canon e p1 p2 p3 u h) u) (d12 : ⟪p2, p3⟫ ≠ ⟪p1, p3⟫)
    (d13 : ⟪p2, p3⟫ ≠ ⟪p1, p2⟫) (d23 : ⟪p1, p3⟫ ≠ ⟪p1, p2⟫) : False := by
  obtain ⟨T1, T2, T3, hB, hT3, hC, hA⟩ := curve_relation H hu1 hrh hY hfg hS
  have hT3ne : T3 ≠ 0 := by
    rw [hT3]
    intro h0
    have : ⟪e, cross u p3⟫ = 0 := by linarith
    exact d12 (eq_of_perp H hr this).symm
  have hD := det_zero hA hB hC hT3ne
  obtain ⟨l1, l2, l3, l12p, l12m, l13p, l13m, l23p, l23m⟩ :=
    canon_lt H.huu H.heu H.h1u H.h2u H.h3u hY
  have he := e_eq H.hsum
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
  have w1 : 0 ≤ r ^ 2 + ⟪p2, p3⟫ := by
    have := real_inner_self_nonneg (x := p2 + p3)
    simp only [inner_add_left, inner_add_right, H.h22, H.h33, real_inner_comm p2 p3] at this
    linarith
  have w2 : 0 ≤ r ^ 2 + ⟪p1, p3⟫ := by
    have := real_inner_self_nonneg (x := p1 + p3)
    simp only [inner_add_left, inner_add_right, H.h11, H.h33, real_inner_comm p1 p3] at this
    linarith
  have w3 : 0 ≤ r ^ 2 + ⟪p1, p2⟫ := by
    have := real_inner_self_nonneg (x := p1 + p2)
    simp only [inner_add_left, inner_add_right, H.h11, H.h22, real_inner_comm p1 p2] at this
    linarith
  set u1 := ⟪p2, p3⟫
  set u2 := ⟪p1, p3⟫
  set u3 := ⟪p1, p2⟫
  set κ := 2 * (r ^ 2 + (u1 + u2 + u3)) with hκ
  set G : ℝ → ℝ := fun v => 2 * g (2 * v - κ) + g (v + h ^ 2) + g (v - h ^ 2) with hG
  have g1 : G u1 = 2 * g (-2 * (r ^ 2 + u3 + u2)) + g (u1 + h ^ 2) + g (u1 - h ^ 2) := by
    simp only [hG]; rw [show 2 * u1 - κ = -2 * (r ^ 2 + u3 + u2) by rw [hκ]; ring]
  have g2 : G u2 = 2 * g (-2 * (u3 + r ^ 2 + u1)) + g (u2 + h ^ 2) + g (u2 - h ^ 2) := by
    simp only [hG]; rw [show 2 * u2 - κ = -2 * (u3 + r ^ 2 + u1) by rw [hκ]; ring]
  have g3 : G u3 = 2 * g (-2 * (u2 + u1 + r ^ 2)) + g (u3 + h ^ 2) + g (u3 - h ^ 2) := by
    simp only [hG]; rw [show 2 * u3 - κ = -2 * (u2 + u1 + r ^ 2) by rw [hκ]; ring]
  have hQ := D_eq_Q G (r ^ 2) u1 u2 u3
  rw [g1, g2, g3] at hQ
  have hQ0 : Qv G (r ^ 2) u1 u2 u3 = 0 := by linarith
  exact Qv_ne (κ := κ) hmono hconv (sq_nonneg h)
    (by rw [hκ]; linarith) (by rw [hκ]; linarith) (by rw [hκ]; linarith)
    l23p l13p l12p w1 w2 w3 d12 d13 d23 hQ0

/-! ## 重排三对 -/

theorem range_132 (e p1 p2 p3 u : E) (h : ℝ) :
    Set.range (canon e p1 p3 p2 u h) = Set.range (canon e p1 p2 p3 u h) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, canon, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.exists_fin_zero]
  constructor <;> rintro (h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0) <;>
    first
    | exact absurd h0 id
    | (rw [← h0]; simp)

theorem range_231 (e p1 p2 p3 u : E) (h : ℝ) :
    Set.range (canon e p2 p3 p1 u h) = Set.range (canon e p1 p2 p3 u h) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, canon, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.exists_fin_zero]
  constructor <;> rintro (h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0) <;>
    first
    | exact absurd h0 id
    | (rw [← h0]; simp)

/-- 三对的循环重排作为下标置换。 -/
def cyc : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective ![0, 3, 4, 5, 6, 1, 2] (by decide)

theorem canon_cyc (e p1 p2 p3 u : E) (h : ℝ) :
    canon e p1 p2 p3 u h ∘ cyc = canon e p2 p3 p1 u h := by
  funext i
  fin_cases i <;> rfl

theorem mirror_of_range {Z W : Points 7} (hr : Set.range Z = Set.range W) {v : E}
    (hv : Mirror Z v) : Mirror W v := by
  refine ⟨hv.1, ?_⟩
  unfold Preserves
  rw [← hr]
  exact hv.2

end Sphere.Work.M816
