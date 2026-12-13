import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace

namespace M191Work

-- 北极与三个下环点的内积满足同一组线性方程。
private lemma pole_unique {r a b c m : ℝ} (hr : 0 < r) (hs : r < 1 / 2)
    (ha : r * (b + c) - a = m) (hb : r * (a + c) - b = m)
    (hc : r * (a + b) - c = m) :
    a = m / (2*r - 1) ∧ b = m / (2*r - 1) ∧ c = m / (2*r - 1) := by
  have hn : 1 + r ≠ 0 := by linarith
  have hab : a = b := by
    have h : (1 + r) * (a - b) = 0 := by linarith only [ha, hb]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
  have hac : a = c := by
    have h : (1 + r) * (a - c) = 0 := by linarith only [ha, hc]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
  rw [← hab, ← hac] at ha ⊢
  have h : a = m / (2*r - 1) := (eq_div_iff (by linarith : 2*r - 1 ≠ 0)).mpr
    (by linarith only [ha])
  exact ⟨h, h, h⟩

private structure Frame (X : Points 7) (r : ℝ) : Prop where
  upper1 : X 1 = r • (X 2 + X 6) - X 4
  upper3 : X 3 = r • (X 2 + X 4) - X 6
  upper5 : X 5 = r • (X 4 + X 6) - X 2
  pole2 : ⟪X 0, X 2⟫ = codeM / (2*r - 1)
  pole4 : ⟪X 0, X 4⟫ = codeM / (2*r - 1)
  pole6 : ⟪X 0, X 6⟫ = codeM / (2*r - 1)

private lemma recover (hM153 : M153) (hm : 0 < codeM) (hs : codeM < 1 / 3)
    {X : Points 7} (hX : Configuration X) (hp : sevenPattern X) :
    Frame X (2 * codeM / (1 + codeM)) := by
  let r := 2 * codeM / (1 + codeM)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hsmall : r < 1 / 2 := (div_lt_iff₀ (by linarith : 0 < 1 + codeM)).mpr (by linarith)
  have edge (i j : Fin 7) (hne : i ≠ j)
      (h : (i,j) ∈ sevenCodeEdges ∨ (j,i) ∈ sevenCodeEdges) : contact X codeM i j := by
    refine ⟨hne, ?_⟩
    rcases h with h | h
    · exact hp (i,j) h
    · rw [real_inner_comm]
      exact hp (j,i) h
  -- 两个下环点 i,k 的两个共邻点是剩下的下环点 j 和与它相对的上环点 l。
  have pair (i k j l : Fin 7) (hjl : j ≠ l) (hik : contact X codeM i k)
      (hij : contact X codeM i j) (hkj : contact X codeM k j)
      (hil : contact X codeM i l) (hkl : contact X codeM k l) :
      X l = r • (X i + X k) - X j := by
    have h := ((hM153 X codeM hX hm (by linarith) i k hik.1).2 j l hjl hij hkj hil hkl).1
    rw [hik.2, add_comm (X j) (X l)] at h
    exact eq_sub_of_add_eq h
  have u1 : X 1 = r • (X 2 + X 6) - X 4 := by
    apply pair 2 6 4 1 (by decide)
    all_goals apply edge <;> simp [sevenCodeEdges]
  have u3 : X 3 = r • (X 2 + X 4) - X 6 := by
    apply pair 2 4 6 3 (by decide)
    all_goals apply edge <;> simp [sevenCodeEdges]
  have u5 : X 5 = r • (X 4 + X 6) - X 2 := by
    apply pair 4 6 2 5 (by decide)
    all_goals apply edge <;> simp [sevenCodeEdges]
  have p1 : ⟪X 0, X 1⟫ = codeM := hp (0,1) (by simp [sevenCodeEdges])
  have p3 : ⟪X 0, X 3⟫ = codeM := hp (0,3) (by simp [sevenCodeEdges])
  have p5 : ⟪X 0, X 5⟫ = codeM := hp (0,5) (by simp [sevenCodeEdges])
  rw [u1, inner_sub_right, inner_smul_right, inner_add_right] at p1
  rw [u3, inner_sub_right, inner_smul_right, inner_add_right] at p3
  rw [u5, inner_sub_right, inner_smul_right, inner_add_right] at p5
  obtain ⟨h2, h4, h6⟩ := pole_unique hr hsmall p5 p1 p3
  exact ⟨u1, u3, u5, h2, h4, h6⟩

private def Base (i : Fin 7) : Prop := i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6

-- 对任意向量，已知它与北极、下环的内积，就能按相同系数恢复上环三项。
private lemma extend {X Y : Points 7} {r : ℝ} (f : Frame X r) (g : Frame Y r)
    (u v : E) (h : ∀ i, Base i → ⟪u, X i⟫ = ⟪v, Y i⟫) :
    ∀ i, ⟪u, X i⟫ = ⟪v, Y i⟫ := by
  have h2 := h 2 (by simp [Base])
  have h4 := h 4 (by simp [Base])
  have h6 := h 6 (by simp [Base])
  have cases7 : ∀ i : Fin 7, Base i ∨ i = 1 ∨ i = 3 ∨ i = 5 := by unfold Base; decide
  intro i
  rcases cases7 i with hi | rfl | rfl | rfl
  · exact h i hi
  · rw [f.upper1, g.upper1]
    simp only [inner_sub_right, inner_smul_right, inner_add_right, h2, h4, h6]
  · rw [f.upper3, g.upper3]
    simp only [inner_sub_right, inner_smul_right, inner_add_right, h2, h4, h6]
  · rw [f.upper5, g.upper5]
    simp only [inner_sub_right, inner_smul_right, inner_add_right, h2, h4, h6]

end M191Work
open M191Work

theorem verifiedM191 (hM517 : M517) (hM153 : M153) : M191 := by
  intro X Y hX hY pX pY
  have hm : 0 < codeM := by linarith only [hM517.1.1]
  have hs : codeM < 1 / 3 := by linarith only [hM517.1.2.1]
  have f := recover hM153 hm hs hX pX
  have g := recover hM153 hm hs hY pY
  have baseGram (i j : Fin 7) (hi : Base i) (hj : Base j) :
      ⟪X i, X j⟫ = ⟪Y i, Y j⟫ := by
    have diag (a : Fin 7) : ⟪X a, X a⟫ = ⟪Y a, Y a⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX.2, hY.2]
    have lower (a b : Fin 7) (he : (a,b) ∈ sevenCodeEdges) : ⟪X a, X b⟫ = ⟪Y a, Y b⟫ :=
      (pX (a,b) he).trans (pY (a,b) he).symm
    have h02 := f.pole2.trans g.pole2.symm
    have h04 := f.pole4.trans g.pole4.symm
    have h06 := f.pole6.trans g.pole6.symm
    have h24 := lower 2 4 (by simp [sevenCodeEdges])
    have h26 := lower 2 6 (by simp [sevenCodeEdges])
    have h46 := lower 4 6 (by simp [sevenCodeEdges])
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first
      | exact diag _
      | assumption
      | rwa [real_inner_comm (X _) (X _), real_inner_comm (Y _) (Y _)]
  -- 先扩充列，再借内积对称性扩充行，标号始终保持不变。
  intro i j
  refine extend f g (X i) (Y i) ?_ j
  intro k hk
  rw [real_inner_comm (X k) (X i), real_inner_comm (Y k) (Y i)]
  exact extend f g (X k) (Y k) (fun l hl => baseGram k l hk hl) i

end Sphere.Proofs
