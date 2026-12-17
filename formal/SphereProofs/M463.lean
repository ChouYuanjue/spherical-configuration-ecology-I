import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereWork.M463.Orbits
import SphereWork.M463.Kernel

/-!
# M463 单一半转轴的反向扩张

把保向部分转成标准的 `C2 = {id, hz}`。每个反向元素与 `hz` 交换，按水平块与竖直分量
分成竖直镜面和翻转竖直轴两类。竖直镜面给出 `C2v`。翻转竖直轴时七点由奇偶性排除；
八点时其平方为恒等则出现中心反演，与 M437 矛盾，平方为半转则完整群为四重旋转反射群，
与 M457 矛盾。没有反向元素时按竖直轴上的点数列出轨道。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M463

theorem verifiedM463 (hM457 : M457) (hM126 : M126) (hM202 : M202) (hM437 : M437)
    (hM201 : M201) : M463 := by
  constructor
  · rintro X hr ⟨Q, hQ⟩
    have hY : Realizable (fun i => Q (X i)) := rotate Q hr
    have hc : Configuration (fun i => Q (X i)) := by obtain ⟨_, _, h⟩ := hY; exact h.1
    rcases classify hQ with hg | ⟨U, hu, du, hg⟩
    · exact Or.inl ⟨⟨Q, hg⟩, transport_sizes Q (seven_sizes hc hg)⟩
    · obtain ⟨a, c, s, ε, hac, -, hε, hd, hU⟩ := block U (commutes hQ U hu)
      rw [hd] at du
      rcases hε with rfl | rfl
      · have hs : s = -1 := by linarith
        subst hs
        obtain ⟨P, hP⟩ := to_C2v U hg a c hac fun x => by
          rw [hU]; apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
        exact Or.inr ⟨Q.trans P, hP⟩
      · have hs : s = 1 := by linarith
        subst hs
        exfalso
        refine seven_flip hc hQ U hu fun x h0 h1 => ?_
        rw [hU]
        apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.neg_apply, h0, h1] <;>
          ring
  · rintro X hr ⟨Q, hQ⟩
    have hX : Configuration X := by obtain ⟨_, _, h⟩ := hr; exact h.1
    have hY : Realizable (fun i => Q (X i)) := rotate Q hr
    have hc : Configuration (fun i => Q (X i)) := by obtain ⟨_, _, h⟩ := hY; exact h.1
    have hn := hM437.2 _ hY
    rcases classify hQ with hg | ⟨U, hu, du, hg⟩
    · exact Or.inl ⟨⟨Q, hg⟩, transport_sizes Q (eight_sizes hc hn hg)⟩
    · obtain ⟨a, c, s, ε, hac, -, hε, hd, hU⟩ := block U (commutes hQ U hu)
      rw [hd] at du
      rcases hε with rfl | rfl
      · have hs : s = -1 := by linarith
        subst hs
        obtain ⟨P, hP⟩ := to_C2v U hg a c hac fun x => by
          rw [hU]; apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
        exact Or.inr ⟨Q.trans P, hP⟩
      · have hs : s = 1 := by linarith
        subst hs
        exfalso
        have hU' (x : E) : U x = xyz (a * x 0 - c * x 1) (c * x 0 + a * x 1) (-x 2) := by
          rw [hU]; apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
        rcases square_cases hQ U hu a c hac hU' with ⟨hc0, ha | ha⟩ | ⟨ha0, hc1 | hc1⟩
        · -- 水平面反射：与半转相乘得到中心反演
          subst hc0; subst ha
          apply hn
          refine neg_opposite hc ?_ 0
          have e : (fun x : E => -x) = hz ∘ U := by
            funext x
            change -x = hz (U x)
            rw [hU']
            apply ext3 <;>
              simp only [hz, xyz_apply0, xyz_apply1, xyz_apply2, PiLp.neg_apply] <;> ring
          rw [e]
          exact pres_comp (hz_pres hQ) hu
        · -- 中心反演本身
          subst hc0; subst ha
          apply hn
          refine neg_opposite hc ?_ 0
          have e : (fun x : E => -x) = U := by
            funext x
            rw [hU']
            apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.neg_apply] <;> ring
          rw [e]
          exact hu
        · -- 四重旋转反射
          subst ha0; subst hc1
          have e1 : (U : E → E) = t1 := by
            funext x
            rw [hU']
            apply ext3 <;> simp only [t1, xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
          have e3 : hz ∘ t1 = t3 := by
            funext x
            apply ext3 <;>
              simp only [Function.comp, hz, t1, t3, xyz_apply0, xyz_apply1, xyz_apply2, neg_neg]
          have hfull : FullGroup (fun i => Q (X i)) = improper4 := by
            rw [hg, e1, e3, standard_improper4]
          obtain ⟨g, hgv, hst⟩ := stationary_of_realizable hM126 hM201 hM202 hr
          exact (hM457 g ⟨g, hgv, Set.eqOn_refl g _⟩).1 X hX hst ⟨Q, hfull⟩
        · -- 反向的四重旋转反射
          subst ha0; subst hc1
          have e3 : (U : E → E) = t3 := by
            funext x
            rw [hU']
            apply ext3 <;> simp only [t3, xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
          have e1 : hz ∘ t3 = t1 := by
            funext x
            apply ext3 <;>
              simp only [Function.comp, hz, t1, t3, xyz_apply0, xyz_apply1, xyz_apply2, neg_neg]
          have hfull : FullGroup (fun i => Q (X i)) = improper4 := by
            rw [hg, e3, e1, standard_improper4]
            ext g
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          obtain ⟨g, hgv, hst⟩ := stationary_of_realizable hM126 hM201 hM202 hr
          exact (hM457 g ⟨g, hgv, Set.eqOn_refl g _⟩).1 X hX hst ⟨Q, hfull⟩

end Sphere.Proofs
