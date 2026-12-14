import SphereWork.M439.Leaf
import SphereWork.M439.Tree0
import SphereWork.M439.Tree1
import SphereWork.M439.Tree2
import SphereWork.M439.Tree3
import SphereWork.M439.Tree4
import SphereWork.M439.Tree5
import SphereWork.M439.Tree6
import SphereWork.M439.Tree7

open Sphere.Tasks

namespace Sphere.Work.M439

lemma left_covers {q r x : ℝ}
    (hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 102400)
    (hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 102400)
    (hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200) :
    0 ≤ objF q r x := by
  by_cases h : (D_nat : ℝ) * q ≤ 64512
  · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 64512 := ⟨hq.1, h⟩
    by_cases h : (D_nat : ℝ) * r ≤ 64512
    · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 64512 := ⟨hr.1, h⟩
      by_cases h : (D_nat : ℝ) * x ≤ 25600
      · have hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 25600 := ⟨hx.1, h⟩
        exact tree_covers false subTree_0 26624 64512 26624 64512 0 25600 q r x hq hr hx ok_subTree_0
      · have hx : (25600 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
        by_cases h : (D_nat : ℝ) * q ≤ 45568
        · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 45568 := ⟨hq.1, h⟩
          by_cases h : (D_nat : ℝ) * r ≤ 45568
          · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 45568 := ⟨hr.1, h⟩
            by_cases h : (D_nat : ℝ) * x ≤ 38400
            · have hx : (25600 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 38400 := ⟨hx.1, h⟩
              exact tree_covers false subTree_1 26624 45568 26624 45568 25600 38400 q r x hq hr hx ok_subTree_1
            · have hx : (38400 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
              by_cases h : (D_nat : ℝ) * q ≤ 36096
              · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨hq.1, h⟩
                by_cases h : (D_nat : ℝ) * r ≤ 36096
                · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨hr.1, h⟩
                  by_cases h : (D_nat : ℝ) * x ≤ 44800
                  · have hx : (38400 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 44800 := ⟨hx.1, h⟩
                    exact tree_covers false subTree_2 26624 36096 26624 36096 38400 44800 q r x hq hr hx ok_subTree_2
                  · have hx : (44800 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
                    by_cases h : (D_nat : ℝ) * q ≤ 31360
                    · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 31360 := ⟨hq.1, h⟩
                      exact tree_covers false subTree_3 26624 31360 26624 36096 44800 51200 q r x hq hr hx ok_subTree_3
                    · have hq : (31360 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                      by_cases h : (D_nat : ℝ) * r ≤ 31360
                      · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 31360 := ⟨hr.1, h⟩
                        exact tree_covers false subTree_4 31360 36096 26624 31360 44800 51200 q r x hq hr hx ok_subTree_4
                      · have hr : (31360 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨by linarith only [not_le.mp h], hr.2⟩
                        by_cases h : (D_nat : ℝ) * x ≤ 48000
                        · have hx : (44800 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 48000 := ⟨hx.1, h⟩
                          exact tree_covers false subTree_5 31360 36096 31360 36096 44800 48000 q r x hq hr hx ok_subTree_5
                        · have hx : (48000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
                          by_cases h : (D_nat : ℝ) * q ≤ 33728
                          · have hq : (31360 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 33728 := ⟨hq.1, h⟩
                            by_cases h : (D_nat : ℝ) * r ≤ 33728
                            · have hr : (31360 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 33728 := ⟨hr.1, h⟩
                              exact tree_covers false subTree_6 31360 33728 31360 33728 48000 51200 q r x hq hr hx ok_subTree_6
                            · have hr : (33728 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨by linarith only [not_le.mp h], hr.2⟩
                              exact tree_covers false subTree_7 31360 33728 33728 36096 48000 51200 q r x hq hr hx ok_subTree_7
                          · have hq : (33728 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                            by_cases h : (D_nat : ℝ) * r ≤ 33728
                            · have hr : (31360 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 33728 := ⟨hr.1, h⟩
                              by_cases h : (D_nat : ℝ) * x ≤ 49600
                              · have hx : (48000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 49600 := ⟨hx.1, h⟩
                                exact tree_covers false subTree_8 33728 36096 31360 33728 48000 49600 q r x hq hr hx ok_subTree_8
                              · have hx : (49600 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
                                exact tree_covers false subTree_9 33728 36096 31360 33728 49600 51200 q r x hq hr hx ok_subTree_9
                            · have hr : (33728 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨by linarith only [not_le.mp h], hr.2⟩
                              by_cases h : (D_nat : ℝ) * x ≤ 49600
                              · have hx : (48000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 49600 := ⟨hx.1, h⟩
                                exact tree_covers false subTree_10 33728 36096 33728 36096 48000 49600 q r x hq hr hx ok_subTree_10
                              · have hx : (49600 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
                                by_cases h : (D_nat : ℝ) * q ≤ 34912
                                · have hq : (33728 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 34912 := ⟨hq.1, h⟩
                                  exact tree_covers false subTree_11 33728 34912 33728 36096 49600 51200 q r x hq hr hx ok_subTree_11
                                · have hq : (34912 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                                  exact tree_covers false subTree_12 34912 36096 33728 36096 49600 51200 q r x hq hr hx ok_subTree_12
                · have hr : (36096 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 45568 := ⟨by linarith only [not_le.mp h], hr.2⟩
                  by_cases h : (D_nat : ℝ) * x ≤ 44800
                  · have hx : (38400 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 44800 := ⟨hx.1, h⟩
                    exact tree_covers false subTree_13 26624 36096 36096 45568 38400 44800 q r x hq hr hx ok_subTree_13
                  · have hx : (44800 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
                    by_cases h : (D_nat : ℝ) * q ≤ 31360
                    · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 31360 := ⟨hq.1, h⟩
                      exact tree_covers false subTree_14 26624 31360 36096 45568 44800 51200 q r x hq hr hx ok_subTree_14
                    · have hq : (31360 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                      exact tree_covers false subTree_15 31360 36096 36096 45568 44800 51200 q r x hq hr hx ok_subTree_15
              · have hq : (36096 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 45568 := ⟨by linarith only [not_le.mp h], hq.2⟩
                by_cases h : (D_nat : ℝ) * r ≤ 36096
                · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨hr.1, h⟩
                  by_cases h : (D_nat : ℝ) * x ≤ 44800
                  · have hx : (38400 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 44800 := ⟨hx.1, h⟩
                    exact tree_covers false subTree_16 36096 45568 26624 36096 38400 44800 q r x hq hr hx ok_subTree_16
                  · have hx : (44800 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 51200 := ⟨by linarith only [not_le.mp h], hx.2⟩
                    by_cases h : (D_nat : ℝ) * q ≤ 40832
                    · have hq : (36096 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 40832 := ⟨hq.1, h⟩
                      exact tree_covers false subTree_17 36096 40832 26624 36096 44800 51200 q r x hq hr hx ok_subTree_17
                    · have hq : (40832 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 45568 := ⟨by linarith only [not_le.mp h], hq.2⟩
                      exact tree_covers false subTree_18 40832 45568 26624 36096 44800 51200 q r x hq hr hx ok_subTree_18
                · have hr : (36096 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 45568 := ⟨by linarith only [not_le.mp h], hr.2⟩
                  exact tree_covers false subTree_19 36096 45568 36096 45568 38400 51200 q r x hq hr hx ok_subTree_19
          · have hr : (45568 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 64512 := ⟨by linarith only [not_le.mp h], hr.2⟩
            exact tree_covers false subTree_20 26624 45568 45568 64512 25600 51200 q r x hq hr hx ok_subTree_20
        · have hq : (45568 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 64512 := ⟨by linarith only [not_le.mp h], hq.2⟩
          exact tree_covers false subTree_21 45568 64512 26624 64512 25600 51200 q r x hq hr hx ok_subTree_21
    · have hr : (64512 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 102400 := ⟨by linarith only [not_le.mp h], hr.2⟩
      exact tree_covers false subTree_22 26624 64512 64512 102400 0 51200 q r x hq hr hx ok_subTree_22
  · have hq : (64512 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 102400 := ⟨by linarith only [not_le.mp h], hq.2⟩
    exact tree_covers false subTree_23 64512 102400 26624 102400 0 51200 q r x hq hr hx ok_subTree_23

lemma right_covers {q r x : ℝ}
    (hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 102400)
    (hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 102400)
    (hx : (51200 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 55296) :
    0 ≤ objF q r x := by
  by_cases h : (D_nat : ℝ) * q ≤ 64512
  · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 64512 := ⟨hq.1, h⟩
    by_cases h : (D_nat : ℝ) * r ≤ 64512
    · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 64512 := ⟨hr.1, h⟩
      by_cases h : (D_nat : ℝ) * q ≤ 45568
      · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 45568 := ⟨hq.1, h⟩
        by_cases h : (D_nat : ℝ) * r ≤ 45568
        · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 45568 := ⟨hr.1, h⟩
          by_cases h : (D_nat : ℝ) * q ≤ 36096
          · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨hq.1, h⟩
            by_cases h : (D_nat : ℝ) * r ≤ 36096
            · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨hr.1, h⟩
              by_cases h : (D_nat : ℝ) * q ≤ 31360
              · have hq : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 31360 := ⟨hq.1, h⟩
                exact tree_covers true subTree_24 26624 31360 26624 36096 51200 55296 q r x hq hr hx ok_subTree_24
              · have hq : (31360 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                by_cases h : (D_nat : ℝ) * r ≤ 31360
                · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 31360 := ⟨hr.1, h⟩
                  exact tree_covers true subTree_25 31360 36096 26624 31360 51200 55296 q r x hq hr hx ok_subTree_25
                · have hr : (31360 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨by linarith only [not_le.mp h], hr.2⟩
                  by_cases h : (D_nat : ℝ) * q ≤ 33728
                  · have hq : (31360 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 33728 := ⟨hq.1, h⟩
                    exact tree_covers true subTree_26 31360 33728 31360 36096 51200 55296 q r x hq hr hx ok_subTree_26
                  · have hq : (33728 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                    by_cases h : (D_nat : ℝ) * r ≤ 33728
                    · have hr : (31360 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 33728 := ⟨hr.1, h⟩
                      exact tree_covers true subTree_27 33728 36096 31360 33728 51200 55296 q r x hq hr hx ok_subTree_27
                    · have hr : (33728 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨by linarith only [not_le.mp h], hr.2⟩
                      by_cases h : (D_nat : ℝ) * x ≤ 53248
                      · have hx : (51200 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 53248 := ⟨hx.1, h⟩
                        by_cases h : (D_nat : ℝ) * q ≤ 34912
                        · have hq : (33728 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 34912 := ⟨hq.1, h⟩
                          by_cases h : (D_nat : ℝ) * r ≤ 34912
                          · have hr : (33728 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 34912 := ⟨hr.1, h⟩
                            exact tree_covers true subTree_28 33728 34912 33728 34912 51200 53248 q r x hq hr hx ok_subTree_28
                          · have hr : (34912 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨by linarith only [not_le.mp h], hr.2⟩
                            exact tree_covers true subTree_29 33728 34912 34912 36096 51200 53248 q r x hq hr hx ok_subTree_29
                        · have hq : (34912 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 36096 := ⟨by linarith only [not_le.mp h], hq.2⟩
                          exact tree_covers true subTree_30 34912 36096 33728 36096 51200 53248 q r x hq hr hx ok_subTree_30
                      · have hx : (53248 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 55296 := ⟨by linarith only [not_le.mp h], hx.2⟩
                        exact tree_covers true subTree_31 33728 36096 33728 36096 53248 55296 q r x hq hr hx ok_subTree_31
            · have hr : (36096 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 45568 := ⟨by linarith only [not_le.mp h], hr.2⟩
              exact tree_covers true subTree_32 26624 36096 36096 45568 51200 55296 q r x hq hr hx ok_subTree_32
          · have hq : (36096 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 45568 := ⟨by linarith only [not_le.mp h], hq.2⟩
            by_cases h : (D_nat : ℝ) * r ≤ 36096
            · have hr : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 36096 := ⟨hr.1, h⟩
              exact tree_covers true subTree_33 36096 45568 26624 36096 51200 55296 q r x hq hr hx ok_subTree_33
            · have hr : (36096 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 45568 := ⟨by linarith only [not_le.mp h], hr.2⟩
              exact tree_covers true subTree_34 36096 45568 36096 45568 51200 55296 q r x hq hr hx ok_subTree_34
        · have hr : (45568 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 64512 := ⟨by linarith only [not_le.mp h], hr.2⟩
          exact tree_covers true subTree_35 26624 45568 45568 64512 51200 55296 q r x hq hr hx ok_subTree_35
      · have hq : (45568 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 64512 := ⟨by linarith only [not_le.mp h], hq.2⟩
        exact tree_covers true subTree_36 45568 64512 26624 64512 51200 55296 q r x hq hr hx ok_subTree_36
    · have hr : (64512 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 102400 := ⟨by linarith only [not_le.mp h], hr.2⟩
      exact tree_covers true subTree_37 26624 64512 64512 102400 51200 55296 q r x hq hr hx ok_subTree_37
  · have hq : (64512 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 102400 := ⟨by linarith only [not_le.mp h], hq.2⟩
    exact tree_covers true subTree_38 64512 102400 26624 102400 51200 55296 q r x hq hr hx ok_subTree_38

end Sphere.Work.M439
