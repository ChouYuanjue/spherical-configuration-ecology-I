import SphereTasks.Common

noncomputable section
open MeasureTheory
namespace Sphere.Tasks

def TypeDim (n : ℕ) (G : Set (E → E)) (sizes : List ℕ) (d : ℕ) : Prop :=
  dimH (Shapes (fun X : Points n => HasType X G sizes)) = d

-- TASK M111 | 三个单镜面候选族的几何维数 | 6.8，候选表 | M101,M102,M107 | 普通 | 镜面固定后，用其中一个固定点消去共同旋转。其余固定点在大圆上分别取角，每个镜像对在半球中取两坐标。选取能由内积表识别各点及镜像配对的开片，排除任何额外正交对称。由一组张成三维的标记点恢复局部坐标，缩到紧邻域证明反向距离估计。这里不要求驻定或实现性。
def M111 : Prop :=
  TypeDim 7 Cs [1,2,2,2] 6 ∧ TypeDim 8 Cs [1,1,2,2,2] 7 ∧
  TypeDim 8 Cs [1,1,1,1,2,2] 7

-- TASK M112 | 四个二点轨道及八点平凡群的几何维数 | 6.8，候选表 | M101,M102,M103,M108 | 普通 | 对双镜面的四对，取两个镜面内各两对并使四个高度一般，轴和镜面只余有限对称。对平凡群直接固定一般构型的前三点坐标系。分别在严格不等式保持的邻域中区分不同内积表和点的配对，验证完整群，再由局部坐标和商距离的双向估计给出维数下界。八点构型的几何存在不蕴含实现。
def M112 : Prop :=
  TypeDim 8 C2v [2,2,2,2] 4 ∧ TypeDim 8 C1 [1,1,1,1,1,1,1,1] 13

-- TASK M113 | 十六个候选族的维数表 | 6.8，候选表维数 | M901,M111,M112 | 普通 | 将定理 1.1 的相对开集包含于相应的完整几何族，Hausdorff 维数的单调性给出反向不等式。其余五行只用几何参数片。这个汇总可以在实现结果之后证明，并不参与候选穷尽证明。
def M113 : Prop :=
  TypeDim 7 D5h [2,5] 0 ∧ TypeDim 7 C3v [1,3,3] 2 ∧ TypeDim 7 C2v [1,2,4] 3 ∧
  TypeDim 7 C2 [1,2,2,2] 5 ∧ TypeDim 7 Cs [1,1,1,2,2] 6 ∧
  TypeDim 7 Cs [1,2,2,2] 6 ∧ TypeDim 7 C1 [1,1,1,1,1,1,1] 11 ∧
  TypeDim 8 D4d [8] 1 ∧ TypeDim 8 D2 [4,4] 4 ∧ TypeDim 8 D2d [4,4] 2 ∧
  TypeDim 8 C2v [4,2,2] 4 ∧ TypeDim 8 C2v [2,2,2,2] 4 ∧ TypeDim 8 C2 [2,2,2,2] 7 ∧
  TypeDim 8 Cs [1,1,2,2,2] 7 ∧ TypeDim 8 Cs [1,1,1,1,2,2] 7 ∧
  TypeDim 8 C1 [1,1,1,1,1,1,1,1] 13

end Sphere.Tasks
