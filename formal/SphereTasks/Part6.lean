import SphereTasks.Common

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace Sphere.Tasks

/- 七点正五边形双锥。逆平方弦长核与约化中使用的基础核相差二倍。 -/
def rieszTwo (t : ℝ) : ℝ := 1/(2-2*t)
def invOne (t : ℝ) : ℝ := 1/(1-t)
def pentCos : ℝ := (Real.sqrt 5 - 1)/4
def pentFar : ℝ := -(Real.sqrt 5 + 1)/4

def projectedPower (u v t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t-u*v
  | k+2 => 2*(t-u*v)*projectedPower u v t (k+1) -
      (1-u^2)*(1-v^2)*projectedPower u v t k

-- TASK M601 | 以一个球面点为中心的三点正定性 | 9.1.1 | - | 普通 | 选中心点切平面的正交基，把每个投影写成复数，核递推等于两个投影的共轭乘积的幂的实部。将带矩阵系数的全体有序对求和化为实部及虚部各一个非负二次型。允许中心本身、零投影和零次幂，矩阵只需二次型半正定。一个中心可以有自己的系数及次数，后续按中心相加。
def M601 : Prop :=
  ∀ (n m k : ℕ) (X : Points n) (i : Fin n) (F : Fin m → Fin m → ℝ),
    UnitPoints X → (∀ w : Fin m → ℝ, 0 ≤ ∑ a, ∑ b, F a b*w a*w b) →
    0 ≤ ∑ j, ∑ l, ∑ a, ∑ b, F a b * ⟪X i,X j⟫^a.val * ⟪X i,X l⟫^b.val *
      projectedPower ⟪X i,X j⟫ ⟪X i,X l⟫ ⟪X j,X l⟫ k

def triKernel (n k : ℕ) (p : ℝ → ℝ) (C a b c : ℝ) : ℝ :=
  let H := fun t : ℝ => (1-t^2)^k*p t^2 + 2*C*p t
  3*C^2/(((n:ℝ)-1)*(n-2)) + (H a + H b + H c)/((n:ℝ)-2) +
    p a*p b*projectedPower a b c k + p a*p c*projectedPower a c b k +
    p b*p c*projectedPower b c a k

-- TASK M602 | 无序三角形上的非负核 | 9.1.1，9.6.3，C.5 | M601 | 普通 | 按中心展开平方和并除以二。常数项均摊到全部三角形，单边项均摊到包含该边的三角形，交叉项恰有三个中心选择。保留点数至少为三、正次数时常数为零的约定，将每个三角形按严格递增的顶点标号计一次。函数只在有限组内积值上取值，无需额外加入连续性或多项式假设。
def M602 : Prop :=
  ∀ (n k : ℕ) (X : Points n) (p : ℝ → ℝ) (C : ℝ), 3 ≤ n → UnitPoints X →
    (0 < k → C = 0) →
    0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      ∑ l ∈ Finset.univ.filter (fun l => j < l),
        triKernel n k p C ⟪X i,X j⟫ ⟪X i,X l⟫ ⟪X j,X l⟫

def leastPair (X : Points 7) (a b : ℝ) : Prop :=
  ∃ t ∈ InnerValues X, a ≤ t ∧ t ≤ b ∧ ∀ s ∈ InnerValues X, t ≤ s

-- TASK M603 | 没有极负内积时的逆平方严格下界 | 9.1.2，9.1.4，D.5 | M601 | 大数值 | 原证书位于 cert/seven/riesz/cert_case1_riesz2.json，核验入口为同目录的 proof.py。交付七点互异且全部内积不小于负十分之九时的逆平方弦长能量下界，保留有理严格余量。本题能量按二十一条无序边计一次，不能改用后文分岔计算时放大两倍的基础核。
def M603 : Prop :=
  ∀ X : Points 7, Configuration X → (∀ t ∈ InnerValues X, -(9:ℝ)/10 ≤ t) →
    41/4 + 140737488355/140737488355328 ≤ Energy (dot rieszTwo) X

-- TASK M604 | 最小内积的五个中间闭区间 | 9.1.3–9.1.4，D.5 | M601 | 大数值 | 原证书位于 cert/seven/riesz 目录的五份 cert_slab_*.json 与 proof.py。交付最小内积介于负百分之九十九和负十分之九之间的严格下界。区间两端均包括，最小边存在并列时任选一条作为第一组。其余五点在结论中没有预先指定的位置，也不假设任何对称。
def M604 : Prop :=
  ∀ X : Points 7, Configuration X → leastPair X (-99/100) (-9/10) →
    41/4 < Energy (dot rieszTwo) X

def pentEqualities (X : Points 7) : Prop :=
  ∃ i j : Fin 7, i < j ∧ ⟪X i,X j⟫ = -1 ∧
    (∀ k, k ≠ i → k ≠ j → ⟪X i,X k⟫ = 0 ∧ ⟪X j,X k⟫ = 0) ∧
    (∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → k < l →
      ⟪X k,X l⟫ = pentCos ∨ ⟪X k,X l⟫ = pentFar)

-- TASK M605 | 近对跖区间的下界及等号约束 | 9.1.3–9.1.4，D.5 | M601 | 大数值 | 原证书位于 cert/seven/riesz/cert_cap_riesz2_D12.json 及 proof.py。交付最小内积位于负一至负百分之九十九闭区间时的非严格能量界和取等的全部边条件。等号应强制一对对跖点、跨组正交、其余边取正五边形两种内积。不可把第一组原本就对跖作为假设。
def M605 : Prop :=
  ∀ X : Points 7, Configuration X → leastPair X (-1) (-99/100) →
    41/4 ≤ Energy (dot rieszTwo) X ∧
    (Energy (dot rieszTwo) X = 41/4 → pentEqualities X)

-- TASK M606 | 逆平方全局最低和唯一全等类 | 定理 9.1 | M603,M604,M605 | 普通 | 取最小无序内积并分区，利用三个下界排除取等区间以外的情形。将等号给出的对跖点正交变换到两极，在赤道固定一个点后其余点恰占满四个可能角度。反向数出双锥的一条极边、十条跨组边和两组各五条赤道边，验证能量。交付精确等号及放大两倍基础核的全局唯一性。
def M606 : Prop :=
  (∀ X : Points 7, Configuration X → 41/4 ≤ Energy (dot rieszTwo) X ∧
    (Energy (dot rieszTwo) X = 41/4 ↔ shape X = shape bipyramid)) ∧
  UniqueMin invOne bipyramid

-- TASK M607 | 双锥的有限谱与零维相对开集 | 9.6.1，定理 1.1 双锥行 | M106,M606,M211 | 普通 | 将基础核写为正指数的积分，确认所有实际内积处可积并且正谱非零。双锥恰有四种内积，故可取至多四个正指数保持该最低者。用双锥的完整群和全等唯一性验证零维类型的非空性、相对开放性及维数。所取有限谱只需实现该形状，不需要用二次型的非退化性去证明孤立。
def M607 : Prop :=
  (∃ k : ℕ, k ≤ 4 ∧ FiniteMinimum bipyramid k) ∧ OpenPart 7 D5h [2,5] 0

def rieszFamily (s t : ℝ) : ℝ := Real.exp ((-s/2)*Real.log (2-2*t))

-- TASK M608 | 七点库仑势的全局输入 | 9.2.1，库仑势旁证 | M636,M637,M638 | 组合 | 将最小内积的三个范围合并。若一条边内积至多为负百分之九十九，直接用近对跖结论。否则全部内积都大于该值，再看是否有边内积至多为负十分之九，两种情形都有严格能量界。由双锥合法性与全局比较证明极小性，再反向比较任一最低者以得到取等和全等唯一性。本项只供库仑指数邻域结论使用。
def M608 : Prop := UniqueMin (rieszFamily 1) bipyramid

-- TASK M609 | 库仑指数邻域的稳定性 | 9.2.1 | M608,M125,M130 | 普通 | 在去掉旋转方向的切片上按正文消元，cert/seven/hessian.py 提供库仑势二次型可复查的主元。从唯一全局极小和碰撞处一致发散得到切片邻域外严格能隙。分离区域内的能量和二阶导连续依赖指数，结合双锥对称驻定证明邻近指数唯一性。这一支不作为七点分岔构造的输入。
def M609 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-1| < δ →
    UniqueMin (rieszFamily s) bipyramid ∧ Nondegenerate (rieszFamily s) bipyramid


/- 双锥切片。基频二的竖直分量用一对实数表示。 -/
def criticalMode (z : ℝ × ℝ) : Points 7 := fun i =>
  if i.val < 2 then 0 else
    let θ := (((i.val-2 : ℕ) : ℝ) * (2*Real.pi/5))
    xyz 0 0 (z.1*Real.cos (2*θ) + z.2*Real.sin (2*θ))

def inPentSlice (w : Points 7) : Prop :=
  Tangent bipyramid w ∧ ∀ v, Rotational bipyramid v → (∑ i, ⟪w i,v i⟫) = 0

def inStableBlock (w : Points 7) : Prop :=
  inPentSlice w ∧ ∀ z, (∑ i, ⟪w i,criticalMode z i⟫) = 0

def pentChart (z : ℝ × ℝ) (w : Points 7) : Points 7 := fun i =>
  let u := criticalMode z i + w i
  (1+‖u‖^2)⁻¹ • ((1-‖u‖^2) • bipyramid i + (2:ℝ) • u)

def criticalD (f : ℝ → ℝ) :=
  iteratedDeriv 2 f 0 - Real.sqrt 5/2*(deriv f pentCos - deriv f pentFar)

def tenthHarmonic (z : ℝ × ℝ) : ℝ :=
  let x := z.1
  let y := z.2
  x^10 - 45*x^8*y^2 + 210*x^6*y^4 - 210*x^4*y^6 + 45*x^2*y^8 - y^10

def pentInvariant (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1^2+z.2^2, tenthHarmonic z)

def reducedPent (f : ℝ → ℝ) (W : ℝ × ℝ → Points 7) (P : ℝ × ℝ → ℝ) : Prop :=
  W 0 = 0 ∧ AnalyticAt ℝ W 0 ∧ AnalyticAt ℝ P 0 ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ × ℝ, ‖z‖ < δ →
    inStableBlock (W z) ∧ ‖W z‖ < δ ∧
    P (pentInvariant z) = Energy (dot f) (pentChart z (W z)) ∧
    ∀ w : Points 7, inStableBlock w → ‖w‖ < δ → w ≠ W z →
      P (pentInvariant z) < Energy (dot f) (pentChart z w)

def radialDer (P : ℝ × ℝ → ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j (fun t => P (t,0)) 0
def phaseDer (P : ℝ × ℝ → ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j (fun t => P (0,t)) 0
def mixedPent (P : ℝ × ℝ → ℝ) : ℝ :=
  deriv (fun s => deriv (fun v => P (s,v)) 0) 0

-- TASK M610 | 临界二次型及稳定子空间 | 9.2.1，D.6 | M125,M129,M130 | 普通 | 在双锥的旋转切片上分出赤道第二谐波和其正交补。用五次单位根求和核对纯临界方向的二次型与混合项，注意切片图的原点微分为二倍恒等。对基础核以精确代数算出临界系数为零，核对九个稳定主元的正性，可参照 cert/seven/hessian.py。交付核的完整刻画，避免把旋转方向混入其中。
def M610 : Prop :=
  (∀ f : ℝ → ℝ, Spectrum f → Stationary f bipyramid ∧
    ∀ (z : ℝ × ℝ) (w : Points 7), inStableBlock w →
      secondVar f bipyramid (criticalMode z + w) =
        5*criticalD f*(z.1^2+z.2^2) + secondVar f bipyramid w) ∧
  criticalD invOne = 0 ∧
  (∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar invOne bipyramid w) ∧
  (∀ v, inPentSlice v → (secondVar invOne bipyramid v = 0 ↔ ∃ z, v = criticalMode z))

-- TASK M611 | 两个不变量的可行域和角度重数 | 9.2.2，9.4.4 | - | 普通 | 把二元十次齐次式识别为复坐标十次幂的实部。在固定模长的圆上证明其值域恰为指定闭区间，包含原点和端点。用余弦取值完整刻画同一不变量的原像，说明内部目标的二十个角与边界的十个角如何出现。后续还需用到正半径和相位不在端点时变量代换的两个偏导数独立，故局部可逆。
def M611 : Prop :=
  (∀ s v : ℝ, (∃ z, pentInvariant z = (s,v)) ↔ 0 ≤ s ∧ |v| ≤ s^5) ∧
  (∀ r φ : ℝ, pentInvariant (r*Real.cos φ,r*Real.sin φ) =
    (r^2, r^10*Real.cos (10*φ))) ∧
  (∀ s v : ℝ, 0 < s → |v| ≤ s^5 →
    {z | pentInvariant z = (s,v)}.ncard = if |v| = s^5 then 10 else 20)

-- TASK M612 | 稳定变量的消去和解析约化 | 9.2.1–9.2.2 | M610,M611,M130 | 普通 | 对原点附近的两参数解析势族，假设基础稳定块严格正定。把九个稳定方向的梯度方程交给解析隐函数定理，并由局部严格凸性确定唯一稳定极小。利用二面体作用的等变性，按两个独立不变量重排收敛级数。给出对参数联合解析的解和约化函数，同时验证径向的一阶导数，不能只在可行尖点域内定义导数。
def M612 : Prop :=
  ∀ F : (ℝ × ℝ) → ℝ → ℝ,
    (∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0,t)) →
    (∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) →
    ∃ (W : (ℝ × ℝ) → (ℝ × ℝ) → Points 7) (P : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => W x.1 x.2) 0 ∧
      AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => P x.1 x.2) 0 ∧
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), reducedPent (F q) (W q) (P q) ∧
        radialDer (P q) 1 = 10*criticalD (F q)

def quarticResponse (p A r : ℝ) : Points 7 := fun i =>
  if i.val < 2 then xyz (A*r^2) 0 0 else
    let θ := (((i.val-2 : ℕ) : ℝ) * (2*Real.pi/5))
    (p*r^2*Real.sin θ) • xyz (-Real.sin θ) (Real.cos θ) 0

-- TASK M613 | 四阶能量与稳定响应 | 9.2.2，D.6 | M610,M612 | 普通 | 在零相位射线上用对称性将二阶稳定响应限制到正文两个参数。把球面坐标、边内积、倒数逐一展开到四阶，按 cert/seven/fourth.py 的六个有理值复核二次多项式。解稳定方程获得两个参数，再将四阶系数化为不变量函数的二阶导数。注意四阶射线导数和系数相差二十四倍。
def M613 : Prop :=
  (∀ p A : ℝ, iteratedDeriv 4 (fun r : ℝ => Energy (dot invOne)
    (pentChart (r,0) (quarticResponse p A r))) 0 =
      24*(190 + 100*p + 50*A + 40*p^2 - 20*p*A + 22*A^2)) ∧
  (∀ W P, reducedPent invOne W P → radialDer P 2 = 1440/13 ∧
    ∀ i : Fin 7, ∀ j : Fin 3,
      iteratedDeriv 2 (fun r : ℝ => W (r,0) i j) 0 =
        2*quarticResponse (-45/26) (-25/13) 1 i j)

-- TASK M614 | 两条固定射线的十阶系数差 | 9.2.3，D.6 | M610,M612 | 大数值 | 原证书位于 cert/seven/series.py 与 interval112.py。交付基础核在消去稳定变量后的十阶相位系数界，同时保留正文对负对数核作出的独立系数判断。两射线的十阶系数差等于相位变量的一阶偏导数的两倍，须按此归一化。只要求负对数核的局部约化，不引用其全局唯一性。
def M614 : Prop :=
  (∀ W P, reducedPent invOne W P → 45966 < 2*phaseDer P 1 ∧ 2*phaseDer P 1 < 45967) ∧
  (∃ W P, reducedPent (fun t => -Real.log (1-t)) W P ∧
    12345 < 2*phaseDer P 1 ∧ 2*phaseDer P 1 < 12346)

def pentRingIndex (j : ℕ) : Fin 7 := ⟨2 + j%5, by omega⟩
def pentAmp (k : ℕ) : ℝ :=
  if k = 1 then 5/2-45*Real.sqrt 5/26 else 5/2+45*Real.sqrt 5/26
def ringSecond (i k : ℕ) (φ : ℝ) : ℝ :=
  let θ := (i : ℝ)*(2*Real.pi/5)
  let Δ := (k : ℝ)*(2*Real.pi/5)
  (if k = 1 then -Real.sqrt 5 else Real.sqrt 5) + pentAmp k*Real.cos (4*θ+2*Δ-2*φ)

-- TASK M615 | 赤道两组内积的二阶分裂 | 9.2.4，D.6 | M613 | 普通 | 利用经过边中点的反射消去相位中的正弦分量，利用五次旋转统一同类边的系数。将先前求得的二阶稳定响应代入赤道内积，化出相邻边及相隔一顶点的边的两个振幅，核对各自符号及与零的间隔。cert/seven/splitting.py 提供复查。结论按实际边标号书写并保留相位变量。
def M615 : Prop :=
  pentAmp 1 < -1 ∧ 1 < pentAmp 2 ∧
  ∀ W P, reducedPent invOne W P → ∀ (i : Fin 5) (k : ℕ), (k = 1 ∨ k = 2) →
    ∀ φ : ℝ, iteratedDeriv 2 (fun r : ℝ =>
      let z := (r*Real.cos φ,r*Real.sin φ)
      let X := pentChart z (W z)
      ⟪X (pentRingIndex i.val),X (pentRingIndex (i.val+k))⟫) 0 = 2*ringSecond i.val k φ

def halfBranch (η t : ℝ) : ℝ := invOne t + η*Real.exp t

-- TASK M616 | 临界二次项的两个符号与双锥稳定侧 | 9.3 | M606,M610,M612,M613 | 普通 | 以有理指数展开包围两个正指数核在临界二次项上的贡献。指数二使径向导数从严格正值出发，连续性和四阶项保证约化最低点仍在原点。用逆平方核的全局能隙排除远处构型，得到双锥非退化的一侧。指数一的相反符号留作半转分岔的输入，两个扰动参数的作用和符号不能对调。
def M616 : Prop :=
  -0.025003 < criticalD (expPot 1) ∧ criticalD (expPot 1) < -0.025001 ∧
  0.2948 < criticalD (expPot 2) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ →
    let f := fun t => invOne t + η*Real.exp (2*t)
    UniqueMin f bipyramid ∧ Nondegenerate f bipyramid

-- TASK M617 | 半转支的全局唯一性及完整群 | 9.3 | M606,M611,M612,M613,M614,M616 | 普通 | 对指数一的正扰动，十阶系数正迫使角向最低落在负端点，严格径向凸性给出趋向零的唯一正半径。核验径向和角向二阶项，再用稳定块的 Schur 补恢复完整切片上的正定性。由全局能隙排除其他最低者，用十个角同轨及稳定子作用确定完整群和轨道分拆，不应只给出半转子群的存在性。
def M617 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ →
    ∃ X : Points 7, UniqueMin (halfBranch η) X ∧ Nondegenerate (halfBranch η) X ∧
      HasType X C2 [1,2,2,2]

-- TASK M618 | 半转支的十二种内积与五个独立方向 | 9.3，9.6.2 | M615,M617,M503,M606,M612,M610 | 普通 | 把十条极点至赤道边按一阶分裂分成五个双边组，两组赤道内积各在二阶分成三组，另加单独一条极边。严格首项差排除足够小参数下的偶然等距。核对十二个内积组恰好是三个固定边和九个二边轨道，在轴固定的局部坐标中得到五个独立的权重微分方向，最后用全等不变性传递。
def M618 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ → ∀ X : Points 7,
    Minimum (dot (halfBranch η)) X → (InnerValues X).ncard = 12 ∧ EdgeRank X 5

def finitePentWitness (G : Set (E → E)) (sizes : List ℕ) (s r : ℕ) : Prop :=
  ∃ (f : ℝ → ℝ) (X : Points 7) (k : ℕ), FiniteSpectrum f k ∧ k ≤ s ∧
    UniqueMin f X ∧ Nondegenerate f X ∧ HasType X G sizes ∧
    (InnerValues X).ncard = s ∧ EdgeRank X r

-- TASK M619 | 手性半转支的有限正谱 | 定理 9.2，9.6.1 | M617,M618,M212,M128,M203,M201,M211 | 普通 | 同时满足前两题的小参数可直接取得。基础核谱支集遍及正半轴，故可应用有限化的严格保持及非退化结论。核对新最低者仍在原唯一全等类中，内积值、完整群与微分秩不变。交付一个至多十二个正指数的实际谱及其唯一非退化最低者，后续形成开集时可以继续添加指数。
def M619 : Prop := finitePentWitness C2 [1,2,2,2] 12 5

-- TASK M620 | 手性半转支的五维相对开集 | 定理 9.2，9.6.2 | M619,M505,M107 | 普通 | 在固定一个轴点和三对交换点的局部空间中，三个高度及扣去共同转角后的两个相对方位给出五维。结合唯一非退化的有限谱实例、边组秩与几何维数上界，应用权重微分判据得到相对开集。检查开集与整个类型的交非空且达五维，并逐点给出有限正谱实现，不要求这些点共用同一谱。
def M620 : Prop := OpenPart 7 C2 [1,2,2,2] 5


/- 在二次项不变的条件下调节相位。 -/
def steepPent (L t : ℝ) := Real.exp (L*(t-pentCos))/L^5
def balancePent (L c : ℝ) := -c*criticalD (steepPent L)/criticalD (expPot 2)
def tunedPent (L c η t : ℝ) :=
  invOne t + (balancePent L c+η)*Real.exp (2*t) + c*steepPent L t

-- TASK M621 | 保持临界二次型的高指数扰动 | 9.4.1 | M610,M616 | 普通 | 对高指数项逐次求导，核验其临界系数在充分大指数下严格为负。用指数二的正系数消去这一变化，使第二个参数为零时临界项精确为零，并对额外扰动给出精确线性式。交付补偿权重为正及其量级上界，后续在固定紧区间取参数时须有共同的大指数阈值以及共同的上界常数。
def M621 : Prop :=
  ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧ ∀ L : ℝ, L₀ < L →
    criticalD (steepPent L) < 0 ∧ ∀ c : ℝ, 0 < c →
      0 < balancePent L c ∧ balancePent L c ≤ C*c/L^4 ∧
      ∀ η : ℝ, criticalD (tunedPent L c η) = η*criticalD (expPot 2)

def pentKappa : ℝ := 5*(pentAmp 1)^5/(16*120)
def pentOmega : ℝ := 5*(pentAmp 1)^10/(512*3628800)

-- TASK M622 | 十阶相位的一致极限及导数 | 9.4.1–9.4.2 | M612,M614,M615,M621 | 普通 | 把半径缩放为大指数平方根的倒数倍，先消去基础稳定解，再按八次尺度修正稳定变量。对其余十六条边保留指数衰减，对相邻五边用二阶分裂式。证明缩放后的能量和所需导数在参数紧区间一致收敛，从五个相位的五次幂抽出十次谐波，同时控制它对正权重参数的导数。
def M622 : Prop :=
  ∀ W₀ P₀, reducedPent invOne W₀ P₀ →
    let c₀ := -phaseDer P₀ 1 / pentKappa
    0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ < L →
      ∃ B : ℝ → ℝ, ∀ c ∈ Set.Icc (c₀/2) (3*c₀/2),
        DifferentiableAt ℝ B c ∧ |B c - (phaseDer P₀ 1 + c*pentKappa)| < ε ∧
        |deriv B c - pentKappa| < ε ∧
        ∃ W P, reducedPent (tunedPent L c 0) W P ∧ B c = phaseDer P 1 ∧
          ∀ (i : Fin 5) (k : ℕ), (k = 1 ∨ k = 2) →
            let φ := Real.pi/20
            |iteratedDeriv 2 (fun r : ℝ =>
              let z := (r*Real.cos φ,r*Real.sin φ)
              let X := pentChart z (W z)
              ⟪X (pentRingIndex i.val),X (pentRingIndex (i.val+k))⟫) 0 -
              2*ringSecond i.val k φ| < ε

def tunedCritical (L c : ℝ) : Prop :=
  ∃ (W : (ℝ × ℝ) → (ℝ × ℝ) → Points 7) (P : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
    AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => W x.1 x.2) 0 ∧
    AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => P x.1 x.2) 0 ∧
    (∀ᶠ q in 𝓝 (0 : ℝ × ℝ), reducedPent (tunedPent L (c+q.2) q.1) (W q) (P q)) ∧
    radialDer (P 0) 1 = 0 ∧ phaseDer (P 0) 1 = 0 ∧
    deriv (fun t => phaseDer (P (0,t)) 1) 0 < 0 ∧
    0 < radialDer (P 0) 2 ∧
    (mixedPent (P 0))^2 < radialDer (P 0) 2 * phaseDer (P 0) 2

-- TASK M623 | 二十阶相位和独立变量的正定性 | 9.4.2 | M622,M613,M612 | 普通 | 用十阶相位系数的异号端值和导数选出临界正参数。在五相位十次幂中取最高谐波，核对它在独立变量下对应二阶相位导数的四分之一。控制径向二阶项、混合项和相位二阶项，证明行列式的正主项严格压过交叉项的平方。还需交付参数导数非零及对两参数联合解析的局部约化。
def M623 : Prop :=
  ∀ W₀ P₀, reducedPent invOne W₀ P₀ →
    let c₀ := -phaseDer P₀ 1 / pentKappa
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ < L →
      ∃ c ∈ Set.Ioo (c₀/2) (3*c₀/2), tunedCritical L c ∧
        ∃ W P, reducedPent (tunedPent L c 0) W P ∧
          2*L^5*c₀*pentOmega < phaseDer P 2

-- TASK M624 | 临界势在全空间的唯一最低者 | 9.4.3 | M606,M610,M613,M621 | 普通 | 只在五条相邻赤道边上用指数的切线作为下界。切线替换在双锥取等并保持临界二次项，余边在固定邻域内一致指数衰减。稳定块给二次下界，径向由四次正项吸收一致六次余项。邻域外用基础核能隙。交付在任意指定正紧区间内一致成立的全局结论，不能仅在收缩的坐标域中比较。
def M624 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ < L →
    ∀ c ∈ Set.Icc a b, UniqueMin (tunedPent L c 0) bipyramid

-- TASK M625 | 角向内部最低者及二十一条边分离 | 9.4.4 | M611,M615,M621,M622,M623,M624,M610,M612,M613 | 普通 | 固定充分大的指数，再用两个参数对两个一阶导数的可逆微分，将约化最低点移到正半径、零相位不变量处。由临界势的全局唯一性控制外部竞争者，检查坐标变换与稳定块恢复后的正定性。逐组验证十条极边的一阶系数互异和两组赤道边的二阶系数互异，最后用各组初始内积分开不同组。
def M625 : Prop :=
  ∃ (L c η : ℝ) (X : Points 7), 0 < L ∧ 0 < c ∧ 0 < balancePent L c+η ∧
    UniqueMin (tunedPent L c η) X ∧ Nondegenerate (tunedPent L c η) X ∧
    (InnerValues X).ncard = 21

-- TASK M626 | 无对称支的有限谱实例 | 定理 9.3，9.6.1 | M625,M212,M503,M128,M203,M201,M211 | 普通 | 先由二十一条无序边的内积互异证明任何保 Gram 置换逐边固定，从两条边的交恢复各顶点，满秩使完整群平凡。把正谱支集含整个正半轴的势有限化，保留唯一全等类和非退化性。由单边分组与边微分的单射性取得十一维秩，交付至多二十一个互异正指数的实际最低者实例。
def M626 : Prop := finitePentWitness C1 [1,1,1,1,1,1,1] 21 11

-- TASK M627 | 七点平凡群的十一维开集 | 定理 9.3，9.6.2 | M626,M505,M103 | 普通 | 在七点无重合且满秩的形状空间中，去掉整体旋转给出十一维上界。对已经有限化的唯一非退化最低者应用权重微分的开集判据，并核查开集内类型保持、维数达到上界及逐点有限谱实现。此结论来自分岔构造，与下一节显式势允许并列最低者的结论分别验收，二者没有相互依赖。
def M627 : Prop := OpenPart 7 C1 [1,1,1,1,1,1,1] 11

def explicitSeven (t : ℝ) := 2*Real.exp (t/2) + (1/(10:ℝ)^8)*Real.exp ((10:ℝ)^8*(t-111/500))
def softSeven (t : ℝ) := 2*Real.exp (t/2)
def sevenCut : ℝ := 222001/1000000
def sevenBudget : ℝ := 39.59590
def sevenHalf (X : Points 7) := ∃ u : E, ‖u‖ = 1 ∧ Preserves X (halfTurn u)
def sevenThree (X : Points 7) := ∃ u : E, Mirror X u ∧ (fixed X u).ncard = 3

-- TASK M628 | 显式势试验构型和内积上界 | 9.5，D.6 | - | 普通 | 采用 cert/seven/points.json 和 witness.py 对应的有理球面坐标，逐项核对范数、互异性与最大内积。小指数项用有理多项式和余项估计，高指数项直接用试验点的严格内积上界。反向若一条边达到较大阈值，单条边上的高指数项已严格超过预算。后者也对允许重合的单位点列成立。
def M628 : Prop :=
  (∃ X : Points 7, Configuration X ∧ MaxLt X (111/500) ∧
    Energy (dot explicitSeven) X < 39.595888) ∧
  (∀ X : Points 7, UnitPoints X → Energy (dot explicitSeven) X ≤ sevenBudget →
    Configuration X ∧ MaxLt X sevenCut)

-- TASK M629 | 有非平凡对称的低能构型化归为两类 | 9.5.1 | M628,M716,M444,M320,M401 | 普通 | 由大圆角距界和忠实有限群作用选素数阶元素。三重轴通过两三角环相位比较转为三固定点反射。若反射只固定一点，固定它和标号配对后在闭空间中取最低者，利用试验阈值排除碰撞，通过受限驻定和参照比较得到第二镜面及半转。结论允许更换竞争者，但不能增加其指定势能量。
def M629 : Prop :=
  ∀ X : Points 7, Configuration X → ¬ Trivial X → Energy (dot explicitSeven) X ≤ sevenBudget →
    ∃ Y : Points 7, Configuration Y ∧ MaxLt Y sevenCut ∧ (sevenHalf Y ∨ sevenThree Y) ∧
      Energy (dot explicitSeven) Y ≤ Energy (dot explicitSeven) X

-- TASK M630 | 半转构型的三条投影直线与能量界 | 9.5.2，D.6 | - | 大数值 | 原证书位于 cert/seven/halfturn.cpp 与 witness.py。对最大内积不超过七点阈值的所有七点半转构型，只用两倍的半指数势交付严格大于预算的结论。半转轴、其他额外对称和标号均不预设，内积上界允许等号。阈值以原文精确有理数计，不能用较小的试验构型上界取代。
def M630 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut → sevenHalf X →
    sevenBudget < Energy (dot softSeven) X

-- TASK M631 | 三固定点镜面的低指数能量界 | 9.5.3–9.5.4，D.6 | - | 大数值 | 原证书位于 cert/seven/mirror.cpp 的两对镜像点入口与 witness.py。对恰有三个固定点且满足内积阈值的七点反射构型，交付仅用低指数项的严格能量界。固定点的位置和剩下两对的高度均不预设。应覆盖两个初始域及共用端点，不需要另一入口独立验证的一固定点分支。
def M631 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut → sevenThree X →
    sevenBudget < Energy (dot softSeven) X

-- TASK M632 | 显式双指数势的所有最低者 | 定理 9.4 | M628,M629,M630,M631 | 普通 | 将每个全局最低者与试验构型比较，先得到严格内积限制。若有非平凡对称，经两类化归得到能量不更高的新构型，其低指数项已严格超过预算，另一项处处为正，矛盾。核对两个势的指数和权重与公开题面完全一致。结论对所有可能并列的最低者成立，不蕴含特定最低者唯一。
def M632 : Prop := Sphere.Theorem94

-- TASK M633 | 七点必有一条极负内积边 | 引理 9.5，9.6.3，D.6 | M602 | 大数值 | 原证书位于 cert/seven/coeff.json、make.py 和 bern.cpp。对满足最大内积条件的任意七点构型，交付至少一条内积严格小于负五百分之三百九十一的边。不得加入平凡群、最低性或谱假设。结论只涉及几何，能独立用于重复内积分组。附录中的 extra/deep.py 仅用于交叉核对。
def M633 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut →
    ∃ i j : Fin 7, i < j ∧ ⟪X i,X j⟫ < -391/500

-- TASK M634 | 极负边的匹配及分组秩下界 | 9.6.3 | M633 | 普通 | 先由两条公共端点的极负边会造成过大的第三条内积推出匹配性，并排除对跖点。若某顶点上所有分组切向合力都消失，同高度层的圆周投影会迫使半转或三重旋转。每个极负内积值对应互不相交的非空列支撑，七点为奇数再由未匹配顶点贡献一列，得到比极负值数多一的秩下界。
def M634 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut → Trivial X →
    (∀ i j k, i ≠ j → i ≠ k → ⟪X i,X j⟫ < -391/500 → ⟪X i,X k⟫ < -391/500 → j = k) ∧
    EdgeRank X ((InnerValues X ∩ Set.Iio (-391/500)).ncard + 1) ∧ EdgeRank X 2

-- TASK M635 | 显式势附近的二维实现族 | 9.6.3 | M628,M629,M630,M631,M634,M212,M506,M203 | 普通 | 对显式势增加在单位指数区间有正密度的小扰动，利用试验构型与低能排除的余量保持全部最低者的类型与内积严格界。有限化后每条最低分支均非退化且边组秩至少为二。由有限个相对闭集覆盖正权重球选出持续最低的一支，缩小参数球取得两个独立方向和局部双 Lipschitz 的形状参数。
def M635 : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (γ : ℝ × ℝ → Points 7) (c C : ℝ),
    IsOpen U ∧ U.Nonempty ∧ 0 < c ∧ 0 < C ∧
    (∀ x ∈ U, Configuration (γ x) ∧ Trivial (γ x) ∧ MaxLt (γ x) sevenCut ∧
      FiniteRealizable (γ x) ∧ EdgeRank (γ x) 2) ∧
    ∀ x ∈ U, ∀ y ∈ U, c*dist x y ≤ dist (shape (γ x)) (shape (γ y)) ∧
      dist (shape (γ x)) (shape (γ y)) ≤ C*dist x y

end Sphere.Tasks
