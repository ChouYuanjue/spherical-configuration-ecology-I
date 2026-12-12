import SphereTasks.Part5B

noncomputable section
namespace Sphere.Tasks
namespace Coding

variable {n : ℕ}

def valency (G : Fin n → Fin n → Prop) (v : Fin n) : ℕ :=
  {i | G v i}.ncard

def marked (G : Fin n → Fin n → Prop) (v i j : Fin n) : Prop :=
  i ≠ j ∧ G v i ∧ G v j ∧ (G i j ∨ ∃ z, z ≠ v ∧ ¬ G v z ∧ G i z ∧ G j z)

/-- The triangle count here uses ordered pairs. Each triangle counts twice. -/
structure Eligible (G : Fin n → Fin n → Prop) : Prop where
  loopless : ∀ i, ¬ G i i
  symmetric : ∀ i j, G i j → G j i
  edge : ∃ i j, G i j
  degrees : ∀ i, valency G i = 0 ∨ valency G i = 3 ∨ valency G i = 4
  common : ∀ i j, i ≠ j → {z | G i z ∧ G j z}.ncard ≤ 2
  triangles : ∀ v, {e : Fin n × Fin n | G v e.1 ∧ G v e.2 ∧ G e.1 e.2}.ncard ≤
    if valency G v = 3 then 2 else 6
  partners : ∀ v i, {j | marked G v i j}.ncard ≤ 2
  noTriple : ∀ v, valency G v = 4 → ∀ i j l, marked G v i j → marked G v j l → ¬ marked G v l i

inductive Diagram where
  | g6A | g7A | g7B | g8A | g8B | g8C | g8D | g8E | g8F
  | g8G | g8H | g8I | g8J | g8K | g8L | g8M
  deriving DecidableEq

def rows : Diagram → List (List ℕ)
  | .g6A => [[1,2,3],[0,2,4],[0,1,5],[0,4,5],[1,3,5],[2,3,4]]
  | .g7A => [[1,2,3,4],[0,2,3,5],[0,1,4,5],[0,1,6],[0,2,6],[1,2,6],[3,4,5]]
  | .g7B => [[1,2,3,4],[0,2,5],[0,1,6],[0,4,5],[0,3,6],[1,3,6],[2,4,5]]
  | .g8A => [[1,2,3,4],[0,2,3,5],[0,1,4,6],[0,1,5,7],[0,2,6,7],[1,3,6,7],[2,4,5,7],[3,4,5,6]]
  | .g8B => [[1,2,3,4],[0,2,3,5],[0,1,4,6],[0,1,5,7],[0,2,6,7],[1,3,6,7],[2,4,5],[3,4,5]]
  | .g8C => [[1,2,3,4],[0,2,3,5],[0,1,4,5],[0,1,6,7],[0,2,6],[1,2,7],[3,4,7],[3,5,6]]
  | .g8D => [[1,2,3,4],[0,2,3,5],[0,1,4,6],[0,1,5,7],[0,2,7],[1,3,6],[2,5,7],[3,4,6]]
  | .g8E => [[1,2,4,5],[0,2,4,6],[0,1,5,7],[4,5,6,7],[0,1,3],[0,2,3],[1,3,7],[2,3,6]]
  | .g8F => [[1,4,5,6],[0,4,5,7],[3,4,6,7],[2,5,6,7],[0,1,2],[0,1,3],[0,2,3],[1,2,3]]
  | .g8G => [[1,2,3,4],[0,2,3,5],[0,1,6],[0,1,7],[0,6,7],[1,6,7],[2,4,5],[3,4,5]]
  | .g8H => [[1,2,3,4],[0,2,5,6],[0,1,7],[0,4,5],[0,3,7],[1,3,6],[1,5,7],[2,4,6]]
  | .g8I => [[2,3,4,5],[2,3,6,7],[0,1,4],[0,1,5],[0,2,6],[0,3,7],[1,4,7],[1,5,6]]
  | .g8J => [[2,3,4,5],[2,3,6,7],[0,1,4],[0,1,6],[0,2,7],[0,6,7],[1,3,5],[1,4,5]]
  | .g8K => [[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,7],[2,6,7],[3,5,7],[4,5,6]]
  | .g8L => [[1,2,3],[0,4,5],[0,4,6],[0,5,6],[1,2,7],[1,3,7],[2,3,7],[4,5,6]]
  | .g8M => [[1,2,3],[0,4,5],[0,4,6],[0,5,7],[1,2,7],[1,3,6],[2,5,7],[3,4,6]]

/-- Labels in the table are mapped to original vertices by p. Missing rows are empty. -/
def Realizes (G : Fin n → Fin n → Prop) (D : Diagram) : Prop :=
  (rows D).length ≤ n ∧ ∃ p : Equiv.Perm (Fin n), ∀ i j,
    G (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD [])

def relabel (G : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Fin n → Fin n → Prop :=
  fun i j => G (p i) (p j)

def requiredDegree (k f i : ℕ) : ℕ := if i < f then 4 else if i < k then 3 else 0

def byDegree (G : Fin n → Fin n → Prop) (k f : ℕ) : Prop :=
  ∀ i, valency G i = requiredDegree k f i.val

def prefixOrder (G : Fin n → Fin n → Prop) : Prop :=
  ∀ i a b, i < a → a.val + 1 = b.val → valency G a = valency G b →
    (∀ h, h < i → (G h a ↔ G h b)) → G i b → G i a

/-- A partial table stores all neighbours of the processed vertices. -/
def knownAt (A : List (List ℕ)) (i j : ℕ) : Bool :=
  (A[i]?.getD []).contains j || (A[j]?.getD []).contains i

def near (A : List (List ℕ)) (k i : ℕ) : List ℕ :=
  (List.range k).filter (knownAt A i)

def localTest (k f : ℕ) (A : List (List ℕ)) : Bool :=
  (List.range k).all fun v =>
    let N := near A k v
    decide (N.length ≤ requiredDegree k f v) &&
    (List.range v).all (fun w => decide ((N.filter (knownAt A w)).length ≤ 2)) &&
    decide (((N.flatMap fun i => N.filter (knownAt A i)).length) ≤
      if v < f then 6 else 2)

def chooseCols : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs =>
    (chooseCols r xs).map (x :: ·) ++ chooseCols (r + 1) xs

def nextRows (k f : ℕ) (A : List (List ℕ)) : List (List (List ℕ)) :=
  let i := A.length
  let left := near A k i
  let free := (List.range k).filter fun j =>
    decide (i < j ∧ (near A k j).length < requiredDegree k f j)
  let choices := chooseCols (requiredDegree k f i - left.length) free
  let ordered := choices.filter fun C => C.all fun b =>
    let a := b - 1
    decide (i < a ∧ requiredDegree k f a = requiredDegree k f b ∧ near A k a = near A k b) == false ||
      C.contains a
  (ordered.map fun C => A ++ [left ++ C]).filter (localTest k f)

/-- Search starts with the empty table. Exactly one row is appended per step. -/
def tableSearch (k f : ℕ) : ℕ → List (List (List ℕ))
  | 0 => [[]]
  | d + 1 => (tableSearch k f d).flatMap (nextRows k f)

def represents (G : Fin n → Fin n → Prop) (A : List (List ℕ)) : Prop :=
  ∀ i j, G i j ↔ j.val ∈ (A[i.val]?.getD [])

def branchCover (k f : ℕ) : Prop :=
  ∀ {m : ℕ}, (m = 7 ∨ m = 8) → k ≤ m → ∀ G : Fin m → Fin m → Prop, Eligible G →
    ∀ A ∈ tableSearch k f k, represents G A → ∃ D : Diagram, Realizes G D

end Coding
open Coding

-- TASK M160 | 有效顶点、度数奇偶性与按度重排 | 8.1，编码附录第 6 节 | - | 普通 | 将度数四、三、零的顶点依次编号。由至少一条边推出有效顶点不少于四个，计数有向边得到三度点数为偶数。将全部局部条件沿置换传递。
def M160 : Prop :=
  ∀ {n : ℕ}, (n = 7 ∨ n = 8) → ∀ G : Fin n → Fin n → Prop, Eligible G →
    ∃ k f, 4 ≤ k ∧ k ≤ n ∧ f ≤ k ∧ (k - f) % 2 = 0 ∧
      ∃ p : Equiv.Perm (Fin n), Eligible (relabel G p) ∧ byDegree (relabel G p) k f

-- TASK M161 | 同度顶点的列次序 | 8.1，编码附录第 6 节 | - | 普通 | 在所有保持所给度数序列的重排中选取上三角邻接串字典序最大的一个。若有同度且此前各行相同的两相邻列违反列次序，交换相应顶点得到更大串。
def M161 : Prop :=
  ∀ {n k f : ℕ} (G : Fin n → Fin n → Prop), Eligible G → byDegree G k f →
    ∃ p : Equiv.Perm (Fin n), Eligible (relabel G p) ∧ byDegree (relabel G p) k f ∧
      prefixOrder (relabel G p)

-- TASK M162 | 接触图逐行搜索的完备性 | 8.1，编码附录第 6 节 | - | 普通 | 对已填行数归纳。真实邻接表的每一行都能通过剩余度数、相同前缀列以及局部共邻和三角形测试。证明归纳不变量时要分别处理已填顶点和尚未处理的顶点。
def M162 : Prop :=
  ∀ {n k f : ℕ}, (n = 7 ∨ n = 8) → 4 ≤ k → k ≤ n → f ≤ k →
    ∀ G : Fin n → Fin n → Prop, Eligible G → byDegree G k f → prefixOrder G →
      ∃ A ∈ tableSearch k f k, represents G A

-- TASK M163 | 四至七个有效顶点的有限图穷尽 | 8.1，编码附录第 6 节 | - | 普通 | 对四至七个有效顶点和可行的四度点数量分别检查搜索结果。四、五点无解，六、七点共剩五份标号，逐份给出到 6A、7A、7B 的置换。
def M163 : Prop :=
  ∀ k f : ℕ, 4 ≤ k → k ≤ 7 → f ≤ k → (k - f) % 2 = 0 → branchCover k f

-- TASK M164 | 八顶点图中四度点数为零的分类 | 8.1，编码附录第 6 节 | - | 普通 | 固定最前 0 个顶点度数为四，其余为三。逐行列出满足局部条件的标号，通过标出对条件后有 14 份。逐份构造与 8K、8L、8M 中某图等价的置换，核对全部邻接与非邻接。
def M164 : Prop := branchCover 8 0

-- TASK M165 | 八顶点图中四度点数为二的分类 | 8.1，编码附录第 6 节 | - | 普通 | 固定最前 2 个顶点度数为四，其余为三。逐行列出满足局部条件的标号，通过标出对条件后有 8 份。逐份构造与 8G、8H、8I、8J 中某图等价的置换，核对全部邻接与非邻接。
def M165 : Prop := branchCover 8 2

-- TASK M166 | 八顶点图中四度点数为四的分类 | 8.1，编码附录第 6 节 | - | 普通 | 固定最前 4 个顶点度数为四，其余为三。逐行列出满足局部条件的标号，通过标出对条件后有 20 份。逐份构造与 8C、8D、8E、8F 中某图等价的置换，核对全部邻接与非邻接。
def M166 : Prop := branchCover 8 4

-- TASK M167 | 八顶点图中四度点数为六的分类 | 8.1，编码附录第 6 节 | - | 普通 | 固定最前 6 个顶点度数为四，其余为三。逐行列出满足局部条件的标号，通过标出对条件后有 12 份。逐份构造与 8B 中某图等价的置换，核对全部邻接与非邻接。
def M167 : Prop := branchCover 8 6

-- TASK M168 | 八顶点图中四度点数为八的分类 | 8.1，编码附录第 6 节 | - | 普通 | 固定最前 8 个顶点度数为四，其余为三。逐行列出满足局部条件的标号，通过标出对条件后有 3 份。逐份构造与 8A 中某图等价的置换，核对全部邻接与非邻接。
def M168 : Prop := branchCover 8 8

-- TASK M169 | 十六张接触图的覆盖 | 8.1，编码附录第 6 节 | M160,M161,M162,M163,M164,M165,M166,M167,M168 | 组合 | 先按度数重排，再修正同度顶点次序，应用逐行搜索的完备性。按有效点数和四度点数取相应分支，将三次置换依次复合，保留孤立点。
def M169 : Prop :=
  ∀ {n : ℕ}, (n = 7 ∨ n = 8) → ∀ G : Fin n → Fin n → Prop, Eligible G →
    ∃ D : Diagram, Realizes G D

end Sphere.Tasks
