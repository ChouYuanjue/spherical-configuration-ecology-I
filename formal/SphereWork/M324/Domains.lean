import SphereWork.M324.Program

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- Only a three-vertex path and two disjoint pairs are specified.
The remaining entries can include additional strong edges. -/

def Strong (w : Table) (i j : Vertex) : Prop := 607 / 1000 ≤ w i j

structure PairCase (w : Table) : Prop where
  a : Strong w 0 1
  b : Strong w 1 2
  c : Strong w 3 4
  d : Strong w 5 6
  left : w 1 2 ≤ w 0 1
  first : w 0 3 ≤ w 0 4
  second : w 0 5 ≤ w 0 6

def light (i j : Vertex) := shift i j (-270701822747184)
def heavy (i j : Vertex) := shift i j 607000000000000

def pairGates : Gates :=
  ![spike 0 (2 * scale), heavy 0 1, light 0 2, light 0 3,
    light 0 4, light 0 5, light 0 6, heavy 1 2,
    light 1 3, light 1 4, light 1 5, light 1 6,
    light 2 3, light 2 4, light 2 5, light 2 6,
    heavy 3 4, light 3 5, light 3 6, light 4 5,
    light 4 6, heavy 5 6, diff 0 1 1 2, diff 0 4 0 3,
    diff 0 6 0 5]

private lemma constant_gate (w : Table) : 0 ≤ dot (coords w) (spike 0 (2 * scale)) := by
  rw [dot_spike]
  norm_num [coords, scale]

private lemma light_gate {w : Table} (hw : Moments w) (i j : Vertex) :
    0 ≤ dot (coords w) (light i j) := by
  rw [light, dot_shift hw]
  norm_num [scale]
  linarith only [hw.lower i j]

private lemma heavy_gate {w : Table} (hw : Moments w) {i j : Vertex} (hs : Strong w i j) :
    0 ≤ dot (coords w) (heavy i j) := by
  rw [heavy, dot_shift hw]
  norm_num [scale]
  unfold Strong at hs
  linarith only [hs]

private lemma diff_gate {w : Table} (hw : Moments w) {i j s t : Vertex} (hs : w s t ≤ w i j) :
    0 ≤ dot (coords w) (diff i j s t) := by
  rw [dot_diff hw]
  exact mul_nonneg (by norm_num [scale]) (sub_nonneg.mpr hs)

lemma pair_gates {w : Table} (hw : Moments w) (hp : PairCase w) (i : Fin 25) :
    0 ≤ dot (coords w) (pairGates i) := by
  fin_cases i <;> simp [pairGates]
  · exact constant_gate w
  · exact heavy_gate hw hp.a
  · exact light_gate hw 0 2
  · exact light_gate hw 0 3
  · exact light_gate hw 0 4
  · exact light_gate hw 0 5
  · exact light_gate hw 0 6
  · exact heavy_gate hw hp.b
  · exact light_gate hw 1 3
  · exact light_gate hw 1 4
  · exact light_gate hw 1 5
  · exact light_gate hw 1 6
  · exact light_gate hw 2 3
  · exact light_gate hw 2 4
  · exact light_gate hw 2 5
  · exact light_gate hw 2 6
  · exact heavy_gate hw hp.c
  · exact light_gate hw 3 5
  · exact light_gate hw 3 6
  · exact light_gate hw 4 5
  · exact light_gate hw 4 6
  · exact heavy_gate hw hp.d
  · exact diff_gate hw hp.left
  · exact diff_gate hw hp.first
  · exact diff_gate hw hp.second

-- Target signed entries, in the same labels as pairGates, scaled by 10^15.
def targets : List (Vertex × Vertex × ℤ) :=
  [(0, 1, 790276231128990),
   (0, 2, -249073042974882),
   (0, 3, -270701822747184),
   (0, 4, 500100228670129),
   (0, 5, -270701822747184),
   (0, 6, 500100228670129),
   (1, 2, 790276231128990),
   (1, 3, -145138115564495),
   (1, 4, -145138115564495),
   (1, 5, -145138115564495),
   (1, 6, -145138115564495),
   (2, 3, 500100228670129),
   (2, 4, -270701822747184),
   (2, 5, 500100228670129),
   (2, 6, -270701822747184),
   (3, 4, 957869854820775),
   (3, 5, 166666666666667),
   (3, 6, -208796811845892),
   (4, 5, -208796811845892),
   (4, 6, 166666666666667),
   (5, 6, 957869854820775)]

def squareTerm (d : Vertex × Vertex × ℤ) : Term :=
  let v := shift d.1 d.2.1 d.2.2
  ⟨3 * scale, unitRow, v, v⟩

def pairObjective : Cubic := targets.map squareTerm

end Sphere.Proofs.M324Work
