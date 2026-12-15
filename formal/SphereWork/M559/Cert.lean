import SphereTasks.Common

namespace Sphere.Work.M559

def K_val : ℕ := 4096
def S_val : ℕ := 16777216

structure IV where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def ivZero : IV := ⟨0, 0⟩
def ivOne : IV := ⟨(S_val : ℤ), (S_val : ℤ)⟩
def ivAdd (a b : IV) : IV := ⟨a.lo + b.lo, a.hi + b.hi⟩
def ivNeg (a : IV) : IV := ⟨-a.hi, -a.lo⟩
def ivSub (a b : IV) : IV := ivAdd a (ivNeg b)

def ivMul (a b : IV) : IV :=
  if a == ivZero || b == ivZero then ivZero
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    let lo := min (min p1 p2) (min p3 p4)
    let hi := max (max p1 p2) (max p3 p4)
    ⟨lo / (S_val : ℤ), -((-hi) / (S_val : ℤ))⟩

def ivInv (a : IV) : IV :=
  let s2 : ℤ := (S_val : ℤ) * (S_val : ℤ)
  ⟨s2 / a.hi, -((-s2) / a.lo)⟩

def z0IV : IV := ⟨9472700, 9472702⟩
def r0IV : IV := ⟨13847126, 13847127⟩
def s2IV : IV := ⟨11863283, 11863284⟩

def zRingIV (i : Fin 8) : IV :=
  if i.1 < 4 then z0IV else ivNeg z0IV

def cosRingIV (i : Fin 8) : IV :=
  match i.1 with
  | 0 => ivOne
  | 1 => ivZero
  | 2 => ivNeg ivOne
  | 3 => ivZero
  | 4 => s2IV
  | 5 => ivNeg s2IV
  | 6 => ivNeg s2IV
  | _ => s2IV

def sinRingIV (i : Fin 8) : IV :=
  match i.1 with
  | 0 => ivZero
  | 1 => ivOne
  | 2 => ivZero
  | 3 => ivNeg ivOne
  | 4 => s2IV
  | 5 => s2IV
  | 6 => ivNeg s2IV
  | _ => ivNeg s2IV

abbrev IV3 := IV × IV × IV

def iv3Zero : IV3 := (ivZero, ivZero, ivZero)

def xIV (i : Fin 8) : IV3 :=
  (ivMul r0IV (cosRingIV i), ivMul r0IV (sinRingIV i), zRingIV i)

def ehIV (i : Fin 8) : IV3 :=
  (ivNeg (ivMul (zRingIV i) (cosRingIV i)), ivNeg (ivMul (zRingIV i) (sinRingIV i)), r0IV)

def epIV (i : Fin 8) : IV3 :=
  (ivNeg (sinRingIV i), cosRingIV i, ivZero)

def dotIV (u v : IV3) : IV :=
  ivAdd (ivAdd (ivMul u.1 v.1) (ivMul u.2.1 v.2.1)) (ivMul u.2.2 v.2.2)

def basisCoordIdx (a : Fin 13) : Bool × ℕ :=
  match a.1 with
  | 0 => (true, 2)
  | 1 => (true, 3)
  | 2 => (true, 4)
  | 3 => (true, 5)
  | 4 => (true, 6)
  | 5 => (true, 7)
  | 6 => (false, 1)
  | 7 => (false, 2)
  | 8 => (false, 3)
  | 9 => (false, 4)
  | 10 => (false, 5)
  | 11 => (false, 6)
  | _ => (false, 7)

def bvecIV (a : Fin 13) (i : Fin 8) : IV3 :=
  let info := basisCoordIdx a
  if i.1 = info.2 then (if info.1 then ehIV i else epIV i)
  else iv3Zero

def edgeBilinIV (a b : Fin 13) (i j : Fin 8) : IV :=
  let t := dotIV (xIV i) (xIV j)
  let omt := ivSub ivOne t
  let inv1 := ivInv omt
  let inv2 := ivMul inv1 inv1
  let ua_i := bvecIV a i
  let ua_j := bvecIV a j
  let vb_i := bvecIV b i
  let vb_j := bvecIV b j
  let eda := ivAdd (dotIV ua_i (xIV j)) (dotIV (xIV i) ua_j)
  let edb := ivAdd (dotIV vb_i (xIV j)) (dotIV (xIV i) vb_j)
  let term1 := ivMul (ivMul eda edb) inv2
  let inner_uv := ivAdd (dotIV ua_i vb_j) (dotIV vb_i ua_j)
  let inner_diag := ivAdd (dotIV ua_i vb_i) (dotIV ua_j vb_j)
  let term2 := ivMul (ivSub inner_uv (ivMul t inner_diag)) inv1
  ivAdd term1 term2

def hessianIV (a b : Fin 13) : IV :=
  (List.finRange 8).foldl (fun acc i =>
    ((List.finRange 8).filter (fun j => i < j)).foldl (fun s j =>
      ivAdd s (edgeBilinIV a b i j)) acc) ivZero

def rRows : List (List ℤ) := [
  [7119, 3460, 1173, -845, -845, 1173, 0, 0, 0, -581, -2686, 2686, 581],
  [0, 6221, 690, 1812, -497, -1620, 0, 0, 0, 987, 829, -4566, 2750],
  [0, 0, 6987, 3488, 1953, 3488, -2736, -591, 591, 0, 369, 0, -369],
  [0, 0, 0, 5875, 3064, 694, 4879, -2903, -1055, -388, -861, 1795, -546],
  [0, 0, 0, 0, 6042, 2627, -906, 4828, -2820, 197, 10, -910, 704],
  [0, 0, 0, 0, 0, 5208, 846, -859, 4838, 390, 725, -1805, 689],
  [0, 0, 0, 0, 0, 0, 5735, -1218, -2127, 1353, 1852, -2861, -1158],
  [0, 0, 0, 0, 0, 0, 0, 5605, -2169, -1507, 1171, 1889, -2564],
  [0, 0, 0, 0, 0, 0, 0, 0, 4865, -2155, -1332, 2485, -764],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 7438, -4200, 996, -4244],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5674, -33, -4859],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3380, -968],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2313]
]

def rMat (k j : Fin 13) : ℤ :=
  (rRows.getD k.1 []).getD j.1 0

def cShiftInt : ℤ := (S_val : ℤ) / 32

def modelEntryInt (a b : Fin 13) : ℤ :=
  (if a = b then cShiftInt else 0) +
    (List.finRange 13).foldl (fun acc k => acc + rMat k a * rMat k b) 0

def entryErrInt (a b : Fin 13) : ℤ :=
  let h := hessianIV a b
  let m := modelEntryInt a b
  max (|m - h.lo|) (|h.hi - m|)

def rowErrInt (a : Fin 13) : ℤ :=
  (List.finRange 13).foldl (fun acc b => acc + entryErrInt a b) 0

def colErrInt (b : Fin 13) : ℤ :=
  (List.finRange 13).foldl (fun acc a => acc + entryErrInt a b) 0

def omtPosCheck : Bool :=
  (List.finRange 8).all fun i =>
    ((List.finRange 8).filter (fun j => i < j)).all fun j =>
      decide (0 < (ivSub ivOne (dotIV (xIV i) (xIV j))).lo)

def symMarginCheck : Bool :=
  (List.finRange 13).all fun a => decide (rowErrInt a + colErrInt a < 2 * cShiftInt)

def certCheck : Bool := omtPosCheck && symMarginCheck

lemma omtPos_ok : omtPosCheck = true := by decide +kernel
lemma symMargin_ok : symMarginCheck = true := by decide +kernel
lemma cert_ok : certCheck = true := by
  simp [certCheck, omtPos_ok, symMargin_ok]

end Sphere.Work.M559
