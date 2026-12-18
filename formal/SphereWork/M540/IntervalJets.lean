import SphereWork.M540.Jet
import SphereWork.M540.Intervals

namespace Sphere.Work.M540

open Sphere.Work.M540.Reused

structure IJet where
  c0 : IV
  c1 : IV
  c2 : IV
  c3 : IV
  c4 : IV

namespace IJet

def zeroI : IV := ivRat 0 1

lemma zero_mem : InIV zeroI (0 : ℝ) := by
  unfold zeroI
  simpa using (inIV_ivRat (p:=0) (q:=1) (by decide))

def con (A : IV) : IJet := ⟨A,zeroI,zeroI,zeroI,zeroI⟩
def varBox : IJet := ⟨zeroI,oneIV,zeroI,zeroI,zeroI⟩

def plus (A B : IJet) : IJet :=
  ⟨ivAdd A.c0 B.c0,ivAdd A.c1 B.c1,ivAdd A.c2 B.c2,ivAdd A.c3 B.c3,ivAdd A.c4 B.c4⟩
def minus (A : IJet) : IJet := ⟨ivNeg A.c0,ivNeg A.c1,ivNeg A.c2,ivNeg A.c3,ivNeg A.c4⟩

def times (A B : IJet) : IJet :=
  ⟨ivMul A.c0 B.c0,
    ivAdd (ivMul A.c1 B.c0) (ivMul A.c0 B.c1),
    ivAdd (ivAdd (ivMul A.c2 B.c0) (ivScale (ivMul A.c1 B.c1) 2)) (ivMul A.c0 B.c2),
    ivAdd (ivAdd (ivAdd (ivMul A.c3 B.c0) (ivScale (ivMul A.c2 B.c1) 3))
      (ivScale (ivMul A.c1 B.c2) 3)) (ivMul A.c0 B.c3),
    ivAdd (ivAdd (ivAdd (ivAdd (ivMul A.c4 B.c0) (ivScale (ivMul A.c3 B.c1) 4))
      (ivScale (ivMul A.c2 B.c2) 6)) (ivScale (ivMul A.c1 B.c3) 4)) (ivMul A.c0 B.c4)⟩

def positive (I : IV) : Prop := 0 < I.1 ∧ 0 < I.2

instance (I : IV) : Decidable (positive I) := inferInstanceAs (Decidable (0 < I.1 ∧ 0 < I.2))

def quot (I J : IV) : IV := ivMul I (ivRecip J)

lemma quot_mem {I J : IV} {x y : ℝ} (hI : InIV I x) (hJ : InIV J y)
    (hp : positive J) : InIV (quot I J) (x/y) := by
  rw [div_eq_mul_inv]
  exact inIV_ivMul hI (inIV_recip hJ hp.1 hp.2)

def reciprocal (A : IJet) : IJet :=
  let B0 := ivRecip A.c0
  let B1 := quot (ivMul (ivNeg A.c1) B0) A.c0
  let B2 := quot (ivNeg (ivAdd (ivMul (ivScale A.c1 2) B1) (ivMul A.c2 B0))) A.c0
  let B3 := quot (ivNeg (ivAdd (ivAdd (ivMul (ivScale A.c1 3) B2) (ivMul (ivScale A.c2 3) B1))
    (ivMul A.c3 B0))) A.c0
  let B4 := quot (ivNeg (ivAdd (ivAdd (ivAdd (ivMul (ivScale A.c1 4) B3) (ivMul (ivScale A.c2 6) B2))
    (ivMul (ivScale A.c3 4) B1)) (ivMul A.c4 B0))) A.c0
  ⟨B0,B1,B2,B3,B4⟩

def rootDen (A : IJet) : IV := ivScale (ivRoot A.c0) 2

def radical (A : IJet) : IJet :=
  let B0 := ivRoot A.c0
  let D := rootDen A
  let B1 := quot A.c1 D
  let B2 := quot (ivSub A.c2 (ivScale (ivSq B1) 2)) D
  let B3 := quot (ivSub A.c3 (ivMul (ivScale B1 6) B2)) D
  let B4 := quot (ivSub (ivSub A.c4 (ivMul (ivScale B1 8) B3)) (ivScale (ivSq B2) 6)) D
  ⟨B0,B1,B2,B3,B4⟩

def exp (A : IJet) : IJet :=
  let B0 := ivExp A.c0
  let B1 := ivMul A.c1 B0
  let B2 := ivAdd (ivMul A.c2 B0) (ivMul A.c1 B1)
  let B3 := ivAdd (ivAdd (ivMul A.c3 B0) (ivMul (ivScale A.c2 2) B1)) (ivMul A.c1 B2)
  let B4 := ivAdd (ivAdd (ivAdd (ivMul A.c4 B0) (ivMul (ivScale A.c3 3) B1))
    (ivMul (ivScale A.c2 3) B2)) (ivMul A.c1 B3)
  ⟨B0,B1,B2,B3,B4⟩

structure Bounds (A : IJet) {f : ℝ → ℝ} (J : Jet f) : Prop where
  z : InIV A.c0 J.c0
  o : InIV A.c1 J.c1
  t : InIV A.c2 J.c2
  th : InIV A.c3 J.c3
  fo : InIV A.c4 J.c4

lemma pos_of_bounds {A : IV} {x : ℝ} (h : InIV A x) (hp : positive A) : 0 < x := by
  apply lt_of_iv_lo h
  simpa using (show (0:ℝ) < (A.1:ℝ) by exact_mod_cast hp.1)

lemma plus_sound {A B : IJet} {f g : ℝ → ℝ} {J : Jet f} {K : Jet g}
    (ha : Bounds A J) (hb : Bounds B K) : Bounds (plus A B) (J.add K) :=
  ⟨inIV_ivAdd ha.z hb.z, inIV_ivAdd ha.o hb.o, inIV_ivAdd ha.t hb.t,
    inIV_ivAdd ha.th hb.th,inIV_ivAdd ha.fo hb.fo⟩

lemma minus_sound {A : IJet} {f : ℝ → ℝ} {J : Jet f}
    (h : Bounds A J) : Bounds (minus A) J.neg :=
  ⟨inIV_ivNeg h.z,inIV_ivNeg h.o,inIV_ivNeg h.t,inIV_ivNeg h.th,inIV_ivNeg h.fo⟩

lemma times_sound {A B : IJet} {f g : ℝ → ℝ} {J : Jet f} {K : Jet g}
    (ha : Bounds A J) (hb : Bounds B K) : Bounds (times A B) (J.mul K) := by
  constructor
  · exact inIV_ivMul ha.z hb.z
  · exact inIV_ivAdd (inIV_ivMul ha.o hb.z) (inIV_ivMul ha.z hb.o)
  · simpa only [times,Jet.mul,Int.cast_ofNat] using
      inIV_ivAdd (inIV_ivAdd (inIV_ivMul ha.t hb.z)
        (inIV_ivScale 2 (inIV_ivMul ha.o hb.o))) (inIV_ivMul ha.z hb.t)
  · simpa only [times,Jet.mul,Int.cast_ofNat] using
      inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul ha.th hb.z)
        (inIV_ivScale 3 (inIV_ivMul ha.t hb.o))) (inIV_ivScale 3 (inIV_ivMul ha.o hb.t)))
        (inIV_ivMul ha.z hb.th)
  · simpa only [times,Jet.mul,Int.cast_ofNat] using
      inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul ha.fo hb.z)
        (inIV_ivScale 4 (inIV_ivMul ha.th hb.o))) (inIV_ivScale 6 (inIV_ivMul ha.t hb.t)))
        (inIV_ivScale 4 (inIV_ivMul ha.o hb.th))) (inIV_ivMul ha.z hb.fo)

lemma reciprocal_sound {A : IJet} {f : ℝ → ℝ} {J : Jet f}
    (h : Bounds A J) (hp : positive A.c0) :
    Bounds (reciprocal A) (J.inv (pos_of_bounds h.z hp).ne') := by
  have b0 := inIV_recip h.z hp.1 hp.2
  have b1 := quot_mem (inIV_ivMul (inIV_ivNeg h.o) b0) h.z hp
  have b2 := quot_mem (inIV_ivNeg (inIV_ivAdd (inIV_ivMul (inIV_ivScale 2 h.o) b1)
    (inIV_ivMul h.t b0))) h.z hp
  have b3 := quot_mem (inIV_ivNeg (inIV_ivAdd (inIV_ivAdd (inIV_ivMul (inIV_ivScale 3 h.o) b2)
    (inIV_ivMul (inIV_ivScale 3 h.t) b1)) (inIV_ivMul h.th b0))) h.z hp
  have b4 := quot_mem (inIV_ivNeg (inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul (inIV_ivScale 4 h.o) b3)
    (inIV_ivMul (inIV_ivScale 6 h.t) b2)) (inIV_ivMul (inIV_ivScale 4 h.th) b1)) (inIV_ivMul h.fo b0))) h.z hp
  constructor
  · exact b0
  · exact b1
  · simpa only [reciprocal,Jet.inv,Jet.i2,Jet.i1,Jet.i0,Int.cast_ofNat] using b2
  · simpa only [reciprocal,Jet.inv,Jet.i3,Jet.i2,Jet.i1,Jet.i0,Int.cast_ofNat] using b3
  · simpa only [reciprocal,Jet.inv,Jet.i4,Jet.i3,Jet.i2,Jet.i1,Jet.i0,Int.cast_ofNat] using b4

lemma radical_sound {A : IJet} {f : ℝ → ℝ} {J : Jet f}
    (h : Bounds A J) (hp : positive A.c0) (hd : positive (rootDen A)) :
    Bounds (radical A) (J.root (pos_of_bounds h.z hp)) := by
  have b0 := inIV_root h.z hp.1.le hp.2.le (pos_of_bounds h.z hp).le
  have den := inIV_ivScale 2 b0
  have b1 := quot_mem h.o den hd
  have b2 := quot_mem (inIV_ivSub h.t (inIV_ivScale 2 (inIV_ivSq b1))) den hd
  have b3 := quot_mem (inIV_ivSub h.th (inIV_ivMul (inIV_ivScale 6 b1) b2)) den hd
  have b4 := quot_mem (inIV_ivSub (inIV_ivSub h.fo (inIV_ivMul (inIV_ivScale 8 b1) b3))
    (inIV_ivScale 6 (inIV_ivSq b2))) den hd
  constructor
  · exact b0
  · simpa only [radical,rootDen,Jet.root,Jet.r1,Jet.r0,Int.cast_ofNat] using b1
  · simpa only [radical,rootDen,Jet.root,Jet.r2,Jet.r1,Jet.r0,Int.cast_ofNat] using b2
  · simpa only [radical,rootDen,Jet.root,Jet.r3,Jet.r2,Jet.r1,Jet.r0,Int.cast_ofNat] using b3
  · simpa only [radical,rootDen,Jet.root,Jet.r4,Jet.r3,Jet.r2,Jet.r1,Jet.r0,Int.cast_ofNat] using b4

lemma exp_sound {A : IJet} {f : ℝ → ℝ} {J : Jet f}
    (h : Bounds A J) (hp : -32*S_val ≤ A.c0.1 ∧ A.c0.2 ≤ 32*S_val) :
    Bounds (exp A) J.exp := by
  have b0 := inIV_ivExp h.z hp
  have b1 := inIV_ivMul h.o b0
  have b2 := inIV_ivAdd (inIV_ivMul h.t b0) (inIV_ivMul h.o b1)
  have b3 := inIV_ivAdd (inIV_ivAdd (inIV_ivMul h.th b0) (inIV_ivMul (inIV_ivScale 2 h.t) b1))
    (inIV_ivMul h.o b2)
  have b4 := inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul h.fo b0)
    (inIV_ivMul (inIV_ivScale 3 h.th) b1)) (inIV_ivMul (inIV_ivScale 3 h.t) b2))
    (inIV_ivMul h.o b3)
  constructor
  · exact b0
  · exact b1
  · exact b2
  · simpa only [exp,Jet.exp,Jet.e3,Jet.e2,Jet.e1,Jet.e0,Int.cast_ofNat] using b3
  · simpa only [exp,Jet.exp,Jet.e4,Jet.e3,Jet.e2,Jet.e1,Jet.e0,Int.cast_ofNat] using b4

end IJet
end Sphere.Work.M540
