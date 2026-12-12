import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real polynomial identities for Sections 3.5.3–3.5.5.
    The arguments E and C are centered sums, B denotes B_*.
    The use of Q as a scalar is local to the trace identity. -/
namespace DesignReduction
noncomputable def F (x : ℝ) := x * (7 / 5 - x)^2

theorem pair (u z b : ℝ) :
    F (u-z+2*b) + F (u-z-2*b) =
    2 * (F u - (3*u^2-28/5*u+49/25)*z + (3*u-14/5)*z^2 - z^3
        + 4*(3*(u-z)-14/5)*b^2) := by
  unfold F
  ring

noncomputable def edgeSum (d E C B : ℝ) :=
  let s := 2+d
  let u := (1+2*d)/3
  2*(6*F u + (3*u-14/5)*E - C + 4*((3*u+s-14/5-3/4)*2*d*(1-d)-3*B))

noncomputable def rhs (d E C B : ℝ) :=
  499/75 - 1897/1200*d - 647/240*d^2 + 37/12*d^3 +
  ((32/5-2*d)*E-9*C-12*B)/32

noncomputable def G (d E C : ℝ) :=
  8*(254 - 1347*d - 3090*d^2 + 3400*d^3)/225 + (41/5-4*d)*E - 8*C

theorem cancel (d E C B : ℝ) :
    32*(rhs d E C B - (63/10 + edgeSum d E C B / 64)) = G d E C := by
  unfold rhs edgeSum G F
  ring

theorem necessary (d E C B : ℝ)
    (h : 63/10 + edgeSum d E C B / 64 ≤ rhs d E C B) : 0 ≤ G d E C := by
  rw [← cancel d E C B]
  linarith

theorem determinant (d U V W a b c : ℝ) :
    ((1-d)*U+V*W+2*a^2)*b^2+((1-d)*V+U*W+2*a^2)*c^2+
      6*a*b*c-(b^2-c^2)^2-(U*V-a^2)*(b^2+c^2) =
    (U*((1+d-V)-2*d)+V*W+3*a^2)*b^2+(V*((1+d-U)-2*d)+U*W+3*a^2)*c^2+
      6*a*b*c-(b^2-c^2)^2 := by ring

theorem blockSum (a r t : ℝ) :
    (a-(r+t)/4)^2+(a-(r-t)/4)^2+(a+(r-t)/4)^2+(a+(r+t)/4)^2 =
    4*a^2+(r^2+t^2)/4 := by ring

theorem traceIdentity (E s L l Q : ℝ) :
    2*(E+s^2/3+2*L-2*(Q+l^2)+l^2)-(s-l)^2 =
      2*E-s^2/3+4*L+(2*s-3*l)*l-4*Q := by ring

theorem gapIdentity (d E L : ℝ) :
    (1+2*d)^2/3+E-4*L =
    (1-4*d)^2/3+E+4*(d*(1-d)-L) := by ring

theorem layers (x y E J t : ℝ) (a : x+y=2*t) (b : E+4*x=J+4*y) :
    x=t-(E-J)/8 ∧ y=t+(E-J)/8 := by constructor <;> linarith

end DesignReduction
#print axioms DesignReduction.pair
#print axioms DesignReduction.cancel
#print axioms DesignReduction.necessary
#print axioms DesignReduction.determinant
#print axioms DesignReduction.blockSum
#print axioms DesignReduction.traceIdentity
#print axioms DesignReduction.gapIdentity
#print axioms DesignReduction.layers
