import SphereWork.M324.Comparison

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- The labelled order used in the certificate is 1,0,2,3,6,5,4 in
Sphere.reference7. In particular the active edges are 03,05,24,26. -/

def rename7 : Vertex → Vertex := ![1,0,2,3,6,5,4]

private theorem rename_inv (i : Vertex) : rename7 (rename7 i) = i := by
  fin_cases i <;> rfl

def refPerm : Equiv.Perm Vertex := ⟨rename7, rename7, rename_inv, rename_inv⟩

def a : ℝ := (1 + Real.sqrt 14)/6
def b : ℝ := (2*a - 1)/4
def m : ℝ := Real.sqrt (7/12)
def u : ℝ := Real.sqrt (1-a^2)
def z : ℝ := Real.sqrt (1-b^2-m^2)

lemma xyz_dot (p q r s t v : ℝ) :
    ⟪xyz p q r, xyz s t v⟫ = p*s + q*t + r*v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, xyz, Fin.sum_univ_succ]
  ring

lemma ref_points : reference7 =
    ![xyz 1 0 0, xyz (-a) 0 u, xyz (-a) 0 (-u), xyz b m z, xyz b m (-z),
      xyz b (-m) z, xyz b (-m) (-z)] := rfl

lemma a_bounds : 0.79027 < a ∧ a < 0.79028 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)
  have h0 := Real.sqrt_nonneg (14 : ℝ)
  unfold a
  constructor <;> nlinarith

lemma ab_sq : 36 * a^2 - 12*a - 13 = 0 := by
  unfold a
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)]

lemma u_sq : u^2 = 1-a^2 := by
  apply Real.sq_sqrt
  nlinarith [a_bounds.1, a_bounds.2]

lemma m_sq : m^2 = 7/12 := Real.sq_sqrt (by norm_num)

lemma z_sq : z^2 = 1-b^2-m^2 := by
  apply Real.sq_sqrt
  have h : 0 < b ∧ b < 1/5 := by
    unfold b
    constructor <;> linarith [a_bounds.1, a_bounds.2]
  nlinarith [h.1, h.2, m_sq]

lemma q_eq : qRef = -a*b + u*z := by
  rw [qRef, dGram, ref_points]
  simp [xyz_dot]

def Band (r : ℤ) (v : ℝ) : Prop := |(r : ℝ) / scale + v| ≤ 1/1000

structure Bands (A B M U Z : ℝ) : Prop where
  v0 : Band (790276231128990) (-A)
  v1 : Band (-249073042974882) (A*A - U*U)
  v2 : Band (-270701822747184) (-A*B + U*Z)
  v3 : Band (500100228670129) (-A*B - U*Z)
  v4 : Band (-145138115564495) (B)
  v5 : Band (957869854820775) (B*B - M*M - Z*Z)
  v6 : Band (166666666666667) (B*B - M*M + Z*Z)
  v7 : Band (-208796811845892) (B*B + M*M - Z*Z)

set_option maxHeartbeats 800000 in
lemma bound_eight (A B M U Z q : ℝ)
    (la : 0.79027 < A) (ua : A < 0.79028) (hb : B = (2*A-1)/4)
    (ha : 36*A^2 - 12*A - 13 = 0) (hu : U^2 = 1-A^2) (hm : M^2 = 7/12)
    (hz : Z^2 = 1-B^2-M^2) (hq : q = -A*B + U*Z)
    (lq : 0.270701822747182 < q) (uq : q < 0.270701822747184) :
    Bands A B M U Z := by
  have h₁ : A*B = A^2/2 - A/4 := by rw [hb]; ring
  have h₂ : B^2 = A^2/4 - A/4 + 1/16 := by rw [hb]; ring
  constructor <;> unfold Band <;> rw [abs_le] <;> constructor <;>
    norm_num [scale] <;> linarith

def seven (A B M U Z : ℝ) : Points 7 :=
  ![xyz (-A) 0 U, xyz 1 0 0, xyz (-A) 0 (-U), xyz B M Z,
    xyz B (-M) (-Z), xyz B (-M) Z, xyz B M (-Z)]

lemma perm_seven (i : Vertex) :
    reference7 (refPerm i) = seven a b m u z i := by
  rw [ref_points]
  fin_cases i <;> simp [refPerm, rename7, seven]

lemma ready (hM320 : M320) : Bands a b m u z :=
  bound_eight a b m u z qRef a_bounds.1 a_bounds.2 rfl ab_sq u_sq m_sq z_sq
    q_eq hM320.2.2.2.2.1 hM320.2.2.2.2.2.1

end Sphere.Proofs.M324Work
