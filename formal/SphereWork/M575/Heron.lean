import SphereWork.M575.Third

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

/-- The Heron polynomial in the three squared side lengths. -/
def heron (B : Vec 3) : ℝ :=
  2*(B 0*B 1 + B 1*B 2 + B 2*B 0) - (B 0^2 + B 1^2 + B 2^2)

private lemma degenerate (D : Vec 3) (hz : ∑ i, D i = 0) :
    heron (fun i => D i ^ 2) = 0 := by
  rw [Fin.sum_univ_three] at hz
  have d : D 2 = -D 0 - D 1 := by linarith
  simp only [heron,d]
  ring

/-- If the base squared lengths are bounded below, the Heron defect
controls every increment satisfying the three triangle inequalities. -/
private lemma residual (B R : Vec 3) (hb : ∀ i, 1 ≤ B i)
    (hr : ∀ i, 0 ≤ R i)
    (ht : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → R k ≤ R i + R j)
    (hz : heron (fun i => B i + R i) = 0) (i : Fin 3) :
    R i ≤ -heron B / 2 := by
  have aux (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
      0 ≤ (2 * (B k - 1) + R k) * (R i + R j - R k) :=
    mul_nonneg (by linarith [hr k,hb k]) (sub_nonneg.mpr (ht i j k ij jk ki))
  have hs : 2 * (R 0 + R 1 + R 2) ≤ -heron B := by
    unfold heron at hz ⊢
    linarith only [hz,aux 0 1 2 (by decide) (by decide) (by decide),
      aux 1 2 0 (by decide) (by decide) (by decide),
      aux 2 0 1 (by decide) (by decide) (by decide)]
  have le := Finset.single_le_sum (f := R) (fun j _ => hr j) (Finset.mem_univ i)
  rw [Fin.sum_univ_three] at le
  linarith

def baseSq (ε t : ℝ) (A : Vec 3) (i : Fin 3) : ℝ :=
  (A i + 2 * step ε t) * (4/3 + ε * (A i - 2 * step ε t))

namespace Estimates

variable {ε t : ℝ} (h : Estimates Y ε t)
include h

lemma square_sandwich (hb : ∀ i, 1 ≤ baseSq ε t (scaledA ε Y) i) (i : Fin 3) :
    baseSq ε t (scaledA ε Y) i ≤ (scaledD ε Y i)^2 ∧
    (scaledD ε Y i)^2 ≤ baseSq ε t (scaledA ε Y) i - heron (baseSq ε t (scaledA ε Y))/2 := by
  let R (j) := 4 * (pCap ε t ^ 2 - paritySq Y 0 j * paritySq Y 1 j) / ε
  let B := baseSq ε t (scaledA ε Y)
  have eq (j) : scaledD ε Y j ^ 2 = B j + R j := by
    have a : paritySq Y 0 j + paritySq Y 1 j = 2/3 + ε * scaledA ε Y j := by
      have hj := cubeA_val Y h.ep j
      unfold cubeA at hj
      linarith only [hj]
    have prod : (cubeD Y j)^2 = (2/3 + ε * scaledA ε Y j)^2 -
        4 * paritySq Y 0 j * paritySq Y 1 j := by
      rw [← a,cubeD]
      ring
    rw [scaledD_val,div_pow,Real.sq_sqrt h.ep.le,prod]
    unfold B R baseSq pCap
    have he := h.ep
    field_simp
    ring
  have hr (j) : 0 ≤ R j :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (h.data.2.2.1 j).2.2)) h.ep.le
  have ht (a b c : Fin 3) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : R c ≤ R a + R b := by
    unfold R
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ h.ep.le
    linarith only [h.data.2.2.2 a b c ab bc ca]
  have hz : heron (fun j => B j + R j) = 0 := by
    simp only [← eq]
    exact degenerate _ h.sumD
  have ht' := residual B R hb hr ht hz i
  change B i ≤ (scaledD ε Y i)^2 ∧ (scaledD ε Y i)^2 ≤ B i - heron B/2
  rw [eq]
  constructor <;> linarith [hr i]

end Estimates

end Sphere.Proofs.M575Work
