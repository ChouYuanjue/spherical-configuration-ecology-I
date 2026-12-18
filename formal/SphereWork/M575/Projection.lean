import SphereWork.M575.Covariance

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

private def matchEdge (a : Fin 3) : Equiv.Perm (Fin 4) :=
  ![(Equiv.swap 0 1).trans (Equiv.swap 2 3),
    (Equiv.swap 0 2).trans (Equiv.swap 1 3),
    (Equiv.swap 0 3).trans (Equiv.swap 1 2)] a

private def flip (a b : Fin 3) : ℝ := if b = a then -1 else 1

private lemma match_sign (a b : Fin 3) (j : Fin 4) :
    cubeSigns (idx 0 j) b * cubeSigns (idx 1 (matchEdge a j)) b = flip a b := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    norm_num [cubeSigns,idx,flip,matchEdge,Equiv.swap_apply_def]

private lemma edge_formula (Y : Points 8) (a : Fin 3) (j : Fin 4) :
    ⟪Y (idx 0 j),Y (idx 1 (matchEdge a j))⟫ =
    ∑ b, flip a b * (row Y 0 j b * row Y 1 (matchEdge a j) b) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [← match_sign a b j,row,row]
  simp only [RCLike.inner_apply,conj_trivial]
  linear_combination
    -(cubeSigns (idx 1 (matchEdge a j)) b ^ 2 * Y (idx 0 j) b *
      Y (idx 1 (matchEdge a j)) b) * sign_sq (idx 0 j) b -
    (Y (idx 0 j) b * Y (idx 1 (matchEdge a j)) b) * sign_sq (idx 1 (matchEdge a j)) b

def prodRoot (Y : Points 8) (a : Fin 3) := mag Y 0 a * mag Y 1 a

lemma prodRoot_sq (Y : Points 8) (a) :
    prodRoot Y a ^ 2 = paritySq Y 0 a * paritySq Y 1 a := by
  rw [prodRoot,mul_pow,mag_sq,mag_sq]

/-- The projected cap loses only a quadratic error. -/
lemma edge_bound (u : UnitPoints Y) (h : Regular Y) (cap : MaxLe Y q) (a : Fin 3) :
    (∑ b, prodRoot Y b) - 2 * prodRoot Y a ≤ q + 12 * offset Y ^ 2 := by
  let c (b) := ∑ j, row Y 0 j b * row Y 1 (matchEdge a j) b
  have hc : ∑ b, flip a b * c b ≤ 4*q := by
    simp only [c,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin 4, q := by
        apply Finset.sum_le_sum
        intro j _
        rw [← edge_formula]
        apply cap
        simp [idx]
        omega
      _ = 4*q := by simp
  have le (b) : 4 * (flip a b * prodRoot Y b) ≤ flip a b * c b + 16 * offset Y ^ 2 := by
    have hb : |c b - 4 * prodRoot Y b| ≤ 16 * offset Y ^ 2 :=
      covariance u h 0 1 (matchEdge a) b
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    unfold flip
    split <;> linarith
  have hv : (∑ b, flip a b * prodRoot Y b) =
      (∑ b, prodRoot Y b) - 2 * prodRoot Y a := by
    fin_cases a <;> simp [flip,Fin.sum_univ_three] <;> ring
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  rw [← Finset.mul_sum,hv,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  linarith

private lemma prod_le {x y z p : ℝ} (xn : 0 ≤ x) (yn : 0 ≤ y)
    (a : -x+y+z ≤ p) (b : x-y+z ≤ p) (c : x+y-z ≤ p) :
    x^2 + y^2 - z^2 ≤ p^2 := by
  have hx : x ≤ p := by linarith
  have hy : y ≤ p := by linarith
  by_cases h : x+y ≤ p
  · nlinarith [sq_nonneg z,mul_nonneg xn yn,pow_le_pow_left₀ (add_nonneg xn yn) h 2]
  · have hg : (x+y-p)^2 ≤ z^2 := by
      apply (sq_le_sq₀ (by linarith) (by linarith)).mpr
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

lemma projected_block (u : UnitPoints Y) (h : Regular Y) (cap : MaxLe Y q)
    {p : ℝ} (hp : 0 < p) (hle : q + 12 * offset Y ^ 2 ≤ p) :
    blockData (paritySq Y 0) (paritySq Y 1) p := by
  let f := prodRoot Y
  have nn (a) : 0 ≤ f a := by unfold f prodRoot mag; positivity
  have b (a) : (∑ i, f i) - 2 * f a ≤ p := (edge_bound u h cap a).trans hle
  have perm (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
      f i + f j + f k = ∑ a, f a := by
    have inj : Function.Injective ![i,j,k] := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [ij,jk,ki,ij.symm,jk.symm,ki.symm]
    let e := Equiv.ofBijective ![i,j,k]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    have hs := Equiv.sum_comp e f
    rw [Fin.sum_univ_three] at hs
    exact hs
  refine ⟨h.parity_sum 0,h.parity_sum 1,?_,?_⟩
  · intro i
    have a := b 0
    have c := b 1
    have d := b 2
    rw [Fin.sum_univ_three] at a c d
    have ub : f i ≤ p := by fin_cases i <;> simp <;> linarith
    exact ⟨⟨parity_nonneg _ _ _,by linarith [(h 0 i).2]⟩,
      ⟨parity_nonneg _ _ _,by linarith [(h 1 i).2]⟩,
      (prodRoot_sq Y i).symm.trans_le (pow_le_pow_left₀ (nn i) ub 2)⟩
  · intro i j k ij jk ki
    have s := perm i j k ij jk ki
    rw [← prodRoot_sq,← prodRoot_sq,← prodRoot_sq]
    exact prod_le (z := f k) (nn i) (nn j)
      (by linarith [b i]) (by linarith [b j]) (by linarith [b k])

end Sphere.Proofs.M575Work
