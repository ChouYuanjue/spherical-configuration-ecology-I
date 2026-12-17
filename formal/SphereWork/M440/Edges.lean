import SphereTasks.Part4
import SphereWork.M440.Sums
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Sphere.Proofs.M440Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private abbrev Labels := Fin 4 × Bool
def next (i : Fin 4) : Fin 4 := finRotate 4 i

def pairedSum (k : Labels → Labels → ℝ) : ℝ :=
  ∑ i : Fin 4, (k (i,false) (i,true) +
    (k (i,false) (next i,false) + k (i,true) (next i,true)) +
    (k (i,false) (next i,true) + k (i,true) (next i,false)))

def tailSum (k : Labels → Labels → ℝ) : ℝ :=
  ∑ i : Fin 4, (k (i,false) (i,true) + k (i,false) (next i,false) + k (i,true) (next i,true))

def tailLabels (k : Labels → Labels → ℝ) : Fin 12 → ℝ :=
  ![k (0,false) (0,true), k (1,false) (1,true), k (2,false) (2,true), k (3,false) (3,true),
    k (0,false) (1,false), k (1,false) (2,false), k (2,false) (3,false), k (3,false) (0,false),
    k (0,true) (1,true), k (1,true) (2,true), k (2,true) (3,true), k (3,true) (0,true)]

private lemma next0 : next 0 = 1 := by decide
private lemma next1 : next 1 = 2 := by decide
private lemma next2 : next 2 = 3 := by decide
private lemma next3 : next 3 = 0 := by decide

lemma tail_pow (k : Labels → Labels → ℝ) (p : ℕ) :
    (∑ i, tailLabels k i ^ p) = tailSum (fun i j => (k i j)^p) := by
  simp [tailLabels, tailSum, Fin.sum_univ_succ, next0, next1, next2, next3] <;> ring

private def cross2 (k : Labels → Labels → ℝ) (i j : Fin 4) : ℝ :=
  k (i,false) (j,false) + k (i,true) (j,true) + k (i,false) (j,true) + k (i,true) (j,false)

lemma energy_split (X : Points 8) (L : Labels ≃ Fin 8) (f : ℝ → ℝ) :
    let k : Labels → Labels → ℝ := fun i j => f ⟪X (L i), X (L j)⟫
    Energy (dot f) X = pairedSum k + cross2 k 0 2 + cross2 k 1 3 := by
  classical
  let k0 (i j : Fin 8) := f ⟪X i,X j⟫
  let k (i j : Labels) := k0 (L i) (L j)
  have hs (i j : Labels) : k j i = k i j := by
    change f ⟪X (L j),X (L i)⟫ = f ⟪X (L i),X (L j)⟫
    exact congrArg f (real_inner_comm _ _)
  have hall : (∑ i : Fin 8, ∑ j : Fin 8, k0 i j) =
      ∑ i : Labels, ∑ j : Labels, k i j := by
    refine (Fintype.sum_equiv L _ _ fun i => ?_).symm
    exact Fintype.sum_equiv L _ _ fun j => rfl
  have hdiag : (∑ i : Fin 8, k0 i i) = ∑ i : Labels, k i i :=
    (Fintype.sum_equiv L _ _ fun i => rfl).symm
  have h0 := sum_all_pairs_eq k0 (fun i j => congrArg f (real_inner_comm (X j) (X i)))
  rw [hall,hdiag] at h0
  change (∑ i : Labels, ∑ j : Labels, k i j) =
    (∑ i : Labels, k i i) + 2*Energy (dot f) X at h0
  change Energy (dot f) X = pairedSum k + cross2 k 0 2 + cross2 k 1 3
  have he : (∑ i : Labels, ∑ j : Labels, k i j) - ∑ i : Labels, k i i =
      2*(pairedSum k + cross2 k 0 2 + cross2 k 1 3) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, pairedSum, cross2, next0, next1, next2, next3]
    have i1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have i2 : (0 : Fin 2).succ.succ = (2 : Fin 4) := rfl
    have i3 : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := rfl
    simp only [i1,i2,i3,next0,next1,next2,next3]
    simp only [hs (0,false) (0,true), hs (1,false) (1,true), hs (2,false) (2,true), hs (3,false) (3,true)]
    all_goals try
      simp only [hs (0,false) (1,false),hs (0,false) (1,true),hs (0,true) (1,false),hs (0,true) (1,true),
        hs (0,false) (2,false),hs (0,false) (2,true),hs (0,true) (2,false),hs (0,true) (2,true),
        hs (0,false) (3,false),hs (0,false) (3,true),hs (0,true) (3,false),hs (0,true) (3,true),
        hs (1,false) (2,false),hs (1,false) (2,true),hs (1,true) (2,false),hs (1,true) (2,true),
        hs (1,false) (3,false),hs (1,false) (3,true),hs (1,true) (3,false),hs (1,true) (3,true),
        hs (2,false) (3,false),hs (2,false) (3,true),hs (2,true) (3,false),hs (2,true) (3,true)]
    all_goals ring
  linarith only [h0,he]

lemma paired_lower (X : Points 8) (L : Labels ≃ Fin 8) (f : ℝ → ℝ)
    (hf : ∀ i j, 0 ≤ f ⟪X i, X j⟫) :
    pairedSum (fun i j => f ⟪X (L i),X (L j)⟫) ≤ Energy (dot f) X := by
  rw [energy_split X L f]
  unfold cross2
  linarith only [hf (L (0,false)) (L (2,false)),hf (L (0,true)) (L (2,true)),
    hf (L (0,false)) (L (2,true)),hf (L (0,true)) (L (2,false)),
    hf (L (1,false)) (L (3,false)),hf (L (1,true)) (L (3,true)),
    hf (L (1,false)) (L (3,true)),hf (L (1,true)) (L (3,false))]

lemma tail_lower (X : Points 8) (L : Labels ≃ Fin 8) (f : ℝ → ℝ)
    (hf : ∀ i j, 0 ≤ f ⟪X i, X j⟫) :
    tailSum (fun i j => f ⟪X (L i),X (L j)⟫) ≤ Energy (dot f) X := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (paired_lower X L f hf)
  dsimp
  linarith [hf (L (i,false)) (L (next i,true)),hf (L (i,true)) (L (next i,false))]

lemma inside_lower (X : Points 8) (L : Labels ≃ Fin 8) (f : ℝ → ℝ)
    (hf : ∀ i j, 0 ≤ f ⟪X i, X j⟫) (i : Fin 4) :
    f ⟪X (L (i,false)),X (L (i,true))⟫ ≤ Energy (dot f) X := by
  have hh : (∑ i : Fin 4, f ⟪X (L (i,false)),X (L (i,true))⟫) ≤
      tailSum (fun i j => f ⟪X (L i),X (L j)⟫) := by
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp
    linarith [hf (L (j,false)) (L (next j,false)),hf (L (j,true)) (L (next j,true))]
  exact (Finset.single_le_sum (fun j _ => hf (L (j,false)) (L (j,true)))
    (Finset.mem_univ i)).trans (hh.trans (tail_lower X L f hf))

lemma sum_rotate (F : Fin 4 → ℝ) :
    (∑ i, F (next i)) = ∑ i, F i :=
  Fintype.sum_equiv (finRotate 4) (fun i => F (next i)) F (fun _ => rfl)

end Sphere.Proofs.M440Work
