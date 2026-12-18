import SphereWork.M582.Weights

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X y : Points 8} {f : ℝ → ℝ} {q : ℝ}

private lemma tadd {v w : Points 8} (a : Tangent X v) (b : Tangent X w) :
    Tangent X (v+w) := by
  intro i; simp only [Pi.add_apply,inner_add_right,a i,b i,zero_add]

private lemma linadd (v w : Points 8) :
    firstVar f X (v+w) + work X q y (v+w) =
      firstVar f X v + work X q y v + (firstVar f X w + work X q y w) := by
  simp only [firstVar,work,de_add,mul_add,Finset.sum_add_distrib]
  ring

/-- The contact multipliers are compatible with the rotoreflection. This is
a consequence of strict convexity even if the logarithmic lift is not unique.
Averaging any tangent vector over the four powers then removes the centre
restriction from the first-order equation. -/
theorem unrestricted_first (cx : Configuration X) (tx : HasType X D2d [4,4])
    (ty : Tangent X y) (sy : Centered y)
    (h : ∀ v, Tangent X v → Centered v → firstVar f X v + work X q y v = 0) :
    ∀ v, Tangent X v → firstVar f X v + work X q y v = 0 := by
  obtain ⟨Q,σ,hQ,zero,period⟩ := spin cx tx
  let T (v : Points 8) (i : Fin 8) := Q (v (σ.symm i))
  have x (i) : X i = Q (X (σ.symm i)) := by rw [← hQ,σ.apply_symm_apply]
  have m (i j) : ⟪X i,X j⟫ = ⟪X (σ.symm i),X (σ.symm j)⟫ := by
    rw [x i,x j,Q.inner_map_map]
  have e (v : Points 8) (i j) :
      edgeD X (T v) i j = edgeD X v (σ.symm i) (σ.symm j) := by
    unfold T edgeD
    rw [x i,x j,Q.inner_map_map,Q.inner_map_map]
  have tang (v : Points 8) (tv : Tangent X v) : Tangent X (T v) := by
    intro i
    rw [x i]
    exact (Q.inner_map_map _ _).trans (tv _)
  have sum (v : Points 8) : (∑ i, T v i) = Q (∑ i, v i) := by
    unfold T; rw [← map_sum,Equiv.sum_comp]
  have cy : Centered (T y) := by
    unfold Centered; rw [sum,show (∑ i, y i) = 0 from sy,map_zero]
  have ew := weight_pair_perm (e y) m q
  have ep : pairs (weight X q y) = pairs (weight X q (T y)) := by
    rw [show weight X q (T y) = fun i j => weight X q y (σ.symm i) (σ.symm j)
      from funext fun i => funext fun j => ew i j]
    exact (pair_perm _ (weight_sym X q y) _).symm
  have d : work X q y y = work X q y (T y) := by
    have a := h y ty sy
    have b := h _ (tang y ty) cy
    rw [fperm (e y) m f] at b
    exact add_left_cancel (a.trans b.symm)
  have eq := equal_weights ty (tang y ty) ep d
  have wi (i j) : weight X q y i j = weight X q y (σ.symm i) (σ.symm j) :=
    (congrFun (congrFun eq i) j).trans (ew i j)
  have inv (v) : firstVar f X (T v) + work X q y (T v) =
      firstVar f X v + work X q y v := by
    rw [fperm (e v) m f,wperm (e v) wi]
  intro v tv
  have a := tang v tv
  have b := tang _ a
  have c := tang _ b
  have ts := tadd (tadd tv a) (tadd b c)
  have cs : Centered ((v + T v) + (T (T v) + T (T (T v)))) := by
    unfold Centered
    apply zero
    simp only [Pi.add_apply,Finset.sum_add_distrib,sum,map_add,period]
    abel
  have hs := h _ ts cs
  rw [linadd,linadd,linadd,inv (T (T v)),inv (T v),inv v] at hs
  linarith only [hs]

end Sphere.Proofs.M582Work
