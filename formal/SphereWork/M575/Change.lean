import SphereWork.M575.Frame

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

/-- Orthogonal changes of frame paired with relabelings preserving the
reference cube. The parity classes themselves are allowed to interchange. -/
structure Change where
  Q : O
  σ : Equiv.Perm (Fin 8)
  τ : Equiv.Perm (Fin 3)
  κ : Equiv.Perm (Fin 2)
  π : Equiv.Perm (Fin 4)
  s : ℝ
  sqs : s ^ 2 = 1
  coord : ∀ (v : E) a, Q v a = s * v (τ a)
  labels : ∀ k j, σ (idx k j) = idx (κ k) (π j)
  signs : ∀ i a, cubeSigns i a = s * cubeSigns (σ i) (τ a)

namespace Change

variable (T : Change)

def act (Y : Points 8) : Points 8 := fun i => T.Q (Y (T.σ i))

lemma orbit (Y : Points 8) : shape Y = shape (T.act Y) :=
  ((shape_eq_iff _ _).mpr ⟨T.Q,T.σ,fun _ => rfl⟩).symm

lemma dist_le (X Y : Points 8) : dist (T.act X) (T.act Y) ≤ dist X Y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [act,act,T.Q.isometry.dist_eq]
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl (T.σ i)

private lemma fixed : T.act cubeRep = cubeRep := by
  have val (i : Fin 8) (a : Fin 3) : cubeRep i a = 1 / Real.sqrt 3 * cubeSigns i a := by
    fin_cases a <;> rfl
  ext i a
  rw [act,T.coord,val,val,T.signs i a]
  ring

private lemma signed (Y : Points 8) (i a b) :
    cubeSigns i a * (T.act Y i) b = cubeSigns (T.σ i) (T.τ a) * Y (T.σ i) (T.τ b) := by
  rw [T.signs,act,T.coord,mul_mul_mul_comm,← sq,T.sqs,one_mul]

lemma near {r : ℝ} (h : nearCube Y r) : nearCube (T.act Y) r := by
  refine ⟨?_,?_⟩
  · intro a b
    simp only [T.signed]
    rw [Equiv.sum_comp T.σ (fun i => cubeSigns i (T.τ a) * Y i (T.τ b)),
      Equiv.sum_comp T.σ (fun i => cubeSigns i (T.τ b) * Y i (T.τ a))]
    exact h.1 _ _
  · rw [← T.fixed]
    exact (T.dist_le _ _).trans_lt h.2

private lemma total_act (Y : Points 8) (k a) :
    total (T.act Y) k a = total Y (T.κ k) (T.τ a) := by
  simp only [total,row,T.signed,T.labels]
  exact Equiv.sum_comp T.π (fun j => row Y (T.κ k) j (T.τ a))

lemma parity_act (Y : Points 8) (k a) :
    paritySq (T.act Y) k a = paritySq Y (T.κ k) (T.τ a) := by
  simp only [parity_def,mass,T.total_act]
  rw [Equiv.sum_comp T.τ (fun a => total Y (T.κ k) a ^ 2)]

lemma regular (h : Regular Y) : Regular (T.act Y) := by
  intro k a
  rw [T.total_act,T.parity_act]
  exact h _ _

private lemma proj (Y : Points 8) :
    parityProjection (T.act Y) = T.act (parityProjection Y) := by
  have e (k : Fin 2) (j : Fin 4) :
      parityProjection (T.act Y) (idx k j) = T.act (parityProjection Y) (idx k j) := by
    ext a
    rw [projected_coord,act,T.coord,T.signs,T.labels,projected_coord,mag,mag,T.parity_act]
    ring
  funext i
  fin_cases i
  · exact e 0 0
  · exact e 0 1
  · exact e 0 2
  · exact e 0 3
  · exact e 1 0
  · exact e 1 1
  · exact e 1 2
  · exact e 1 3

lemma offset_le (Y : Points 8) : offset (T.act Y) ≤ offset Y := by
  rw [offset,T.proj]
  exact T.dist_le _ _

lemma axis (Y : Points 8) (a) : cubeA (T.act Y) a = cubeA Y (T.τ a) := by
  have h := Equiv.sum_comp T.κ (fun k => paritySq Y k (T.τ a))
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at h
  simp only [cubeA,T.parity_act,h]

lemma rad (Y : Points 8) (ε : ℝ) :
    radius (scaledA ε (T.act Y)) = radius (scaledA ε Y) := by
  simp only [radius,scaledA_val,T.axis]
  exact Equiv.sum_comp T.τ (fun a => (cubeA Y a / ε)^2)

end Change

end Sphere.Proofs.M575Work
