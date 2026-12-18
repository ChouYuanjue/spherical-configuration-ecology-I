import SphereWork.M866.Stereo

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- The choices of north pole and azimuth kill all infinitesimal rotations.
Use a point with nonzero second coordinate for the final component. -/
theorem rigid {X v : P} (hr : FullRank X) (ht : Tangent X v)
    (hn : X 0 = north) (h1 : 0 < X 1 0) (h2 : X 1 1 = 0)
    (hz : v 0 = 0) (hy : v 1 1 = 0) (he : edgeVelocity X v = 0) : v = 0 := by
  have hd (i j : Fin 7) : ⟪v i,X j⟫ + ⟪X i,v j⟫ = 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact congrFun he ⟨(i,j),h⟩
    · rw [real_inner_comm (X i),ht,zero_add]
    · rw [real_inner_comm (X j),real_inner_comm (v j),add_comm]
      exact congrFun he ⟨(j,i),h⟩
  have vz (i : Fin 7) : v i 2 = 0 := by
    have h := hd 0 i
    rwa [hz,inner_zero_left,zero_add,hn,north_dot] at h
  have v1 : v 1 = 0 := by
    have h := ht 1
    rw [inner3,hy,vz,mul_zero,mul_zero,add_zero,add_zero] at h
    have vx := (mul_eq_zero.mp h).resolve_left h1.ne'
    ext j
    fin_cases j
    · exact vx
    · exact hy
    · exact vz 1
  have vx (i : Fin 7) : v i 0 = 0 := by
    have h := hd 1 i
    rw [v1,inner_zero_left,zero_add,inner3,h2,vz,zero_mul,mul_zero,add_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h1.ne'
  obtain ⟨k,hk⟩ : ∃ k, X k 1 ≠ 0 := by
    by_contra! h
    let L := (EuclideanSpace.proj 1 : E →L[ℝ] ℝ).toLinearMap
    have a : Submodule.span ℝ (Set.range X) ≤ L.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr (h i))
    rw [hr] at a
    have h0 : (1:ℝ) = 0 :=
      LinearMap.mem_ker.mp (a (show xyz 0 1 0 ∈ (⊤ : Submodule ℝ E) from trivial))
    exact one_ne_zero h0
  have vk : v k 1 = 0 := by
    have a := ht k
    rw [inner3,vx,vz,mul_zero,mul_zero,zero_add,add_zero] at a
    exact (mul_eq_zero.mp a).resolve_left hk
  funext i
  have vy : v i 1 = 0 := by
    have a := hd k i
    simp only [inner3,vx,vz,vk,mul_zero,zero_mul,zero_add,add_zero] at a
    exact (mul_eq_zero.mp a).resolve_left hk
  ext j
  fin_cases j
  · exact vx i
  · exact vy
  · exact vz i

end Sphere.Proofs.M866Work
