import SphereWork.M727.Profile
open Real Set
open scoped RealInnerProductSpace Topology
namespace Sphere.Proofs.M727Data
open Sphere.Tasks M727Geometry
noncomputable section

theorem signed {X : Points 8} (hI : (0:E)∈interior (convexHull ℝ (range X)))
    (Q : O) (d : E) (hd : ‖d‖=1) : ∃ p∈cloud X Q, ⟪p,d⟫<0 := by
  by_contra! hh
  let v := Q.symm d
  have hv : ‖v‖=1 := by simpa [v] using hd
  have hpos (i : Fin 8) : 0 ≤ ⟪X i,v⟫ := by
    have h := hh (Q (X i)) ⟨X i,Set.mem_range_self _,rfl⟩
    simpa [v,←Q.inner_map_map (X i) (Q.symm d)] using h
  let H : Set E := {x | 0 ≤ ⟪x,v⟫}
  have hconv : Convex ℝ H := by
    intro u hu w hw a b ha hb hab
    change 0 ≤ ⟪a • u+b • w,v⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hw)
  have hsubset : convexHull ℝ (range X) ⊆ H :=
    convexHull_min (by rintro x ⟨i,rfl⟩;exact hpos i) hconv
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hI
  have hx : (-ε/2) • v ∈ Metric.ball (0:E) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith),hv,mul_one];linarith
  have h := hsubset (interior_subset (hball hx))
  change 0  ≤  ⟪(-ε/2) • v,v⟫ at h
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at h
  linarith

theorem circleNorm (u : ℝ) : ‖circle u‖=1 := by
  have h := circleDot u u
  rw [sub_self,cos_zero,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (circle u)]

theorem nonnegative {u x z : ℝ} (hx : u ≤ x ∧ x ≤ u+π) :
    0 ≤ ⟪polar z x,circle (u+π/2)⟫ := by
  rw [inner3]
  have hc : 0 ≤ cos (x-(u+π/2)) := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [cos_sub] at hc
  change 0  ≤  (√(1-z^2)*cos x)*cos (u+π/2)+(√(1-z^2)*sin x)*sin (u+π/2)+z*0
  nlinarith [mul_nonneg (sqrt_nonneg (1-z^2)) hc]

theorem polar_period (z u : ℝ) : polar z (u+2*π)=polar z u := by
  simp [polar]

theorem no_half {X : Points 8} {Q : O} (hI : (0:E)∈interior (convexHull ℝ (range X)))
    {L A : Fin 5 → ℝ} (hc : cloud X Q=reps L A) (u : ℝ) :
    ¬ (∀ i, (u ≤ A i ∧ A i ≤ u+π) ∨ (u ≤ A i+2*π ∧ A i+2*π ≤ u+π)) := by
  intro ha
  obtain ⟨p,hp,hp'⟩ := signed hI Q (circle (u+π/2)) (circleNorm _)
  rw [hc] at hp
  obtain ⟨i,hi⟩ := hp
  have hn (z : ℝ) : 0  ≤  ⟪polar z (A i),circle (u+π/2)⟫ := by
    rcases ha i with h|h
    · exact nonnegative h
    · rw [←polar_period z (A i)];exact nonnegative h
  rcases hi with rfl|rfl <;> exact (not_lt_of_ge (hn _)) hp'

def cyclic (A : Fin 5 → ℝ) : Prop :=
  (∀ i : Fin 4, A i.succ-A i.castSucc ∈ Set.Icc 0 π) ∧
    A 0+2*π-A 4 ∈ Set.Icc 0 π

theorem cyclic_of_interior {X : Points 8} {Q : O} (hI : (0:E)∈interior (convexHull ℝ (range X)))
    {L A : Fin 5 → ℝ} (hc : cloud X Q=reps L A) (hm : Monotone A)
    (ha : ∀ i, A i∈Set.Ico (0:ℝ) (2*π)) : cyclic A := by
  constructor
  · intro i
    refine ⟨sub_nonneg.mpr (hm (by change i.val ≤ i.val+1;omega)),?_⟩
    by_contra! h
    apply no_half hI hc (A i.succ)
    intro j
    by_cases hj : i.succ ≤ j
    · exact Or.inl ⟨hm hj,by linarith [(ha j).2,(ha i.castSucc).1,h]⟩
    · have hj' : j ≤ i.castSucc := by change j.val ≤ i.val; change ¬i.val+1 ≤ j.val at hj;omega
      exact Or.inr ⟨by linarith [(ha j).1,(ha i.succ).2],by linarith [hm hj',h]⟩
  · refine ⟨by linarith [(ha 0).1,(ha 4).2],?_⟩
    by_contra! h
    apply no_half hI hc (A 0)
    intro i
    exact Or.inl ⟨hm (Fin.zero_le i),by linarith [hm (show i ≤ 4 by omega),h]⟩
end
end Sphere.Proofs.M727Data
