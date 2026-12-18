/- The permutation argument adapts SphereWork/M582/Shape.lean by @inertia42
   (PR #848), 54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M564.Strong

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

private lemma transport {g : E → E} (m : g ∈ FullGroup B) (v : V)
    (fix : fixedSlice B v.val) (i : Fin 8) (e : g (B 0) = B i) :
    g (sliceMap B v 0) = sliceMap B v i := by
  obtain ⟨⟨Q,rfl⟩,p⟩ := m
  have ex (k) : ∃ j, B j = Q (B k) := by
    change Q (B k) ∈ range B
    rw [← show Q '' range B = range B from p]
    exact ⟨_,⟨k,rfl⟩,rfl⟩
  choose σ h using ex
  have inj : Function.Injective σ := by
    intro j k a
    exact configured.1 (Q.injective (by rw [← h,a,h]))
  let τ := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩)
  have m (k) : B (τ k) = Q (B k) := h k
  have t : τ 0 = i := configured.1 ((m 0).trans e)
  have a := fix.2 Q τ m 0
  rw [t] at a
  change Q (onSlice B v.val 0) = onSlice B v.val i
  simp only [onSlice,sphericalPath,a,← e,Q.norm_map,map_add,map_smul]

private lemma point {Y : Points 8} (u : UnitPoints Y) (p : 0 < Y 0 0) (q : 0 < Y 0 2)
    (eq : Geo.gen 0 (-1) (Y 0) = Y 0) :
    ∃ h ∈ Ioo (0:ℝ) 1, Y 0 = antiprism h 0 := by
  have e := congrArg (fun z : E => z 1) eq
  simp [Geo.gen,Geo.α,turn,xyz] at e
  have a : Y 0 1 = 0 := by linarith
  have b : ⟪Y 0,Y 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq,u,one_pow]
  rw [Geo.ip,a] at b
  have l : (Y 0 2)^2 < 1 := by nlinarith [sq_pos_of_pos p]
  refine ⟨(Y 0 2)^2,⟨sq_pos_of_pos q,l⟩,?_⟩
  rw [Geo.p₀ (sq_nonneg _),show 1-(Y 0 2)^2 = (Y 0 0)^2 by nlinarith,
    sqrt_sq p.le,sqrt_sq q.le]
  ext i
  fin_cases i <;> simp [xyz,a]

private lemma generate (h : ℝ) (hh : 0 ≤ h) (i : Fin 8) :
    ∃ j, Geo.gen j 1 (B 0) = B i ∧ Geo.gen j 1 (antiprism h 0) = antiprism h i := by
  have b : (0:ℝ) ≤ 1/3 := by norm_num
  refine Fin.addCases (motive := fun k : Fin (4+4) =>
    ∃ j, Geo.gen j 1 (B 0) = B k ∧ Geo.gen j 1 (antiprism h 0) = antiprism h k) ?_ ?_ i
  · intro k
    exact ⟨2*k.val,((Geo.rotate_choice b _).1.trans (Geo.even b k).symm),
      (Geo.rotate_choice hh _).1.trans (Geo.even hh k).symm⟩
  · intro k
    exact ⟨2*k.val+1,((Geo.rotate_choice b _).1.trans (Geo.odd b k).symm),
      (Geo.rotate_choice hh _).1.trans (Geo.odd hh k).symm⟩

lemma antiprism_near :
    ∀ᶠ v in 𝓝 (0:V), fixedSlice B v.val → ∃ h ∈ Ioo (0:ℝ) 1, sliceMap B v = antiprism h := by
  have c (i : Fin 3) : Continuous (fun v : V => sliceMap B v 0 i) :=
    (component_smooth 0 i).continuous.comp (slice_smooth configured).continuous
  have b : (0:ℝ) ≤ 1/3 := by norm_num
  have p : 0 < sliceMap B 0 0 0 := by rw [slice_zero,B,Geo.p₀ b]; change 0 < √(1-1/3); norm_num
  have q : 0 < sliceMap B 0 0 2 := by rw [slice_zero,B,Geo.p₀ b]; change 0 < √(1/3); positivity
  filter_upwards [((c 0).tendsto 0).eventually (lt_mem_nhds p),
    ((c 2).tendsto 0).eventually (lt_mem_nhds q)] with v hv hv'
  intro fix
  have e : Geo.gen 0 (-1) (B 0) = B 0 := by
    rw [B,Geo.p₀ b]
    simp [Geo.gen,Geo.α,turn,xyz]
  have tr := transport (Geo.member b 0 (Or.inr rfl)) v fix 0 e
  obtain ⟨h,hp,pt⟩ := point (Y := sliceMap B v) (unit_slice configured fix.1.1) hv hv' tr
  refine ⟨h,hp,?_⟩
  funext i
  obtain ⟨j,u,w⟩ := generate h hp.1.le i
  rw [← transport (Geo.member b j (Or.inl rfl)) v fix i u,pt,w]

end Sphere.Proofs.M564Work
