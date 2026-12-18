/- Gram.lean on the normal space. Only the second point needs to be fixed.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M506.Slice
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Metric Filter Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

namespace Sphere.Proofs.M506Work
open Sphere.Tasks

def labeledGram {n : ℕ} (X : Points n) : Fin n → Fin n → ℝ :=
  fun i j => ⟪X i,X j⟫

private lemma gram_fderiv {n : ℕ} {X : Points n} (hX : Configuration X) :
    HasStrictFDerivAt (labeledGram ∘ sliceMap X) (edgeLinear X).toContinuousLinearMap 0 := by
  have reg : ContDiff ℝ 3 (labeledGram ∘ sliceMap X) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_pi.mp (slice_smooth hX) i).inner ℝ (contDiff_pi.mp (slice_smooth hX) j)
  have dif := (reg.contDiffAt (x:= (0 : sectionSpace X))).differentiableAt (by decide)
  have eq : fderiv ℝ (labeledGram ∘ sliceMap X) 0 =
      (edgeLinear X).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    funext i j
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h := dif.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
    have hv' := (slice_strict hX).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    have hi := hasDerivAt_pi.mp hv' i
    have hj := hasDerivAt_pi.mp hv' j
    have ht := hi.inner ℝ hj
    apply h.unique
    simpa [labeledGram,Function.comp_def,slice_zero,edgeLinear,edgeD,add_comm] using ht
  exact reg.contDiffAt.hasStrictFDerivAt (eq ▸ dif.hasFDerivAt) (by decide)

lemma zero_strict_small_ball {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : Z → Z} (he : HasStrictFDerivAt e (0 : Z →L[ℝ] Z) 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ ball (0 : Z) r, ∀ w ∈ ball (0 : Z) r,
      dist (e v) (e w) ≤ (1/2 : ℝ) * dist v w := by
  have hbound : ∀ᶠ p : Z × Z in 𝓝 ((0 : Z),(0 : Z)),
      dist (e p.1) (e p.2) ≤ (1/2 : ℝ) * dist p.1 p.2 := by
    have hb := (hasStrictFDerivAt_iff_isLittleO.mp he).bound
      (show (0:ℝ) < 1/2 by norm_num)
    filter_upwards [hb] with p hp
    simpa only [dist_eq_norm,zero_apply,sub_zero] using hp
  obtain ⟨S,hSo,hS0,hProd⟩ := exists_nhds_square hbound
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hSo.mem_nhds hS0)
  refine ⟨r,hr,?_⟩
  intro v hv w hw
  exact hProd (show (v,w) ∈ S ×ˢ S from ⟨hsub hv,hsub hw⟩)

set_option maxHeartbeats 800000 in
private lemma gram_colip {n : ℕ} {X : Points n} (hX : Configuration X)
    (hR : FullRank X) (h129 : M129) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ v ∈ ball (0 : sectionSpace X) r,
      ∀ w ∈ ball (0 : sectionSpace X) r,
      dist v w ≤ C * dist (labeledGram (sliceMap X v)) (labeledGram (sliceMap X w)) := by
  let F := sectionSpace X
  obtain ⟨L,hL⟩ := (edgeLinear X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (edgeLinear_injective h129 hX hR))
  let B := L.toContinuousLinearMap
  let g (v : F) := labeledGram (sliceMap X v)
  let e (v : F) := B (g v) - v
  have hcomp : B.comp (edgeLinear X).toContinuousLinearMap = ContinuousLinearMap.id ℝ F := by
    ext v : 1
    exact DFunLike.congr_fun hL v
  have he : HasStrictFDerivAt e (0 : F →L[ℝ] F) 0 := by
    have h := B.hasStrictFDerivAt.comp 0 (gram_fderiv hX)
    have h' : HasStrictFDerivAt (fun v : F => B (g v)) (ContinuousLinearMap.id ℝ F) 0 := by
      rw [hcomp] at h
      exact h
    have j := h'.sub ((ContinuousLinearMap.id ℝ F).hasStrictFDerivAt (x:= (0:F)))
    rw [sub_self] at j
    exact j
  obtain ⟨r,hr,hLocal⟩ := zero_strict_small_ball he
  refine ⟨r,hr,2*‖B‖₊,?_⟩
  intro v hv w hw
  have hsmall := hLocal v hv w hw
  have hB := B.le_opNorm (g v-g w)
  have hrel : v-w = (B (g v)-B (g w)) - (e v-e w) := by unfold e; abel
  have hb : ‖B (g v)-B (g w)‖ ≤ ‖B‖ * dist (g v) (g w) := by
    rw [← map_sub,dist_eq_norm]
    exact hB
  have ht : dist v w ≤ ‖B (g v)-B (g w)‖ + dist (e v) (e w) := by
    rw [dist_eq_norm v w,hrel,dist_eq_norm (e v) (e w)]
    exact norm_sub_le _ _
  change dist v w ≤ ((2*‖B‖₊ : ℝ≥0) : ℝ) * dist (g v) (g w)
  norm_num at hsmall ⊢
  linarith

private def labeledOrbit {n : ℕ} (X : Points n) (σ : Equiv.Perm (Fin n)) : Set (Points n) :=
  (fun (A : E →L[ℝ] E) i => A (X (σ i))) '' {A | ∀ x, ‖A x‖ = ‖x‖}

private lemma labeledOrbit_compact {n : ℕ} (X : Points n) (σ : Equiv.Perm (Fin n)) :
    IsCompact (labeledOrbit X σ) := by
  have hs : IsCompact {A : E →L[ℝ] E | ∀ x, ‖A x‖ = ‖x‖} := by
    apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x =>
        isClosed_eq (continuous_id.clm_apply (continuous_const (y := x))).norm continuous_const
    · intro A hA
      rw [mem_closedBall,dist_zero_right]
      exact A.opNorm_le_bound zero_le_one (fun x => by rw [hA x,one_mul])
  exact hs.image (continuous_pi fun i => continuous_id.clm_apply continuous_const)

private lemma cannot_gain_label_stabilizer {n : ℕ} (X : Points n) :
    ∀ᶠ Y in 𝓝 X, ∀ σ : Equiv.Perm (Fin n), Y ∈ labeledOrbit X σ → X ∈ labeledOrbit X σ := by
  classical
  rw [Filter.eventually_all]
  intro σ
  by_cases hh : X ∈ labeledOrbit X σ
  · exact Filter.Eventually.of_forall (fun _ _ => hh)
  · have ev := (labeledOrbit_compact X σ).isClosed.isOpen_compl.mem_nhds hh
    filter_upwards [ev] with Y hy hb
    exact False.elim (hy hb)

lemma slice_respects_label {n : ℕ} {X : Points n} (v : sectionSpace X) (hp : fixedSlice X v.val)
    {σ : Equiv.Perm (Fin n)} {Q : O} (h : ∀ i, X (σ i) = Q (X i)) :
    ∀ i, sliceMap X v (σ i) = Q (sliceMap X v i) := by
  intro i
  have hi := hp.2 Q σ h i
  simp only [sliceMap,onSlice,sphericalPath,one_mul]
  rw [hi,h i,Q.norm_map,map_add,map_smul,map_smul]

private lemma inner_dist_units {a b c d : E}
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    dist ⟪a,b⟫ ⟪c,d⟫ ≤ dist a c + dist b d := by
  rw [Real.dist_eq,dist_eq_norm,dist_eq_norm]
  have e : ⟪a,b⟫ - ⟪c,d⟫ = ⟪a-c,b⟫ + ⟪c,b-d⟫ := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add
    (by simpa only [hb,mul_one] using (abs_real_inner_le_norm (a-c) b))
    (by simpa only [hc,one_mul] using (abs_real_inner_le_norm c (b-d))))

theorem shape_slice_lower {n : ℕ} {X : Points n}
    (hX : Configuration X) (hR : FullRank X) (h129 : M129) {r : ℝ}
    (hr : 0 < r) (unit : ∀ v ∈ ball (0 : sectionSpace X) r, Configuration (sliceMap X v)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∃ C : ℝ≥0, ∀ v ∈ ball (0 : sectionSpace X) s,
      ∀ w ∈ ball (0 : sectionSpace X) s, fixedSlice X w.val →
        dist v w ≤ C * dist (shape (sliceMap X v)) (shape (sliceMap X w)) := by
  obtain ⟨t,ht,C,hC⟩ := gram_colip hX hR h129
  obtain ⟨ε,hε,stab⟩ := Metric.eventually_nhds_iff.mp (cannot_gain_label_stabilizer X)
  have co := (slice_smooth hX).continuous.continuousAt (x:=(0 : sectionSpace X))
  have ev : ∀ᶠ v : sectionSpace X in 𝓝 0, sliceMap X v ∈ ball X (ε/5) :=
    co (by rw [slice_zero]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨z,hz,hnear⟩ := Metric.eventually_nhds_iff.mp ev
  let s := min r (min t z)
  have hs : 0 < s := lt_min hr (lt_min ht hz)
  refine ⟨s,hs,min_le_left _ _,2*C,?_⟩
  intro v hv w hw hfix
  have hvX := hnear (ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) hv)
  have hwX := hnear (ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) hw)
  have uv := unit v (ball_subset_ball (min_le_left _ _) hv)
  have uw := unit w (ball_subset_ball (min_le_left _ _) hw)
  let A := sliceMap X v
  let B := sliceMap X w
  let D := dist (shape A) (shape B)
  have hvcoord (i : Fin n) : dist (A i) (X i) < ε/5 :=
    (dist_pi_lt_iff (div_pos hε (show (0:ℝ) < 5 by norm_num))).mp hvX i
  have hwcoord (i : Fin n) : dist (B i) (X i) < ε/5 :=
    (dist_pi_lt_iff (div_pos hε (show (0:ℝ) < 5 by norm_num))).mp hwX i
  have hd : D ≤ dist A B := by
    simpa only [D,NNReal.coe_one,one_mul] using (shape_lipschitz (n:=n)).dist_le_mul A B
  have hD : D < 2 * ε / 5 := by
    change dist A X < ε/5 at hvX
    change dist B X < ε/5 at hwX
    have hsum := hd.trans (dist_triangle A X B)
    rw [dist_comm X B] at hsum
    linarith
  obtain ⟨Q,σ,hQ⟩ := (shape_dist_le_iff A B dist_nonneg).mp (le_refl _)
  have hQd (i : Fin n) : dist (A i) (Q (B (σ i))) ≤ D := by
    rw [dist_eq_norm]
    exact hQ i
  let Y : Points n := fun i => Q (X (σ i))
  have hY : Y ∈ labeledOrbit X σ :=
    ⟨Q.toContinuousLinearEquiv.toContinuousLinearMap, Q.norm_map, rfl⟩
  have hYX : Y ∈ ball X ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    have h1 : dist (Y i) (Q (B (σ i))) < ε/5 := by
      unfold Y
      rw [Q.isometry.dist_eq,dist_comm]
      exact hwcoord (σ i)
    have h2 := dist_triangle (Y i) (Q (B (σ i))) (X i)
    have h3 := dist_triangle (Q (B (σ i))) (A i) (X i)
    rw [dist_comm (Q (B (σ i))) (A i)] at h3
    linarith [hQd i,hvcoord i]
  have hSX := stab hYX σ hY
  obtain ⟨L,hL,hLX⟩ := hSX
  let R : O := (show E →ₗᵢ[ℝ] E from ⟨L.toLinearMap,hL⟩).toLinearIsometryEquiv rfl
  have hR (i : Fin n) : X (σ i) = R.symm (X i) := by
    apply R.injective
    simpa [R] using congrFun hLX i
  have heq (i j : Fin n) : ⟪Q (B (σ i)),Q (B (σ j))⟫ = ⟪B i,B j⟫ := by
    rw [Q.inner_map_map]
    change ⟪sliceMap X w (σ i),sliceMap X w (σ j)⟫ = _
    rw [slice_respects_label w hfix hR i,slice_respects_label w hfix hR j,R.symm.inner_map_map]
  have hGram : dist (labeledGram A) (labeledGram B) ≤ 2*D := by
    apply (dist_pi_le_iff (mul_nonneg (by norm_num) (dist_nonneg))).mpr
    intro i
    apply (dist_pi_le_iff (mul_nonneg (by norm_num) (dist_nonneg))).mpr
    intro j
    change dist ⟪A i,A j⟫ ⟪B i,B j⟫ ≤ _
    rw [← heq i j]
    exact (inner_dist_units (uv.2 j) ((Q.norm_map _).trans (uw.2 (σ i)))).trans
      (by linarith [hQd i,hQd j])
  have hvt := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv
  have hwt := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw
  have hlast := (hC v hvt w hwt).trans (mul_le_mul_of_nonneg_left hGram C.coe_nonneg)
  simpa only [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc,mul_left_comm,mul_comm,A,B,D] using hlast

end Sphere.Proofs.M506Work
