import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M315Work

private noncomputable def root (w : ℝ) := (w-1)/6
private noncomputable def edge (w : ℝ) := (19+7*w)/432
private noncomputable def energy (p : ℝ) := 144*p^2 + 20*p + 149/144

private lemma heightRange {z : Fin 3 → ℝ} (hs : (∑ i, z i) = -1/2)
    (hq : (∑ i, z i ^ 2) = 2/3) (i : Fin 3) :
    root (-Real.sqrt 14) ≤ z i ∧ z i ≤ root (Real.sqrt 14) := by
  let σ := Equiv.swap i (0 : Fin 3)
  rw [← Equiv.sum_comp σ z, Fin.sum_univ_three] at hs
  rw [← Equiv.sum_comp σ (fun a => z a ^ 2), Fin.sum_univ_three] at hq
  have h0 : σ 0 = i := Equiv.swap_apply_right _ _
  rw [h0] at hs hq
  have hd : 14 - (6*z i+1)^2 = 12*(z (σ 1) - z (σ 2))^2 := by
    have hs' : z (σ 1)+z (σ 2) = -1/2 - z i := by linarith
    nlinarith only [hq, congrArg (fun x : ℝ => x ^ 2) hs']
  have ha : (6*z i+1)^2 ≤ Real.sqrt 14 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
    nlinarith only [hd, sq_nonneg (z (σ 1)-z (σ 2))]
  have hb : |6*z i+1| ≤ Real.sqrt 14 := le_of_sq_le_sq (by rwa [sq_abs]) (Real.sqrt_nonneg 14)
  have hr := abs_le.mp hb
  unfold root
  constructor <;> linarith [hr.1,hr.2]

/-- Evaluate the height cubic at both ends of the allowable one-coordinate interval. -/
private lemma shiftProduct {z : Fin 3 → ℝ} (hs : (∑ i, z i) = -1/2)
    (hq : (∑ i, z i ^ 2) = 2/3) {w : ℝ} (hw : w^2 = 14) :
    (∏ i, (z i - root w)) = (∏ i, z i) - edge w := by
  rw [Fin.sum_univ_three] at hs hq
  have he : z 0*z 1 + z 0*z 2 + z 1*z 2 = -5/24 := by
    nlinarith only [hq, congrArg (fun x : ℝ => x^2) hs]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  calc
    _ = z 0*z 1*z 2 - root w * (z 0*z 1 + z 0*z 2 + z 1*z 2) +
        (root w)^2 * (z 0 + z 1 + z 2) - (root w)^3 := by ring
    _ = _ := by
      rw [he, hs]
      unfold root edge
      nlinarith only [congrArg (fun u => w*u) hw]

private lemma productRange {z : Fin 3 → ℝ} (hs : (∑ i, z i) = -1/2)
    (hq : (∑ i, z i ^ 2) = 2/3) :
    edge (-Real.sqrt 14) ≤ (∏ i, z i) ∧ (∏ i, z i) ≤ edge (Real.sqrt 14) := by
  have r2 := Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)
  constructor
  · apply sub_nonneg.mp
    rw [← shiftProduct hs hq ((neg_sq _).trans r2)]
    exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (heightRange hs hq i).1
  · apply sub_nonpos.mp
    rw [← shiftProduct hs hq r2, Fin.prod_univ_three]
    have u (i : Fin 3) := sub_nonpos.mpr (heightRange hs hq i).2
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (u 0) (u 1)) (u 2)

private lemma increasing {p q : ℝ} (hp : edge (-Real.sqrt 14) ≤ p) (h : p < q) :
    energy p < energy q := by
  have hr : Real.sqrt 14 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold edge at hp
  have pos : 0 < 144*(p+q)+20 := by linarith
  unfold energy
  nlinarith only [mul_pos (sub_pos.mpr h) pos]

private lemma endValue {w : ℝ} (hw : w^2 = 14) :
    energy (edge w) = 49/18 + 343*w/648 := by
  unfold energy edge
  nlinarith only [hw]

private noncomputable def pole := root (-Real.sqrt 14)
private noncomputable def level := (2*((1+Real.sqrt 14)/6)-1)/4
private noncomputable def heights : Fin 3 → ℝ := ![pole,level,level]

private lemma latitude {x y z : ℝ} (h : ‖xyz x y z‖ = 1) :
    ∃ θ : ℝ, polar z θ = xyz x y z ∧ polar z (θ+Real.pi) = xyz (-x) (-y) z := by
  let u : ℂ := ⟨x,y⟩
  have hsq : ⟪xyz x y z,xyz x y z⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, h, one_pow]
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hsq
  simp only [RCLike.inner_apply, conj_trivial] at hsq
  simp [xyz] at hsq
  have he : Real.sqrt (1-z^2) = ‖u‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    change 1-z^2 = x*x + y*y
    nlinarith
  refine ⟨u.arg, ?_, ?_⟩
  · unfold polar
    rw [he, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  · unfold polar
    rw [Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, he,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- Take the reference x-axis to the north pole; its three pairs are (1,2),
(3,6) and (4,5), with the latter two at the same height. -/
private lemma referenceHeights (hc : Configuration reference7) :
    halfHeights reference7 heights := by
  let Q : O := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 3) 2)
  have act (x y z : ℝ) : Q (xyz x y z) = xyz z y x := by
    ext i
    fin_cases i <;> rfl
  let a := (1 + Real.sqrt 14) / 6
  let m := Real.sqrt (7/12)
  let r := Real.sqrt (1-a^2)
  let t := Real.sqrt (1-level^2-m^2)
  have hp : pole = -a := by unfold pole root a; ring
  have unit (i : Fin 7) : ‖Q (reference7 i)‖ = 1 := (Q.norm_map _).trans (hc.2 i)
  have h₀ : ‖xyz r 0 (-a)‖ = 1 := by rw [← act]; exact unit 1
  have h₁ : ‖xyz t m level‖ = 1 := by rw [← act]; exact unit 3
  have h₂ : ‖xyz (-t) m level‖ = 1 := by rw [← act]; exact unit 4
  obtain ⟨α, a₀, a₁⟩ := latitude h₀
  obtain ⟨β, b₀, b₁⟩ := latitude h₁
  obtain ⟨γ, c₀, c₁⟩ := latitude h₂
  let pairs : Fin 3 → Fin 2 → Fin 7 := ![![1,2],![3,6],![4,5]]
  let θ : Fin 3 → ℝ := ![α, β, γ]
  have cover : ∀ i : Fin 7, i = 0 ∨ ∃ k j, pairs k j = i := by unfold pairs; decide
  have eq (i : Fin 3) (j : Fin 2) : Q (reference7 (pairs i j)) =
      polar (heights i) (θ i + j.val*Real.pi) := by
    fin_cases i <;> fin_cases j <;>
      simp [pairs, θ, heights, hp, a₀, a₁, b₀, b₁, c₀, c₁, reference7, act, t, m] <;> rfl
  refine ⟨Q, θ, ?_⟩
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    rcases cover i with rfl | ⟨k,j,rfl⟩
    · exact Or.inl (act 1 0 0)
    · exact Or.inr ⟨k,j,eq k j⟩
  · rintro (rfl | ⟨k,j,rfl⟩)
    · exact ⟨0,act 1 0 0⟩
    · exact ⟨pairs k j,eq k j⟩

private lemma reindex {X : Points 7} {z : Fin 3 → ℝ} (h : halfHeights X z)
    (σ : Equiv.Perm (Fin 3)) : halfHeights X (z ∘ σ) := by
  obtain ⟨Q, θ, hθ⟩ := h
  refine ⟨Q, θ ∘ σ, ?_⟩
  rw [hθ]
  ext p
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro (hp | ⟨i,j,hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨σ.symm i, j, by simpa using hp⟩
  · rintro (hp | ⟨i,j,hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨σ i, j, hp⟩

private lemma rigidHeights (hc : Configuration reference7) {z : Fin 3 → ℝ}
    (hs : (∑ i, z i) = -1/2) (hq : (∑ i, z i^2) = 2/3)
    (he : (∏ i, z i) = edge (-Real.sqrt 14)) : halfHeights reference7 z := by
  have hr : (-Real.sqrt 14)^2 = 14 := (neg_sq _).trans (Real.sq_sqrt (by norm_num))
  have hz := shiftProduct hs hq hr
  rw [he, sub_self] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  have hip : z i = pole := sub_eq_zero.mp hi
  let σ := Equiv.swap i (0 : Fin 3)
  have h0 : z (σ 0) = pole := (congrArg z (Equiv.swap_apply_right i 0)).trans hip
  rw [← Equiv.sum_comp σ z, Fin.sum_univ_three, h0] at hs
  rw [← Equiv.sum_comp σ (fun j => z j^2), Fin.sum_univ_three, h0] at hq
  have hp : pole + level + level = -1/2 := by unfold pole level root; ring
  have hpp : pole^2 + level^2 + level^2 = 2/3 := by
    unfold pole level root
    nlinarith only [hr]
  have hs' : z (σ 1) + z (σ 2) = 2*level := by linarith
  have heq : z (σ 1) = z (σ 2) := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith only [hq, hpp, congrArg (fun x : ℝ => x^2) hs', sq_nonneg (z (σ 1) - z (σ 2))]
  have p : z ∘ σ = heights := by
    have h1 : z (σ 1) = level := by linarith
    have h2 : z (σ 2) = level := heq.symm.trans h1
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have h := reindex (referenceHeights hc) σ.symm
  rw [← p, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  exact h

private lemma cubeInvariant {X Y : Points 7} (hs : shape X = shape Y) :
    cubeNorm X = cubeNorm Y := by
  obtain ⟨Q, σ, he⟩ := (shape_eq_iff X Y).mp hs
  unfold cubeNorm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  unfold dGram
  rw [he i, he j, Q.inner_map_map]

private lemma referenceValue (hM314 : M314) (hM320 : M320) :
    cubeNorm reference7 = 49/18 - 343*Real.sqrt 14/648 := by
  have hs : design7 reference7 := ⟨hM320.1.2,hM320.2.1⟩
  have hv : cubeNorm reference7 = energy (∏ i, heights i) :=
    hM314 _ _ hs (referenceHeights hM320.1)
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)
  have ep : (∏ i, heights i) = edge (-Real.sqrt 14) := by
    rw [Fin.prod_univ_three]
    change pole * level * level = _
    unfold pole level root edge
    nlinarith only [hr, congrArg (fun a => Real.sqrt 14*a) hr]
  rw [hv, ep, endValue ((neg_sq _).trans hr)]
  ring

private lemma halfCase (hM313 : M313) (hM314 : M314) (hM320 : M320)
    (X : Points 7) (hd : design7 X) (hh : hasHalf7 X) :
    49/18 - 343*Real.sqrt 14/648 ≤ cubeNorm X ∧ cubeNorm X ≤ 49/18 + 343*Real.sqrt 14/648 ∧
    (cubeNorm X = 49/18 - 343*Real.sqrt 14/648 ↔ shape X = shape reference7) := by
  obtain ⟨z, hz, hs, hq, rigid⟩ := hM313 X hd hh
  let p := ∏ i, z i
  have he : cubeNorm X = energy p := hM314 X z hd hz
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)
  have lo : energy (edge (-Real.sqrt 14)) = 49/18 - 343*Real.sqrt 14/648 := by
    rw [endValue ((neg_sq _).trans hr)]
    ring
  obtain ⟨hlo, hhi⟩ := productRange hs hq
  change edge (-Real.sqrt 14) ≤ p at hlo
  change p ≤ edge (Real.sqrt 14) at hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he, ← lo]
    exact hlo.eq_or_lt.elim (fun h => (congrArg energy h).le)
      (fun h => (increasing le_rfl h).le)
  · rw [he, ← endValue hr]
    exact hhi.eq_or_lt.elim (fun h => (congrArg energy h).le)
      (fun h => (increasing hlo h).le)
  · intro h
    have hp : p = edge (-Real.sqrt 14) := by
      rcases hlo.eq_or_lt with eq | lt
      · exact eq.symm
      · exact False.elim ((increasing le_rfl lt).ne (lo.trans (h.symm.trans he)))
    exact (rigid reference7 ⟨hM320.1.2,hM320.2.1⟩ (rigidHeights hM320.1 hs hq hp)).symm
  · intro h
    exact (cubeInvariant h).trans (referenceValue hM314 hM320)

end M315Work
open M315Work

theorem verifiedM315 (hM311 : M311) (hM313 : M313) (hM314 : M314) (hM303 : M303) (hM320 : M320) : M315 := by
  intro X hd sym
  have eq := fun hh => (halfCase hM313 hM314 hM320 X hd hh).2.2
  rcases sym with hh | hm
  · obtain ⟨lo,hi,_⟩ := halfCase hM313 hM314 hM320 X hd hh
    exact ⟨lo,hi,eq⟩
  · obtain ⟨Y, hY, hdual, _⟩ := (hM303 X hd).2.2
    obtain ⟨hsum, hmirror, _⟩ := hM311 X Y hd hY hdual
    obtain ⟨lo,hi,_⟩ := halfCase hM313 hM314 hM320 Y hY (hmirror.mp hm)
    exact ⟨by linarith only [hsum,hi], by linarith only [hsum,lo], eq⟩

end Sphere.Proofs
