import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M572Work

private abbrev Vel := {v : Points 8 // cubeVel v}
private abbrev Edge := Fin 3 × Fin 4

private noncomputable def scale : ℝ := 1 / Real.sqrt 3
private lemma scale_ne : scale ≠ 0 := by unfold scale; positivity

private noncomputable def ip (i : Fin 8) (x : E) : ℝ :=
  cubeSigns i 0 * x 0 + cubeSigns i 1 * x 1 + cubeSigns i 2 * x 2

private lemma inner_cube (i : Fin 8) (x : E) : ⟪cubeRep i, x⟫ = scale * ip i x := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, cubeRep, xyz, scale, ip]
  ring

private noncomputable def raw (v : Points 8) (a : Fin 3) (i : Fin 4) : ℝ :=
  let j : Fin 8 := ⟨4 + (i.val ^^^ (a.val + 1)) % 4, by omega⟩
  let k : Fin 8 := ⟨i.val, by omega⟩
  ip k (v j) + ip j (v k)

private lemma row_scale (v : Points 8) (a : Fin 3) (i : Fin 4) :
    cubeRow a v i = scale * raw v a i := by
  unfold cubeRow edgeD raw
  dsimp only
  rw [real_inner_comm (cubeRep _), inner_cube, inner_cube, mul_add, add_comm]

private lemma tangent_equiv (v : Points 8) :
    Tangent cubeRep v ↔ ∀ i, ip i (v i) = 0 := by
  simp [Tangent, inner_cube, scale_ne]

private lemma center_equiv (v : Points 8) :
    Centered v ↔ ∀ a : Fin 3, (∑ i, v i a) = 0 := by
  unfold Centered
  simp only [Fin.sum_univ_eight]
  constructor
  · intro h a
    simpa using congrArg (fun x : E => x a) h
  · intro h
    apply PiLp.ext
    intro a
    simpa using h a

private noncomputable def mixed (v : Points 8) (a b : Fin 3) : ℝ :=
  ∑ i, cubeSigns i a * v i b

private lemma frame_equiv {v : Points 8} (hv : cubeVel v)
    (hf : ∀ a b : Fin 3, a ≠ b →
      (∑ i, (cubeRep i a * v i b + v i a * cubeRep i b)) = 0) :
    ∀ a b : Fin 3, a ≠ b → mixed v a b = 0 := by
  have hc : ∀ i a, cubeRep i a = scale * cubeSigns i a := by
    intro i a
    fin_cases a <;> simp [cubeRep, scale, xyz]
  intro a b hab
  have hs : scale * (mixed v a b + mixed v b a) = 0 := by
    rw [← hf a b hab, mixed, mixed, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc, hc]
    ring
  have he : mixed v a b = mixed v b a := hv.2.2 a b
  linarith [(mul_eq_zero.mp hs).resolve_left scale_ne]

private noncomputable def row (e : Edge) (v : Vel) := raw v.val e.1 e.2

private lemma rank_raw :
    cubeRowsRank = Module.finrank ℝ (Submodule.span ℝ (Set.range row)) := by
  let r := fun e : Edge => fun v : Vel => cubeRow e.1 v.val e.2
  have he : ∀ e, r e = scale • row e := by
    intro e
    funext v
    exact row_scale v.val _ _
  have hspan : Submodule.span ℝ (Set.range r) = Submodule.span ℝ (Set.range row) := by
    apply le_antisymm <;> apply Submodule.span_le.2
    · rintro _ ⟨e, rfl⟩
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))
    · rintro _ ⟨e, rfl⟩
      have hm := (Submodule.span ℝ (Set.range r)).smul_mem scale⁻¹
        (Submodule.subset_span (Set.mem_range_self e))
      rw [he, inv_smul_smul₀ scale_ne] at hm
      exact hm
  change Module.finrank ℝ (Submodule.span ℝ (Set.range r)) = _
  rw [hspan]

-- Three sign modes, three parity-twisted sign modes and two constant modes.
private noncomputable def witness (t : Fin 8 → ℝ) : Points 8 :=
  ![xyz (t 0 + 2*t 2 - t 3 - t 4 - t 6 + t 7) (t 1 - t 2 + 2*t 3 - t 4 + t 5 - t 7) (-t 0 - t 1 - t 2 - t 3 + 2*t 4 - t 5 + t 6),
    xyz (t 0 + 2*t 2 + t 3 + t 4 + t 6 - t 7) (-t 1 + t 2 + 2*t 3 - t 4 - t 5 - t 7) (t 0 + t 1 + t 2 - t 3 + 2*t 4 + t 5 + t 6),
    xyz (-t 0 + 2*t 2 + t 3 - t 4 + t 6 + t 7) (t 1 + t 2 + 2*t 3 + t 4 - t 5 + t 7) (t 0 + t 1 - t 2 + t 3 + 2*t 4 - t 5 - t 6),
    xyz (-t 0 + 2*t 2 - t 3 + t 4 - t 6 - t 7) (-t 1 - t 2 + 2*t 3 + t 4 + t 5 + t 7) (-t 0 - t 1 + t 2 + t 3 + 2*t 4 + t 5 - t 6),
    xyz (-t 0 - 2*t 2 + t 3 + t 4 - t 6 + t 7) (-t 1 + t 2 - 2*t 3 + t 4 + t 5 - t 7) (t 0 + t 1 + t 2 + t 3 - 2*t 4 - t 5 + t 6),
    xyz (-t 0 - 2*t 2 - t 3 - t 4 + t 6 - t 7) (t 1 - t 2 - 2*t 3 + t 4 - t 5 - t 7) (-t 0 - t 1 - t 2 + t 3 - 2*t 4 + t 5 + t 6),
    xyz (t 0 - 2*t 2 - t 3 + t 4 + t 6 + t 7) (-t 1 - t 2 - 2*t 3 - t 4 - t 5 + t 7) (-t 0 - t 1 + t 2 - t 3 - 2*t 4 - t 5 - t 6),
    xyz (t 0 - 2*t 2 + t 3 - t 4 - t 6 - t 7) (t 1 + t 2 - 2*t 3 - t 4 + t 5 + t 7) (t 0 + t 1 - t 2 - t 3 - 2*t 4 + t 5 - t 6)]

private def pick : Fin 8 → Edge := ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)]

private noncomputable def basisRow (j : Fin 8) := row (pick j)

set_option maxHeartbeats 4000000 in
private lemma witness_vel (t : Fin 8 → ℝ) : cubeVel (witness t) := by
  refine ⟨(tangent_equiv _).2 ?_, (center_equiv _).2 ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ip, cubeSigns, witness, xyz] <;> ring
  · intro a
    fin_cases a <;> simp [Fin.sum_univ_eight, witness, xyz] <;> ring
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_eight, cubeSigns, witness, xyz] <;> ring

private noncomputable def test (t : Fin 8 → ℝ) : Vel := ⟨witness t, witness_vel t⟩

private noncomputable def values (t : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![-4*t 0 - 8*t 2 + 4*t 6 - 4*t 7,
    -4*t 0 - 8*t 2 - 4*t 6 + 4*t 7,
    -4*t 0 + 8*t 2 + 4*t 6 + 4*t 7,
    -4*t 0 + 8*t 2 - 4*t 6 - 4*t 7,
    -4*t 1 - 8*t 3 - 4*t 5 + 4*t 7,
    -4*t 1 + 8*t 3 - 4*t 5 - 4*t 7,
    -4*t 1 - 8*t 3 + 4*t 5 - 4*t 7,
    4*t 0 + 4*t 1 - 8*t 4 + 4*t 5 - 4*t 6]

set_option maxHeartbeats 4000000 in
private lemma eval_test (t : Fin 8 → ℝ) (i : Fin 8) :
    basisRow i (test t) = values t i := by
  fin_cases i <;>
    norm_num [basisRow, pick, row, raw, ip, cubeSigns, test, witness, xyz, values] <;> ring

set_option maxHeartbeats 2000000 in
private lemma basis_indep : LinearIndependent ℝ basisRow := by
  apply Fintype.linearIndependent_iff.2
  intro g h i
  have he (t : Fin 8 → ℝ) : ∑ j, g j * values t j = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval_test, Pi.zero_apply]
      using congrFun h (test t)
  have h0 := he ![1, 0, 0, 0, 0, 0, 0, 0]
  have h1 := he ![0, 1, 0, 0, 0, 0, 0, 0]
  have h2 := he ![0, 0, 1, 0, 0, 0, 0, 0]
  have h3 := he ![0, 0, 0, 1, 0, 0, 0, 0]
  have h4 := he ![0, 0, 0, 0, 1, 0, 0, 0]
  have h5 := he ![0, 0, 0, 0, 0, 1, 0, 0]
  have h6 := he ![0, 0, 0, 0, 0, 0, 1, 0]
  have h7 := he ![0, 0, 0, 0, 0, 0, 0, 1]
  norm_num [values, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases i <;> dsimp <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma extra_mem {e : Edge} (c : Fin 8 → ℝ)
    (h : ∀ v : Vel, row e v = ∑ j, c j * basisRow j v) :
    row e ∈ Submodule.span ℝ (Set.range basisRow) := by
  have he : row e = ∑ j, c j • basisRow j := by
    funext v
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h v
  rw [he]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

set_option maxHeartbeats 3000000 in
private lemma span_rows :
    Submodule.span ℝ (Set.range row) = Submodule.span ℝ (Set.range basisRow) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨⟨a,i⟩, rfl⟩
    fin_cases a <;> fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · apply extra_mem ![-1, 1, 1, -1, -1, 1, 1, 0]
      intro v
      have c2 := (center_equiv _).mp v.property.2.1 2
      norm_num [Fin.sum_univ_eight, row, basisRow, pick, raw, ip, cubeSigns] at c2 ⊢
      linear_combination (2) * c2
    · exact Submodule.subset_span ⟨7, rfl⟩
    · apply extra_mem ![-1 / 2, -1 / 2, -1 / 2, -1 / 2, -1, -1, 0, -1]
      intro v
      have t0 := (tangent_equiv _).mp v.property.1 0
      have t1 := (tangent_equiv _).mp v.property.1 1
      have t2 := (tangent_equiv _).mp v.property.1 2
      have t3 := (tangent_equiv _).mp v.property.1 3
      have t4 := (tangent_equiv _).mp v.property.1 4
      have t5 := (tangent_equiv _).mp v.property.1 5
      have t6 := (tangent_equiv _).mp v.property.1 6
      have t7 := (tangent_equiv _).mp v.property.1 7
      have c0 := (center_equiv _).mp v.property.2.1 0
      norm_num [Fin.sum_univ_eight, row, basisRow, pick, raw, ip, cubeSigns] at t0 t1 t2 t3 t4 t5 t6 t7 c0 ⊢
      linear_combination (1 / 2) * t0 + (1 / 2) * t1 + (1 / 2) * t2 + (1 / 2) * t3 + (1 / 2) * t4 + (1 / 2) * t5 + (1 / 2) * t6 + (1 / 2) * t7 + c0
    · apply extra_mem ![-1 / 2, -1 / 2, -3 / 2, 1 / 2, 0, -1, -1, -1]
      intro v
      have t0 := (tangent_equiv _).mp v.property.1 0
      have t1 := (tangent_equiv _).mp v.property.1 1
      have t2 := (tangent_equiv _).mp v.property.1 2
      have t3 := (tangent_equiv _).mp v.property.1 3
      have t4 := (tangent_equiv _).mp v.property.1 4
      have t5 := (tangent_equiv _).mp v.property.1 5
      have t6 := (tangent_equiv _).mp v.property.1 6
      have t7 := (tangent_equiv _).mp v.property.1 7
      have c1 := (center_equiv _).mp v.property.2.1 1
      have c2 := (center_equiv _).mp v.property.2.1 2
      norm_num [Fin.sum_univ_eight, row, basisRow, pick, raw, ip, cubeSigns] at t0 t1 t2 t3 t4 t5 t6 t7 c1 c2 ⊢
      linear_combination (1 / 2) * t0 + (1 / 2) * t1 + (1 / 2) * t2 + (1 / 2) * t3 + (1 / 2) * t4 + (1 / 2) * t5 + (1 / 2) * t6 + (1 / 2) * t7 + c1 - c2
    · apply extra_mem ![1, -1, 0, 0, 1, 0, -1, 1]
      intro v
      have c0 := (center_equiv _).mp v.property.2.1 0
      have c1 := (center_equiv _).mp v.property.2.1 1
      have c2 := (center_equiv _).mp v.property.2.1 2
      norm_num [Fin.sum_univ_eight, row, basisRow, pick, raw, ip, cubeSigns] at c0 c1 c2 ⊢
      linear_combination -c0 - c1 - c2

  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨pick i, rfl⟩

private lemma row_rank : cubeRowsRank = 8 := by
  rw [rank_raw, span_rows, finrank_span_eq_card basis_indep, Fintype.card_fin]

private noncomputable def signed (v : Points 8) (a : Fin 3) (i : Fin 8) :=
  cubeSigns i a * v i a

private def other (a : Fin 3) (i : Fin 4) : Fin 8 :=
  ⟨4 + (i.val ^^^ (a.val + 1)) % 4, by omega⟩

private noncomputable def pairSum (v : Points 8) (a : Fin 3) (i : Fin 4) :=
  signed v a ⟨i.val, by omega⟩ + signed v a (other a i)

private lemma raw_pair {v : Points 8} (hv : cubeVel v) (a : Fin 3) (i : Fin 4) :
    raw v a i = -2 * pairSum v a i := by
  have hi := (tangent_equiv v).mp hv.1 ⟨i.val, by omega⟩
  have hj := (tangent_equiv v).mp hv.1 (other a i)
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [raw, pairSum, other, signed, ip, cubeSigns] at hi hj ⊢ <;>
    linear_combination hi + hj

-- For each retained edge direction, the six constraints (centre, two mixed
-- entries, three pair differences) leave only the two parity constants.
set_option maxHeartbeats 2000000 in
private lemma axis_constant {v : Points 8} (a : Fin 3) (hv : cubeVel v)
    (hm : ∀ b c : Fin 3, b ≠ c → mixed v b c = 0)
    (he : ∀ i, cubeRow a v i = cubeRow a v 0) (i : Fin 8) :
    signed v a i = signed v a (if i.val < 4 then 0 else 4) := by
  have hp (j : Fin 4) : pairSum v a j = pairSum v a 0 := by
    have h := he j
    rw [row_scale, row_scale, raw_pair hv, raw_pair hv] at h
    exact mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0) (mul_left_cancel₀ scale_ne h)
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have hc := (center_equiv v).mp hv.2.1 a
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl | rfl
  · have h4 := hm 1 0 (by decide)
    have h5 := hm 2 0 (by decide)
    norm_num [pairSum, other, signed, mixed, cubeSigns, Fin.sum_univ_eight] at h1 h2 h3 hc h4 h5
    fin_cases i <;> norm_num [signed, cubeSigns] <;> linarith only [h1,h2,h3,hc,h4,h5]
  · have h4 := hm 2 1 (by decide)
    have h5 := hm 0 1 (by decide)
    norm_num [pairSum, other, signed, mixed, cubeSigns, Fin.sum_univ_eight] at h1 h2 h3 hc h4 h5
    fin_cases i <;> norm_num [signed, cubeSigns] <;> linarith only [h1,h2,h3,hc,h4,h5]
  · have h4 := hm 0 2 (by decide)
    have h5 := hm 1 2 (by decide)
    norm_num [pairSum, other, signed, mixed, cubeSigns, Fin.sum_univ_eight] at h1 h2 h3 hc h4 h5
    fin_cases i <;> norm_num [signed, cubeSigns] <;> linarith only [h1,h2,h3,hc,h4,h5]

end M572Work
open M572Work

theorem verifiedM572 (hM129 : M129) : M572 := by
  refine ⟨row_rank, ?_⟩
  intro v k hv he hf i j hij
  have hm := frame_equiv hv hf
  have h (a : Fin 3) (ha : a ≠ k) : signed v a i = signed v a j := by
    rw [axis_constant a hv hm (he a ha) i, axis_constant a hv hm (he a ha) j]
    simp only [hij]
  have hs (r : Fin 8) : signed v 0 r + signed v 1 r + signed v 2 r = 0 :=
    (tangent_equiv _).mp hv.1 r
  intro a
  change signed v a i = signed v a j
  by_cases hak : a = k
  · subst a
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · linarith only [hs i, hs j, h 1 (by decide), h 2 (by decide)]
    · linarith only [hs i, hs j, h 2 (by decide), h 0 (by decide)]
    · linarith only [hs i, hs j, h 0 (by decide), h 1 (by decide)]
  · exact h a hak

end Sphere.Proofs
