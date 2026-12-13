import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M309Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma dSecond_symm {n : ℕ} (X v : Points n) (a b : Fin 3) :
    dSecond X v a b = dSecond X v b a := by
  unfold dSecond
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dSecond_trace {n : ℕ} (X v : Points n) (htan : Tangent X v) :
    dSecond X v 0 0 + dSecond X v 1 1 + dSecond X v 2 2 = 0 := by
  unfold dSecond
  have hs :
      (∑ i : Fin n, (X i 0 * v i 0 + v i 0 * X i 0)) +
          (∑ i : Fin n, (X i 1 * v i 1 + v i 1 * X i 1)) +
          (∑ i : Fin n, (X i 2 * v i 2 + v i 2 * X i 2)) =
        2 * ∑ i : Fin n, ⟪X i, v i⟫ := by
    simp_rw [← Finset.sum_add_distrib, inner_eq_sum_fin3, Fin.sum_univ_three]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hs]
  have hz : ∑ i : Fin n, ⟪X i, v i⟫ = 0 := Finset.sum_eq_zero fun i _ => htan i
  rw [hz, mul_zero]

private lemma design7_norm_dir_sq (X : Points 7) (hdes : design7 X) (e : E) (he : ‖e‖ = 1) :
    ∑ i : Fin 7, ⟪X i, e⟫ ^ 2 = 7 / 3 := by
  have hiso := hdes.2.2
  have hexp (i : Fin 7) :
      ⟪X i, e⟫ ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, (e a * e b) * (X i a * X i b) := by
    simp only [inner_eq_sum_fin3, Fin.sum_univ_three]
    ring
  simp_rw [hexp]
  trans ∑ i : Fin 7, ∑ a : Fin 3, ∑ b : Fin 3, (e a * e b) * (X i a * X i b)
  · rfl
  rw [Finset.sum_comm]
  have hswap :
      (∑ a : Fin 3, ∑ i : Fin 7, ∑ b : Fin 3, (e a * e b) * (X i a * X i b)) =
        ∑ a : Fin 3, ∑ b : Fin 3, (e a * e b) * ∑ i : Fin 7, X i a * X i b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hsub (a b : Fin 3) :
      (e a * e b) * ∑ i : Fin 7, X i a * X i b = (e a * e b) * (if a = b then (7 : ℝ) / 3 else 0) := by
    have ha := hiso a b
    norm_num at ha
    rw [ha]
  simp_rw [hsub]
  have ha (a : Fin 3) :
      ∑ b : Fin 3, (e a * e b) * (if a = b then (7 : ℝ) / 3 else 0) = (7 / 3 : ℝ) * (e a * e a) := by
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp_rw [ha, ← Finset.mul_sum]
  have hnorm : ∑ a : Fin 3, e a * e a = 1 := by
    rw [← inner_eq_sum_fin3, real_inner_self_eq_norm_sq, he, one_pow]
  rw [hnorm, mul_one]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private noncomputable def mkS0 (w : EuclideanSpace ℝ (Fin 8)) : Form3 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 2 * w 3
  | 1, 1 => 2 * w 4
  | 0, 1 => w 5
  | 1, 0 => w 5
  | 0, 2 => w 6
  | 2, 0 => w 6
  | 1, 2 => w 7
  | 2, 1 => w 7
  | _, _ => 0

private noncomputable def mkA0 (w : EuclideanSpace ℝ (Fin 8)) : Form3 := fun i j =>
  mkS0 w i j - if i = j then (2 * w 3 + 2 * w 4) / 3 else 0

private lemma mkS0_at (w : EuclideanSpace ℝ (Fin 8)) :
    mkS0 w 0 0 = 2 * w 3 ∧ mkS0 w 1 1 = 2 * w 4 ∧ mkS0 w 2 2 = 0 ∧
    mkS0 w 0 1 = w 5 ∧ mkS0 w 1 0 = w 5 ∧ mkS0 w 0 2 = w 6 ∧ mkS0 w 2 0 = w 6 ∧
    mkS0 w 1 2 = w 7 ∧ mkS0 w 2 1 = w 7 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma mkA0_tracelessSym (w : EuclideanSpace ℝ (Fin 8)) : tracelessSym (mkA0 w) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [mkA0, mkS0]
  · rw [Fin.sum_univ_three]
    simp [mkA0, mkS0]
    ring

private lemma mkA0_ne_zero (w : EuclideanSpace ℝ (Fin 8)) (hw_ne : w ≠ 0) :
    mkA0 w ≠ 0 ∨ xyz (w 0) (w 1) (w 2) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hA0z, hb0z⟩ := hboth
  have hw0 : w 0 = 0 := congrArg (fun x : E => x 0) hb0z
  have hw1 : w 1 = 0 := congrArg (fun x : E => x 1) hb0z
  have hw2 : w 2 = 0 := congrArg (fun x : E => x 2) hb0z
  have hw5 : w 5 = 0 := by simpa [mkA0, mkS0] using congrFun (congrFun hA0z 0) 1
  have hw6 : w 6 = 0 := by simpa [mkA0, mkS0] using congrFun (congrFun hA0z 0) 2
  have hw7 : w 7 = 0 := by simpa [mkA0, mkS0] using congrFun (congrFun hA0z 1) 2
  have h22 : mkA0 w 2 2 = 0 := congrFun (congrFun hA0z 2) 2
  have h00 : mkA0 w 0 0 = 0 := congrFun (congrFun hA0z 0) 0
  have h11 : mkA0 w 1 1 = 0 := congrFun (congrFun hA0z 1) 1
  change mkS0 w 2 2 - (2 * w 3 + 2 * w 4) / 3 = 0 at h22
  change mkS0 w 0 0 - (2 * w 3 + 2 * w 4) / 3 = 0 at h00
  change mkS0 w 1 1 - (2 * w 3 + 2 * w 4) / 3 = 0 at h11
  rw [(mkS0_at w).2.2.1] at h22
  rw [(mkS0_at w).1] at h00
  rw [(mkS0_at w).2.1] at h11
  have hw3 : w 3 = 0 := by linarith
  have hw4 : w 4 = 0 := by linarith
  apply hw_ne
  ext k
  fin_cases k <;> simp [PiLp.zero_apply, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]

private lemma mkA0_inner (w : EuclideanSpace ℝ (Fin 8)) (x v : E) :
    ⟪qact (mkA0 w) x + xyz (w 0) (w 1) (w 2), v⟫ =
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2 +
      w 3 * (x 0 * v 0 + v 0 * x 0) + w 4 * (x 1 * v 1 + v 1 * x 1) +
      w 5 * (x 0 * v 1 + v 0 * x 1) + w 6 * (x 0 * v 2 + v 0 * x 2) +
      w 7 * (x 1 * v 2 + v 1 * x 2) -
      ((2 * w 3 + 2 * w 4) / 3) * ⟪x, v⟫ := by
  have hq (a : Fin 3) :
      (qact (mkA0 w) x) a = ∑ b : Fin 3, (mkS0 w a b - if a = b then (2 * w 3 + 2 * w 4) / 3 else 0) * x b :=
    rfl
  obtain ⟨hs00, hs11, hs22, hs01, hs10, hs02, hs20, hs12, hs21⟩ := mkS0_at w
  rw [inner_add_left, inner_eq_sum_fin3, inner_eq_sum_fin3, inner_eq_sum_fin3,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [xyz0, xyz1, xyz2, hq 0, hq 1, hq 2,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [↓reduceIte]
  have hn01 : (0 : Fin 3) ≠ 1 := by decide
  have hn02 : (0 : Fin 3) ≠ 2 := by decide
  have hn10 : (1 : Fin 3) ≠ 0 := by decide
  have hn12 : (1 : Fin 3) ≠ 2 := by decide
  have hn20 : (2 : Fin 3) ≠ 0 := by decide
  have hn21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, hn01, hn02, hn10, hn12, hn20, hn21]
  rw [hs00, hs11, hs22, hs01, hs10, hs02, hs20, hs12, hs21]
  ring

end M309Work
open M309Work

theorem verifiedM309 (hM303 : M303) (hM308 : M308) : M309 := by
  intro X hdes b A hAsym
  have hconfig : Configuration X := (hM303 X hdes).1
  let V : Submodule ℝ (Points 7) :=
    { carrier := {v : Points 7 | Tangent X v}
      add_mem' := fun {u v} hu hv i => by
        change ⟪X i, u i + v i⟫ = 0
        rw [inner_add_right, hu i, hv i, add_zero]
      zero_mem' := fun i => by change ⟪X i, 0⟫ = 0; simp
      smul_mem' := fun r {v} hv i => by
        change ⟪X i, r • v i⟫ = 0
        rw [inner_smul_right, hv i, mul_zero] }
  let phi : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    { toFun := fun v => WithLp.toLp 2
        ![(∑ i : Fin 7, v.1 i) 0, (∑ i : Fin 7, v.1 i) 1, (∑ i : Fin 7, v.1 i) 2,
          dSecond X v.1 0 0, dSecond X v.1 1 1,
          dSecond X v.1 0 1, dSecond X v.1 0 2, dSecond X v.1 1 2]
      map_add' := fun u v => by
        ext k
        have hsum (a : Fin 3) :
            (∑ i : Fin 7, (u.1 + v.1) i) a =
              (∑ i : Fin 7, u.1 i) a + (∑ i : Fin 7, v.1 i) a := by
          have hs : ∑ i : Fin 7, (u.1 + v.1) i = (∑ i : Fin 7, u.1 i) + ∑ i : Fin 7, v.1 i := by
            simp_rw [Pi.add_apply, Finset.sum_add_distrib]
          rw [hs, PiLp.add_apply]
        have hd (a c : Fin 3) : dSecond X (u.1 + v.1) a c = dSecond X u.1 a c + dSecond X v.1 a c := by
          unfold dSecond
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, PiLp.add_apply]
          ring
        fin_cases k <;>
          simp only [PiLp.add_apply] <;>
          first | exact hsum 0 | exact hsum 1 | exact hsum 2 |
            exact hd 0 0 | exact hd 1 1 | exact hd 0 1 | exact hd 0 2 | exact hd 1 2
      map_smul' := fun r v => by
        ext k
        have hsum (a : Fin 3) :
            (∑ i : Fin 7, (r • v.1) i) a = r * (∑ i : Fin 7, v.1 i) a := by
          have hs : ∑ i : Fin 7, (r • v.1) i = r • ∑ i : Fin 7, v.1 i := by
            simp_rw [Pi.smul_apply, Finset.smul_sum]
          rw [hs, PiLp.smul_apply, smul_eq_mul]
        have hd (a c : Fin 3) : dSecond X (r • v.1) a c = r * dSecond X v.1 a c := by
          unfold dSecond
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        fin_cases k <;>
          simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul] <;>
          first | exact hsum 0 | exact hsum 1 | exact hsum 2 |
            exact hd 0 0 | exact hd 1 1 | exact hd 0 1 | exact hd 0 2 | exact hd 1 2 }
  by_cases htop : LinearMap.range phi = ⊤
  · let u : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2
      ![b 0, b 1, b 2, A 0 0, A 1 1, A 0 1, A 0 2, A 1 2]
    have hu : u ∈ LinearMap.range phi := by rw [htop]; trivial
    obtain ⟨v, hv⟩ := hu
    refine ⟨v.1, v.2, ?_, ?_⟩
    · ext a
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z) hv
      rcases (fun k : Fin 3 => by fin_cases k <;> simp : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) a
        with rfl | rfl | rfl
      · exact congrFun (congrArg WithLp.ofLp hk) 0
      · exact congrFun (congrArg WithLp.ofLp hk) 1
      · exact congrFun (congrArg WithLp.ofLp hk) 2
    · funext a c
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z) hv
      have h00 : dSecond X v.1 0 0 = A 0 0 := congrFun (congrArg WithLp.ofLp hk) 3
      have h11 : dSecond X v.1 1 1 = A 1 1 := congrFun (congrArg WithLp.ofLp hk) 4
      have h01 : dSecond X v.1 0 1 = A 0 1 := congrFun (congrArg WithLp.ofLp hk) 5
      have h02 : dSecond X v.1 0 2 = A 0 2 := congrFun (congrArg WithLp.ofLp hk) 6
      have h12 : dSecond X v.1 1 2 = A 1 2 := congrFun (congrArg WithLp.ofLp hk) 7
      have h22 : dSecond X v.1 2 2 = A 2 2 := by
        have ht1 := dSecond_trace X v.1 v.2
        have ht2 : A 0 0 + A 1 1 + A 2 2 = 0 := by
          have := hAsym.2
          rwa [Fin.sum_univ_three] at this
        linarith [h00, h11, ht1, ht2]
      rcases (fun k : Fin 3 => by fin_cases k <;> simp : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) a
        with rfl | rfl | rfl <;>
      rcases (fun k : Fin 3 => by fin_cases k <;> simp : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) c
        with rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h02
      · rw [dSecond_symm, h01, hAsym.1 0 1]
      · exact h11
      · exact h12
      · rw [dSecond_symm, h02, hAsym.1 0 2]
      · rw [dSecond_symm, h12, hAsym.1 1 2]
      · exact h22
  · exfalso
    have hbot : (LinearMap.range phi)ᗮ ≠ ⊥ := by
      intro hperp
      have hfin := Submodule.finrank_add_finrank_orthogonal (LinearMap.range phi)
      rw [hperp, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hfin
      have hlt : Module.finrank ℝ (LinearMap.range phi) <
          Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 8))) :=
        Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
      rw [finrank_top, finrank_euclideanSpace_fin] at hlt
      omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let b0 : E := xyz (w 0) (w 1) (w 2)
    let A0 : Form3 := mkA0 w
    have hA0_sym : tracelessSym A0 := mkA0_tracelessSym w
    have hne0 : A0 ≠ 0 ∨ b0 ≠ 0 := mkA0_ne_zero w hw_ne
    have hvanish : ∀ v : Points 7, Tangent X v → ∑ i : Fin 7, ⟪qact A0 (X i) + b0, v i⟫ = 0 := by
      intro v hv
      have hperp : ⟪phi ⟨v, hv⟩, w⟫ = 0 :=
        hw_mem (phi ⟨v, hv⟩) (LinearMap.mem_range_self phi ⟨v, hv⟩)
      have hcoord :
          (∑ i : Fin 7, ⟪qact A0 (X i) + b0, v i⟫) =
            ⟪phi ⟨v, hv⟩, w⟫ := by
        have hsum_apply (a : Fin 3) : (∑ i : Fin 7, v i) a = ∑ i : Fin 7, v i a := by
          have ssum : ∀ s : Finset (Fin 7), (∑ i ∈ s, v i) a = ∑ i ∈ s, v i a := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [PiLp.zero_apply]
            | @insert j s hj ih => simp [Finset.sum_insert hj, PiLp.add_apply, ih]
          exact ssum Finset.univ
        have hterm (i : Fin 7) :
            ⟪qact A0 (X i) + b0, v i⟫ =
              w 0 * v i 0 + w 1 * v i 1 + w 2 * v i 2 +
              w 3 * (X i 0 * v i 0 + v i 0 * X i 0) + w 4 * (X i 1 * v i 1 + v i 1 * X i 1) +
              w 5 * (X i 0 * v i 1 + v i 0 * X i 1) + w 6 * (X i 0 * v i 2 + v i 0 * X i 2) +
              w 7 * (X i 1 * v i 2 + v i 1 * X i 2) := by
          have hm := mkA0_inner w (X i) (v i)
          rw [hv i, mul_zero, sub_zero] at hm
          exact hm
        simp_rw [hterm]
        have hlhs :
            ∑ i : Fin 7,
                (w 0 * v i 0 + w 1 * v i 1 + w 2 * v i 2 +
                w 3 * (X i 0 * v i 0 + v i 0 * X i 0) + w 4 * (X i 1 * v i 1 + v i 1 * X i 1) +
                w 5 * (X i 0 * v i 1 + v i 0 * X i 1) + w 6 * (X i 0 * v i 2 + v i 0 * X i 2) +
                w 7 * (X i 1 * v i 2 + v i 1 * X i 2)) =
              w 0 * ∑ i : Fin 7, v i 0 + w 1 * ∑ i : Fin 7, v i 1 + w 2 * ∑ i : Fin 7, v i 2 +
              w 3 * dSecond X v 0 0 + w 4 * dSecond X v 1 1 +
              w 5 * dSecond X v 0 1 + w 6 * dSecond X v 0 2 + w 7 * dSecond X v 1 2 := by
          unfold dSecond
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        have p0 : (phi ⟨v, hv⟩).ofLp 0 = (∑ i : Fin 7, v i) 0 := rfl
        have p1 : (phi ⟨v, hv⟩).ofLp 1 = (∑ i : Fin 7, v i) 1 := rfl
        have p2 : (phi ⟨v, hv⟩).ofLp 2 = (∑ i : Fin 7, v i) 2 := rfl
        have p3 : (phi ⟨v, hv⟩).ofLp 3 = dSecond X v 0 0 := rfl
        have p4 : (phi ⟨v, hv⟩).ofLp 4 = dSecond X v 1 1 := rfl
        have p5 : (phi ⟨v, hv⟩).ofLp 5 = dSecond X v 0 1 := rfl
        have p6 : (phi ⟨v, hv⟩).ofLp 6 = dSecond X v 0 2 := rfl
        have p7 : (phi ⟨v, hv⟩).ofLp 7 = dSecond X v 1 2 := rfl
        rw [hlhs, PiLp.inner_apply, Fin.sum_univ_eight]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [p0, p1, p2, p3, p4, p5, p6, p7, hsum_apply 0, hsum_apply 1, hsum_apply 2]
      rw [hcoord, hperp]
    have hstat : ∀ k : Fin 7, ∃ t : ℝ, qact A0 (X k) + b0 = t • X k := by
      intro k
      let gk := qact A0 (X k) + b0
      let tk := ⟪gk, X k⟫
      let uk := gk - tk • X k
      let vk : Points 7 := fun j => if j = k then uk else 0
      have hvk_tan : Tangent X vk := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [vk, ↓reduceIte, uk, tk, inner_sub_right, inner_smul_right]
          have hn1 : ⟪X j, X j⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, hdes.1 j, one_pow]
          rw [hn1, mul_one, real_inner_comm]
          ring
        · simp [vk, hjk]
      have hsum0 := hvanish vk hvk_tan
      rw [Finset.sum_eq_single k] at hsum0
      · simp only [vk, ↓reduceIte] at hsum0
        have huk : ⟪uk, uk⟫ = 0 := by
          have : ⟪gk, uk⟫ = ⟪uk, uk⟫ + tk * ⟪X k, uk⟫ := by
            simp only [uk, inner_sub_left, inner_smul_left, conj_trivial]
            ring
          have hxu : ⟪X k, uk⟫ = 0 := by simpa [vk] using hvk_tan k
          rw [hxu, mul_zero, add_zero] at this
          linarith [this, hsum0]
        rw [real_inner_self_eq_norm_sq] at huk
        have huk0 : uk = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp huk)
        exact ⟨tk, sub_eq_zero.mp huk0⟩
      · intro j _ hjk; simp [vk, hjk]
      · simp
    obtain ⟨e, z, he, hcases⟩ := hM308 X A0 b0 hconfig hA0_sym hne0 hstat
    let Ppos := Finset.univ.filter (fun i : Fin 7 => X i = e)
    let Pneg := Finset.univ.filter (fun i : Fin 7 => X i = -e)
    let R := Finset.univ.filter (fun i : Fin 7 => X i ≠ e ∧ X i ≠ -e)
    have hPpos_le : Ppos.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      exact hconfig.1 (hi.2.trans hj.2.symm)
    have hPneg_le : Pneg.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      exact hconfig.1 (hi.2.trans hj.2.symm)
    have hdisj1 : Disjoint Ppos Pneg := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      have he0 : e = -e := hi1.2.symm.trans hi2.2
      have h2e : (2 : ℝ) • e = 0 := by
        calc (2 : ℝ) • e = e + e := two_smul ℝ e
          _ = e + -e := by conv_rhs => rw [← he0]
          _ = 0 := add_neg_cancel e
      have hnorm0 : ‖(2 : ℝ) • e‖ = 0 := by rw [h2e, norm_zero]
      rw [norm_smul, Real.norm_ofNat, he, mul_one] at hnorm0
      norm_num at hnorm0
    have hdisj2 : Disjoint (Ppos ∪ Pneg) R := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Ppos, Pneg, R, Finset.mem_union, Finset.mem_filter] at hi1 hi2
      rcases hi1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact hi2.2.1 h
      · exact hi2.2.2 h
    have hunion : (Ppos ∪ Pneg) ∪ R = Finset.univ := by
      ext i
      simp only [Ppos, Pneg, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases h1 : X i = e
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : X i = -e
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hcard_sum : Ppos.card + Pneg.card + R.card = 7 := by
      have h1 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hR_z : ∀ i ∈ R, ⟪X i, e⟫ = z := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hcases i with h1 | h2 | h3
      · exact (hi.2.1 h1).elim
      · exact (hi.2.2 h2).elim
      · exact h3
    have hsum1 : ∑ i : Fin 7, ⟪X i, e⟫ = 0 := by
      rw [← sum_inner, hdes.2.1, inner_zero_left]
    have hsum2 : ∑ i : Fin 7, ⟪X i, e⟫ ^ 2 = 7 / 3 := design7_norm_dir_sq X hdes e he
    have hsplit1 :
        ∑ i : Fin 7, ⟪X i, e⟫ = (Ppos.card : ℝ) - Pneg.card + R.card * z := by
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hp1 : ∑ i ∈ Ppos, ⟪X i, e⟫ = (Ppos.card : ℝ) := by
        have hi : ∀ i ∈ Ppos, ⟪X i, e⟫ = 1 := fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, real_inner_self_eq_norm_sq, he, one_pow]
        rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hp2 : ∑ i ∈ Pneg, ⟪X i, e⟫ = -(Pneg.card : ℝ) := by
        have hi : ∀ i ∈ Pneg, ⟪X i, e⟫ = -1 := fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, inner_neg_left, real_inner_self_eq_norm_sq, he, one_pow]
        rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]
        ring
      have hp3 : ∑ i ∈ R, ⟪X i, e⟫ = (R.card : ℝ) * z := by
        rw [Finset.sum_congr rfl hR_z, Finset.sum_const, nsmul_eq_mul]
      rw [hp1, hp2, hp3]
      ring
    have hsplit2 :
        ∑ i : Fin 7, ⟪X i, e⟫ ^ 2 = (Ppos.card : ℝ) + Pneg.card + R.card * z ^ 2 := by
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hp1 : ∑ i ∈ Ppos, ⟪X i, e⟫ ^ 2 = (Ppos.card : ℝ) := by
        have hi : ∀ i ∈ Ppos, ⟪X i, e⟫ ^ 2 = 1 := fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, real_inner_self_eq_norm_sq, he]
          norm_num
        rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hp2 : ∑ i ∈ Pneg, ⟪X i, e⟫ ^ 2 = (Pneg.card : ℝ) := by
        have hi : ∀ i ∈ Pneg, ⟪X i, e⟫ ^ 2 = 1 := fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, inner_neg_left, real_inner_self_eq_norm_sq, he]
          norm_num
        rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hp3 : ∑ i ∈ R, ⟪X i, e⟫ ^ 2 = (R.card : ℝ) * z ^ 2 := by
        have hi : ∀ i ∈ R, ⟪X i, e⟫ ^ 2 = z ^ 2 := fun i hi => by rw [hR_z i hi]
        rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]
      rw [hp1, hp2, hp3]
    have hp_cases : Ppos.card = 0 ∨ Ppos.card = 1 := by omega
    have hq_cases : Pneg.card = 0 ∨ Pneg.card = 1 := by omega
    rcases hp_cases with hp0 | hp1 <;> rcases hq_cases with hq0 | hq1
    · have hr7 : R.card = 7 := by omega
      rw [hp0, hq0, hr7] at hsplit1 hsplit2
      norm_num at hsplit1 hsplit2
      nlinarith
    · have hr6 : R.card = 6 := by omega
      rw [hp0, hq1, hr6] at hsplit1 hsplit2
      norm_num at hsplit1 hsplit2
      nlinarith
    · have hr6 : R.card = 6 := by omega
      rw [hp1, hq0, hr6] at hsplit1 hsplit2
      norm_num at hsplit1 hsplit2
      nlinarith
    · have hr5 : R.card = 5 := by omega
      rw [hp1, hq1, hr5] at hsplit1 hsplit2
      norm_num at hsplit1 hsplit2
      nlinarith

end Sphere.Proofs
