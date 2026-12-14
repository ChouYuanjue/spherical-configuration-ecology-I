import SphereTasks.Part2

namespace Sphere.Proofs
open Sphere.Tasks Set Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Topology

private theorem continuousGap {n : ℕ} (X : Points n) (s : ℝ) :
    Continuous (fun Y : Points n => gap X Y s) := by
  unfold gap Energy dot expPot
  fun_prop

private theorem mixtureGap {n k : ℕ} (X Y : Points n) (w a : Fin k → ℝ) :
    Energy (dot (mixture w a)) X - Energy (dot (mixture w a)) Y =
      ∑ i, w i * gap X Y (a i) := by
  unfold gap Energy dot mixture
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;>
    intro i _ <;> rw [Finset.sum_comm]

private theorem padAverage {n m : ℕ} {X : Points n} {K : Set (Points n)} {I : Set ℝ}
    (hK : K.Nonempty) (h : RivalAverage X K I m 0) :
    ∃ Y : Fin m → Points n, ∃ p : Fin m → ℝ,
      (∀ i, 0 ≤ p i ∧ Y i ∈ K) ∧ (∑ i, p i) = 1 ∧
      ∀ s ∈ I, 0 ≤ ∑ i, p i * gap X (Y i) s := by
  obtain ⟨k,Y,p,hk,hp,hsum,hb⟩ := h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨Z,hZ⟩ := hK
  refine ⟨Fin.addCases Y (fun _ : Fin l => Z), Fin.addCases p (fun _ : Fin l => 0),
    ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using ⟨(hp j).1.le,(hp j).2⟩
    · simpa using hZ
  · simpa [Fin.sum_univ_add] using hsum
  · intro s hs
    simpa [Fin.sum_univ_add] using hb s hs

private theorem trimAverage {n m : ℕ} {X : Points n} {K : Set (Points n)} {I : Set ℝ}
    (Y : Fin m → Points n) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ Y i ∈ K)
    (hsum : ∑ i, p i = 1) (hband : ∀ s ∈ I, 0 ≤ ∑ i, p i * gap X (Y i) s) :
    RivalAverage X K I m 0 := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i => 0 < p i)
  let e : Fin S.card ≃ {i // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have eqSum (g : Fin m → ℝ) : (∑ j, p (e j) * g (e j)) = ∑ i, p i * g i := by
    calc
      _ = ∑ i : S, p i * g i := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ i ∈ S, p i * g i := Finset.sum_coe_sort S (fun i => p i * g i)
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i hi hnot => by
        have hz : p i = 0 := le_antisymm (by simpa [S, not_lt] using hnot) (hp i).1
        simp [hz]
  refine ⟨S.card, fun j => Y (e j), fun j => p (e j), ?_,
    fun j => ⟨(Finset.mem_filter.mp (e j).property).2, (hp (e j)).2⟩, ?_, ?_⟩
  · exact (Finset.card_le_card (Finset.subset_univ S)).trans_eq (by simp)
  · simpa using (eqSum (fun _ => 1)).trans (by simpa using hsum)
  · intro s hs
    simp only [zero_mul]
    rw [eqSum (fun i => gap X (Y i) s)]
    exact hband s hs

theorem verifiedM226 (hM224 : M224) (hM225 : M225) : M226 := by
  classical
  intro n X K hn hX hK
  let m := 2 * (InnerValues X).ncard - 1
  constructor
  · rintro ⟨k,w,a,hw,_,ha,hwin⟩ ⟨l,Y,p,_,hp,hsum,hband⟩
    have hl : Nonempty (Fin l) := by
      by_contra h
      let := not_nonempty_iff.mp h
      simp at hsum
    have hneg (j : Fin l) : (∑ i, w i * gap X (Y j) (a i)) < 0 := by
      rw [← mixtureGap]
      exact sub_neg.mpr (hwin (Y j) (hp j).2)
    have H : (∑ j, p j * ∑ i, w i * gap X (Y j) (a i)) < 0 :=
      Finset.sum_neg (fun j _ => mul_neg_of_pos_of_neg (hp j).1 (hneg j)) Finset.univ_nonempty
    have H' : 0 ≤ ∑ i, w i * ∑ j, p j * gap X (Y j) (a i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw.2.2 i).1.le (by simpa using hband (a i) (ha i))
    simp only [Finset.mul_sum] at H H'
    rw [Finset.sum_comm] at H'
    have heq (j : Fin l) (i : Fin k) :
        p j * (w i * gap X (Y j) (a i)) = w i * (p j * gap X (Y j) (a i)) := by ring
    simp only [heq] at H
    exact (not_lt_of_ge H') H
  · intro hno
    by_contra hfail
    let K' := K ∩ {Y | MaxLe Y (maxDot X)}
    obtain ⟨π,hπ,hπgood⟩ := hM224 n X K hn hX hK hfail
    have hKne : K'.Nonempty := by
      by_contra h
      have hz : K' = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have ht := hπ.2
      rw [show K'ᶜ = univ by rw [hz]; simp, hπ.1] at ht
      exact one_ne_zero ht
    have hK' : CompactRivals K' := by
      refine ⟨hK.1.inter_right ?_, hKne, fun Y h => hK.2.2 Y h.1⟩
      have hE : {Y : Points n | MaxLe Y (maxDot X)} =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {Y | ⟪Y i,Y j⟫ ≤ maxDot X} := by
        ext Y
        simp [MaxLe]
      rw [hE]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    have htrunc (q : ℕ) : RivalAverage X K' (Icc 0 ((q : ℝ)+1)) m 0 := by
      apply hM225 n X K' _ hn hX hK' (fun Y h => h.2) (by positivity)
      refine ⟨π,hπ,fun s hs => ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hp
      · simp [gap, Energy, dot, expPot]
      · exact hπgood s hp
    let S : Set ((Fin m → Points n) × (Fin m → ℝ)) :=
      (Set.pi univ fun _ => K') ×ˢ (Set.pi univ fun _ => Icc 0 1)
    have hcS : IsCompact S := (isCompact_univ_pi fun _ => hK'.1).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
    let T (q : ℕ) : Set ((Fin m → Points n) × (Fin m → ℝ)) :=
      S ∩ ({z | ∑ i, z.2 i = 1} ∩ ⋂ s ∈ Icc 0 ((q : ℝ)+1),
        {z | 0 ≤ ∑ i, z.2 i * gap X (z.1 i) s})
    have hcT (q : ℕ) : IsClosed (T q) := by
      refine hcS.isClosed.inter ((isClosed_eq (by fun_prop) continuous_const).inter ?_)
      exact isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by
          apply continuous_finsetSum
          intro i _
          exact ((continuous_apply i).comp continuous_snd).mul
            ((continuousGap X s).comp ((continuous_apply i).comp continuous_fst)))
    have hneT (q : ℕ) : (T q).Nonempty := by
      obtain ⟨Y,p,hp,hs,hg⟩ := padAverage hKne (htrunc q)
      refine ⟨(Y,p), ⟨fun i _ => (hp i).2, fun i _ => ⟨(hp i).1, ?_⟩⟩,
        hs, mem_iInter.mpr fun s => mem_iInter.mpr (hg s)⟩
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => (hp j).1) (Finset.mem_univ i)
    have hmono (q : ℕ) : T (q+1) ⊆ T q := by
      intro z hz
      refine ⟨hz.1,hz.2.1,mem_iInter.mpr fun s => mem_iInter.mpr fun hs => ?_⟩
      exact mem_iInter.mp (mem_iInter.mp hz.2.2 s) ⟨hs.1, by push_cast; linarith [hs.2]⟩
    obtain ⟨⟨Y,p⟩,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T hmono hneT (hcS.of_isClosed_subset (hcT 0) inter_subset_left) hcT
    have H (q : ℕ) := mem_iInter.mp h q
    apply hno
    refine trimAverage Y p (fun i => ⟨((H 0).1.2 i (mem_univ i)).1,
      ((H 0).1.1 i (mem_univ i)).1⟩) (H 0).2.1 ?_
    intro s hs
    obtain ⟨q,hq⟩ := exists_nat_ge s
    exact mem_iInter.mp (mem_iInter.mp (H q).2.2 s) ⟨(mem_Ioi.mp hs).le, by linarith⟩
end Sphere.Proofs
