import SphereTasks.Part4
import Mathlib.Data.Fintype.EquivFin

namespace Sphere.Proofs.M440Work
open Sphere.Tasks
open scoped RealInnerProductSpace

private theorem mirrorPartner_inner {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪reflection u x, u⟫ = -⟪x,u⟫ := by
  have hn : ⟪u,u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  rw [reflection, inner_sub_left, real_inner_smul_left, hn]
  ring

private theorem mirrorPartner_involutive {u : E} (hu : ‖u‖ = 1) :
    Function.Involutive (reflection u) := by
  intro x
  change reflection u x - (2 * ⟪reflection u x,u⟫) • u = x
  rw [mirrorPartner_inner hu, reflection]
  have hh : 2 * -⟪x,u⟫ = -(2 * ⟪x,u⟫) := by ring
  rw [hh, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem mirrorLabelInvolution {n : ℕ} {X : Points n} {u : E}
    (hx : Configuration X) (hm : Mirror X u) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧
      ∀ i, X (f i) = reflection u (X i) := by
  classical
  have hp : ∀ i, ∃ j, X j = reflection u (X i) := by
    intro i
    have h : reflection u (X i) ∈ reflection u '' Set.range X :=
      ⟨X i, ⟨i,rfl⟩, rfl⟩
    rw [hm.2] at h
    exact h
  choose f hf using hp
  refine ⟨f, ?_, hf⟩
  intro i
  apply hx.1
  calc
    X (f (f i)) = reflection u (X (f i)) := hf (f i)
    _ = reflection u (reflection u (X i)) := by rw [hf i]
    _ = X i := mirrorPartner_involutive hm.1 (X i)

theorem mirrorLabel_height {n : ℕ} {X : Points n} {u : E} {f : Fin n → Fin n}
    (hm : Mirror X u) (hf : ∀ i, X (f i) = reflection u (X i)) (i : Fin n) :
    ⟪X (f i),u⟫ = -⟪X i,u⟫ := by
  rw [hf, mirrorPartner_inner hm.1]

theorem mirror_fixed_ncard_eq_height {n : ℕ} {X : Points n} {u : E}
    (hx : Configuration X) (hm : Mirror X u) :
    (fixed X u).ncard = {i | ⟪X i,u⟫ = 0}.ncard := by
  have e : fixed X u = X '' {i | ⟪X i,u⟫ = 0} := by
    ext x
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      refine ⟨i, ?_, rfl⟩
      change ⟪X i,u⟫ = 0
      have z := mirrorPartner_inner hm.1 (X i)
      rw [h] at z
      linarith
    · rintro ⟨i,hi,rfl⟩
      have h : ⟪X i,u⟫ = 0 := hi
      exact ⟨⟨i,rfl⟩, by simp [reflection,h]⟩
  rw [e, Set.ncard_image_of_injective _ hx.1]

theorem mirror_card_split {n : ℕ} {X : Points n} {u : E}
    (hx : Configuration X) (hm : Mirror X u) :
    2 * (Finset.univ.filter (fun i => 0 < ⟪X i,u⟫)).card +
      (fixed X u).ncard = n := by
  classical
  obtain ⟨f,hInv,hf⟩ := mirrorLabelInvolution hx hm
  let P : Finset (Fin n) := Finset.univ.filter fun i => 0 < ⟪X i,u⟫
  let N : Finset (Fin n) := Finset.univ.filter fun i => ⟪X i,u⟫ < 0
  let Z : Finset (Fin n) := Finset.univ.filter fun i => ⟪X i,u⟫ = 0
  have hp (i : Fin n) : i ∈ P ↔ 0 < ⟪X i,u⟫ := by simp [P]
  have hn (i : Fin n) : i ∈ N ↔ ⟪X i,u⟫ < 0 := by simp [N]
  have hz (i : Fin n) : i ∈ Z ↔ ⟪X i,u⟫ = 0 := by simp [Z]
  have hi : P.image f = N := by
    ext i
    rw [Finset.mem_image, hn]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [mirrorLabel_height hm hf]
      linarith [(hp j).1 hj]
    · intro h
      refine ⟨f i, (hp _).2 ?_, hInv i⟩
      rw [mirrorLabel_height hm hf]
      linarith
  have hc : N.card = P.card := by
    rw [← hi, Finset.card_image_of_injective _ hInv.injective]
  have hpN : Disjoint P N := Finset.disjoint_left.mpr (by
    intro i a b
    linarith [(hp i).1 a, (hn i).1 b])
  have hpZ : Disjoint (P ∪ N) Z := Finset.disjoint_left.mpr (by
    intro i a b
    have b' := (hz i).1 b
    rcases Finset.mem_union.mp a with p | q
    · linarith [(hp i).1 p]
    · linarith [(hn i).1 q])
  have hall : P ∪ N ∪ Z = Finset.univ := by
    ext i
    simp only [Finset.mem_union,hp,hn,hz,Finset.mem_univ,iff_true]
    rcases lt_trichotomy ⟪X i,u⟫ 0 with l | eq | g
    · exact Or.inl (Or.inr l)
    · exact Or.inr eq
    · exact Or.inl (Or.inl g)
  have cf : (fixed X u).ncard = Z.card := by
    rw [mirror_fixed_ncard_eq_height hx hm, ← Set.ncard_coe_finset Z]
    congr 1
    ext i
    exact (hz i).symm
  rw [cf]
  change 2 * P.card + Z.card = n
  calc
    2 * P.card + Z.card = (P.card + N.card) + Z.card := by omega
    _ = (P ∪ N ∪ Z).card := by rw [Finset.card_union_of_disjoint hpZ, Finset.card_union_of_disjoint hpN]
    _ = n := by rw [hall, Finset.card_univ, Fintype.card_fin]

theorem mirror_even_fixed_of_no_zero {X : Points 8} {u : E}
    (h411 : M411) (hx : Realizable X) (hm : Mirror X u)
    (hno : (fixed X u).ncard ≠ 0) :
    (fixed X u).ncard = 2 ∨ (fixed X u).ncard = 4 := by
  have hc : Configuration X := by
    obtain ⟨V,_,hV⟩ := hx
    exact hV.1
  have hb := ((h411 8 (Or.inr rfl) X hx).2.2.2 u hm.1).2 rfl
  have hz : (fixed X u).ncard ≤ 5 := by
    rw [mirror_fixed_ncard_eq_height hc hm]
    exact hb
  have hn := mirror_card_split hc hm
  omega

theorem mirror_four_pairs {X : Points 8} {u : E}
    (hx : Configuration X) (hm : Mirror X u) (hzero : (fixed X u).ncard = 0) :
    ∃ e : Fin 4 × Bool ≃ Fin 8,
      (∀ i, 0 < ⟪X (e (i,false)),u⟫) ∧
      ∀ i, X (e (i,true)) = reflection u (X (e (i,false))) := by
  classical
  let P : Finset (Fin 8) := Finset.univ.filter fun i => 0 < ⟪X i,u⟫
  have hp (i : Fin 8) : i ∈ P ↔ 0 < ⟪X i,u⟫ := by simp [P]
  have hpos : P.card = 4 := by
    have h := mirror_card_split hx hm
    change 2 * P.card + (fixed X u).ncard = 8 at h
    omega
  let a : Fin 4 ≃ ↥P := (Finset.equivFinOfCardEq hpos).symm
  have ha (i : Fin 4) : 0 < ⟪X ((a i).val),u⟫ := (hp _).1 (a i).property
  obtain ⟨f, hInv, hf⟩ := mirrorLabelInvolution hx hm
  have hn (i : Fin 4) : ⟪X (f (a i).val),u⟫ < 0 := by
    rw [mirrorLabel_height hm hf]
    linarith [ha i]
  let g : Fin 4 × Bool → Fin 8 := fun (i,b) => if b then f (a i).val else (a i).val
  have hgi : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    cases b <;> cases c
    · change (a i).val = (a j).val at he
      have h : i = j := a.injective (Subtype.ext he)
      subst j
      rfl
    · change (a i).val = f (a j).val at he
      exfalso
      have z := hn j
      rw [← he] at z
      linarith [ha i]
    · change f (a i).val = (a j).val at he
      exfalso
      have z := hn i
      rw [he] at z
      linarith [ha j]
    · change f (a i).val = f (a j).val at he
      have h : i = j := a.injective (Subtype.ext (hInv.injective he))
      subst j
      rfl
  have hgs : Function.Surjective g := by
    intro i
    by_cases hp0 : 0 < ⟪X i,u⟫
    · let I : ↥P := ⟨i,(hp i).2 hp0⟩
      obtain ⟨k,hk⟩ := a.surjective I
      refine ⟨(k,false), ?_⟩
      change (a k).val = i
      exact congrArg Subtype.val hk
    · have hz : ⟪X i,u⟫ ≠ 0 := by
        intro hi
        have h : {j | ⟪X j,u⟫ = 0}.ncard = 0 :=
          (mirror_fixed_ncard_eq_height hx hm).symm.trans hzero
        exact (Set.ncard_ne_zero_of_mem (show i ∈ {j | ⟪X j,u⟫ = 0} from hi)) h
      have hp1 : 0 < ⟪X (f i),u⟫ := by
        rw [mirrorLabel_height hm hf]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp0) hz)
      let I : ↥P := ⟨f i,(hp _).2 hp1⟩
      obtain ⟨k,hk⟩ := a.surjective I
      refine ⟨(k,true), ?_⟩
      change f (a k).val = i
      have hh : (a k).val = f i := congrArg Subtype.val hk
      rw [hh, hInv i]
  let e : Fin 4 × Bool ≃ Fin 8 := Equiv.ofBijective g ⟨hgi,hgs⟩
  refine ⟨e, ?_, ?_⟩
  · intro i
    exact ha i
  · intro i
    exact hf (a i).val

theorem not_realizable_of_shift_compare_four {n : ℕ} {X Y : Points n}
    (h402 : M402) (hX : Configuration X) (hY : Configuration Y)
    (h : ∀ k : ℕ, 0 < k → shiftSum Y k ≤ shiftSum X k)
    (h4 : shiftSum Y 4 < shiftSum X 4) : ¬Realizable X := by
  have ht : Tangent X (0 : Points n) := by
    intro i
    simp
  have he (k : ℕ) :
      combinedTest X (0 : Points n) (fun _ : Fin 1 => Y) (fun _ => 1) k =
        (shiftSum X (k+1) - shiftSum Y (k+1)) / ((k : ℝ)+1) := by
    simp [combinedTest,edgePowerD,edgeD,Fin.sum_univ_one]
  refine h402 n 1 X 0 (fun _ => Y) (fun _ => 1) hX ht (fun _ => ⟨hY,by norm_num⟩)
    (fun k => ?_) ⟨3,?_⟩
  · rw [he k]
    exact div_nonneg (sub_nonneg.mpr (h (k+1) (Nat.succ_pos k))) (by positivity)
  · rw [he 3]
    exact div_pos (sub_pos.mpr h4) (by positivity)

end Sphere.Proofs.M440Work
