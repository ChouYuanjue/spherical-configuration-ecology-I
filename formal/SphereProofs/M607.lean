import SphereTasks.Part1A
import SphereTasks.Part2
import SphereTasks.Part6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace
open MeasureTheory

namespace M607
open Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

private abbrev N := xyz 0 0 1
private abbrev E₁ := xyz 1 0 0
private abbrev E₂ := xyz 0 1 0
private def θ : ℝ := 2*π/5
private def circle (a : ℝ) := xyz (cos a) (sin a) 0
private def P (i : Fin 5) := circle (i.val*θ)
private abbrev T := Set.range bipyramid

private theorem coord (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

private theorem P_zero : P 0 = E₁ := by simp [P,circle,E₁]
private theorem away (j : Fin 5) : P j ≠ N ∧ P j ≠ -N := by
  constructor <;> intro h <;> have he := congrArg (fun x : E => x 2) h <;>
    norm_num [N,P,circle,xyz] at he
private theorem poles : N ≠ -N := by
  intro h
  have he := congrArg (fun x : E => x 2) h
  norm_num [N,xyz] at he
private theorem image (x : E) :
    x ∈ T ↔ x = N ∨ x = -N ∨ ∃ j : Fin 5,x = P j := by
  have hneg : xyz 0 0 (-1) = -N := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz,N]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h0 : i.val = 0
    · left; simp [bipyramid,h0,N]
    by_cases h1 : i.val = 1
    · exact Or.inr (Or.inl (by simp [bipyramid,h1,hneg]))
    exact Or.inr (Or.inr ⟨⟨i.val-2,by omega⟩,by
      simp [bipyramid,h0,h1,P,circle,polar,θ]⟩)
  · rintro (rfl|rfl|⟨j,rfl⟩)
    · exact ⟨0,by simp [bipyramid,N]⟩
    · exact ⟨1,by simp [bipyramid,hneg]⟩
    · exact ⟨⟨j.val+2,by omega⟩,by
        simp [bipyramid,show j.val+2 ≠ 1 by omega,P,circle,polar,θ]⟩

private theorem period (n : ℤ) : circle ((n:ℝ)*θ) ∈ Set.range P := by
  let j : Fin 5 := ⟨(n%5).toNat,by omega⟩
  have he : n = (j.val : ℤ) + (n/5)*5 := by
    unfold j
    dsimp
    omega
  have hf : (n:ℝ) = (j.val : ℝ) + ((n/5 : ℤ):ℝ)*5 := by exact_mod_cast he
  have hθ : (n:ℝ)*θ = j.val*θ + ((n/5 : ℤ):ℝ)*(2*π) := by
    unfold θ
    linear_combination (2*π/5)*hf
  exact ⟨j,by rw [hθ]; simp [P,circle,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]⟩

private theorem turn_circle (j : Fin 5) (s h : ℝ) (hs : Sign s) (i : Fin 5) :
    turn (j.val*θ) s h (P i) ∈ Set.range P := by
  rcases hs with rfl|rfl
  · have he : turn (j.val*θ) 1 h (P i) = circle (((j.val:ℤ)+i.val : ℤ)*θ) := by
      simp [P,circle,turn,xyz,add_mul,cos_add,sin_add]
    rw [he]; exact period _
  · have he : turn (j.val*θ) (-1) h (P i) = circle (((j.val:ℤ)-i.val : ℤ)*θ) := by
      simp [P,circle,turn,xyz,sub_mul,cos_sub,sin_sub];ring
    rw [he]; exact period _

private theorem adjacent {i j : Fin 5} (hij : i < j) :
    ⟪P i,P j⟫ = cos θ ∨ ⟪P i,P j⟫ = cos (2*θ) := by
  let n := j.val-i.val
  have hn : 1 ≤ n := by unfold n;omega
  have hm : n ≤ 4 := by unfold n;omega
  have he : ⟪P i,P j⟫ = cos (n*θ) := by
    rw [real_inner_comm,coord]
    simp only [n,Nat.cast_sub (show i.val ≤ j.val by omega),sub_mul,cos_sub,P,circle,xyz]
    simp
  rw [he]
  interval_cases n
  · left; norm_num
  · right; norm_num
  · right
    rw [show ((3:ℕ):ℝ)*θ = 2*π - 2*θ by unfold θ;push_cast;ring,cos_two_pi_sub]
  · left
    rw [show ((4:ℕ):ℝ)*θ = 2*π - θ by unfold θ;push_cast;ring,cos_two_pi_sub]

private theorem distinct {i j : Fin 5} (hij : i ≠ j) :
    ⟪P i,P j⟫ = cos θ ∨ ⟪P i,P j⟫ = cos (2*θ) := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact adjacent h
  · rw [real_inner_comm]; exact adjacent h

private theorem no_opposite (j k : Fin 5) : P k ≠ -P j := by
  have h : -1 < ⟪P k,P j⟫ := by
    by_cases he : k = j
    · subst k
      rw [coord]
      simp [P,circle,xyz,← sq]
    have h1 : -1 < cos (2*θ) := by
      rw [← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi (by unfold θ; positivity) le_rfl
        (by unfold θ;linarith [pi_pos])
    have h2 : cos (2*θ) < cos θ := cos_lt_cos_of_nonneg_of_le_pi
      (by unfold θ;positivity) (by unfold θ;linarith [pi_pos]) (by unfold θ;linarith [pi_pos])
    rcases distinct he with e|e <;> linarith
  intro he
  rw [he,inner_neg_left,coord] at h
  simp [P,circle,xyz,← sq] at h

private def orth (a s h : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s h
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring

private theorem turn_isometry (a s h : ℝ) (hs : Sign s) (hh : Sign h) :
    ∃ Q : O, (Q : E → E) = turn a s h := by
  have hn (x : E) : ‖orth a s h x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [orth,turn,xyz,Fin.sum_univ_three]
    rcases hs with rfl|rfl <;> rcases hh with rfl|rfl <;>
      linear_combination (x 0^2+x 1^2)*cos_sq_add_sin_sq a
  let R : E →ₗᵢ[ℝ] E := ⟨orth a s h,hn⟩
  exact ⟨R.toLinearIsometryEquiv rfl,rfl⟩

private theorem turn_pole (a s h : ℝ) : turn a s h N = h • N := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn,N,xyz]

private theorem dsub : D5h ⊆ FullGroup bipyramid := by
  rintro _ ⟨j,s,h,hs,hh,rfl⟩
  obtain ⟨Q,hQ⟩ := turn_isometry (j.val*θ) s h hs hh
  refine ⟨⟨Q,hQ⟩,?_⟩
  change Preserves bipyramid (turn (j.val*θ) s h)
  rw [← hQ]
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_image_of_injective _ Q.injective])
  rintro _ ⟨y,hy,rfl⟩
  rw [image]
  rcases (image y).mp hy with rfl|rfl|⟨i,rfl⟩
  · rw [hQ,turn_pole]
    rcases hh with rfl|rfl <;> simp
  · rw [map_neg,hQ,turn_pole]
    rcases hh with rfl|rfl <;> simp
  · right;right
    rw [hQ]
    obtain ⟨k,hk⟩ := turn_circle j s h hs i
    exact ⟨k,hk.symm⟩

private theorem antipodal {x : E} (hx : x ∈ T) (hn : -x ∈ T) :
    x = N ∨ x = -N := by
  rcases (image x).mp hx with h|h|⟨j,rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  rcases (image _).mp hn with h|h|⟨k,h⟩
  · exact Or.inr (by rw [← h,neg_neg])
  · exact Or.inl (neg_inj.mp h)
  · exact (no_opposite j k h.symm).elim

private theorem orient {y : E} {a : ℝ} (hy : ‖y‖ = 1)
    (hz : ⟪y,N⟫ = 0) (ho : ⟪y,circle a⟫ = 0) :
    ∃ s : ℝ, Sign s ∧ y = xyz (-(sin a*s)) (cos a*s) 0 := by
  rw [coord] at hz ho
  simp [N,circle,xyz] at hz ho
  have hn := EuclideanSpace.norm_sq_eq y
  rw [hy] at hn
  simp [Fin.sum_univ_three,hz] at hn
  let s := cos a * y 1 - sin a * y 0
  have hs : s^2 = 1 := by
    have h : (y 0^2+y 1^2)*(cos a^2+sin a^2) = 1 := by
      rw [cos_sq_add_sin_sq]
      linarith
    unfold s
    linear_combination h - (y 0 * cos a + y 1 * sin a)*ho
  refine ⟨s,?_,?_⟩
  · exact (sq_eq_one_iff.mp hs)
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz,s]
    · linear_combination cos a * ho - y 0 * cos_sq_add_sin_sq a
    · linear_combination sin a * ho - y 1 * cos_sq_add_sin_sq a
    · exact hz

private theorem full : FullGroup bipyramid = D5h := by
  refine Set.Subset.antisymm ?_ dsub
  rintro _ ⟨⟨Q,rfl⟩,hQ⟩
  have hmem {x : E} (hx : x ∈ T) : Q x ∈ T := by
    change Q '' T = T at hQ
    exact hQ ▸ Set.mem_image_of_mem Q hx
  have hn : Q N = N ∨ Q N = -N := by
    apply antipodal (hmem ((image _).mpr (Or.inl rfl)))
    rw [← map_neg]
    exact hmem ((image _).mpr (Or.inr (Or.inl rfl)))
  obtain ⟨h,hh,hz⟩ : ∃ h : ℝ, Sign h ∧ Q N = h • N := by
    rcases hn with e|e
    · exact ⟨1,Or.inl rfl,by rw [one_smul,e]⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_smul,e]⟩
  have orthN (x : E) (hx : ⟪x,N⟫ = 0) : ⟪Q x,N⟫ = 0 := by
    have he := (Q.inner_map_map x N).trans hx
    rw [hz,real_inner_smul_right] at he
    rcases hh with rfl|rfl <;> simpa using he
  have he : Q E₁ ∈ T := hmem ((image _).mpr (Or.inr (Or.inr ⟨0,P_zero.symm⟩)))
  obtain ⟨j,hj⟩ : ∃ j, Q E₁ = P j := by
    have hx := orthN E₁ (by simp [coord,N,E₁,xyz])
    rcases (image _).mp he with e|e|e
    · rw [e,coord] at hx; simp [N,xyz] at hx
    · rw [e,coord] at hx; simp [N,xyz] at hx
    · exact e
  have he2 : ‖Q E₂‖ = 1 := by
    rw [Q.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,E₂,xyz]
  have he12 : ⟪Q E₂,P j⟫ = 0 := by
    rw [← hj,Q.inner_map_map]
    simp [coord,E₁,E₂,xyz]
  obtain ⟨s,hs,hs2⟩ := orient he2 (orthN E₂ (by simp [coord,E₂,N,xyz])) he12
  refine ⟨j,s,h,hs,hh,?_⟩
  funext x
  have rep : x = x 0 • E₁ + x 1 • E₂ + x 2 • N := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz,E₁,E₂,N]
  conv_lhs => rw [rep,map_add,map_add,map_smul,map_smul,map_smul,hj,hs2,hz]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [P,circle,turn,xyz,θ,N] <;> ring

private theorem p_inj (hx : Configuration bipyramid) : Function.Injective P := by
  let f := fun i : Fin 5 => (⟨i.val+2,by omega⟩ : Fin 7)
  have he (i) : bipyramid (f i) = P i := by
    simp [bipyramid,f,show i.val+2 ≠ 1 by omega,P,circle,polar,θ]
  intro i j hij
  have h := hx.1 ((he i).trans (hij.trans (he j).symm))
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private theorem poles_orbit : orbit D5h N = {N,-N} := by
  ext y
  constructor
  · rintro ⟨_,⟨j,s,h,hs,hh,rfl⟩,rfl⟩
    rw [turn_pole]
    rcases hh with rfl|rfl <;> simp
  · rintro (rfl|hy)
    · exact ⟨_,⟨0,1,1,Or.inl rfl,Or.inl rfl,rfl⟩,by rw [turn_pole,one_smul]⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨_,⟨0,1,-1,Or.inl rfl,Or.inr rfl,rfl⟩,by rw [turn_pole,neg_one_smul,hy]⟩

private theorem ring_orbit : orbit D5h E₁ = Set.range P := by
  ext y
  constructor
  · rintro ⟨_,⟨j,s,h,hs,hh,rfl⟩,rfl⟩
    rw [← P_zero]
    exact turn_circle j s h hs _
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,1,1,Or.inl rfl,Or.inl rfl,rfl⟩,
      by simp [E₁,turn,xyz,P,circle,θ]⟩

private theorem type (hx : Configuration bipyramid) : HasType bipyramid D5h [2,5] := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E,full⟩,?_⟩
  rw [full]
  refine ⟨![N,E₁],?_,?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · refine ⟨(image _).mpr (Or.inl rfl),?_⟩
      change (orbit D5h N).ncard = 2
      rw [poles_orbit]; exact Set.ncard_pair poles
    · refine ⟨(image _).mpr (Or.inr (Or.inr ⟨0,P_zero.symm⟩)),?_⟩
      change (orbit D5h E₁).ncard = 5
      rw [ring_orbit,Set.ncard_range_of_injective (p_inj hx),Nat.card_fin]
  · intro x h
    change ∃! i : Fin 2, x ∈ orbit D5h (![N,E₁] i)
    rcases (image x).mp h with rfl|rfl|⟨j,rfl⟩
    · refine ⟨0,by simp [poles_orbit],?_⟩
      intro k hk
      fin_cases k
      · rfl
      · change N ∈ orbit D5h E₁ at hk
        rw [ring_orbit] at hk
        obtain ⟨j,hj⟩ := hk
        exact ((away j).1 hj).elim
    · refine ⟨0,by simp [poles_orbit],?_⟩
      intro k hk
      fin_cases k
      · rfl
      · change -N ∈ orbit D5h E₁ at hk
        rw [ring_orbit] at hk
        obtain ⟨j,hj⟩ := hk
        exact ((away j).2 hj).elim
    · refine ⟨1,by simp [ring_orbit],?_⟩
      intro k hk
      fin_cases k
      · change P j ∈ orbit D5h N at hk
        simp [poles_orbit,(away j).1,(away j).2] at hk
      · rfl

private def S : Set ℝ := {-1,0,cos θ,cos (2*θ)}

private theorem contrib {x y : E} (hx : x ∈ T) (hy : y ∈ T) (h : x ≠ y) :
    ⟪x,y⟫ ∈ S := by
  rcases (image _).mp hx with rfl|rfl|⟨l,rfl⟩ <;>
    rcases (image _).mp hy with rfl|rfl|⟨k,rfl⟩
  · exact (h rfl).elim
  · rw [coord]; simp [S,xyz,N]
  · simp [S,coord,xyz,N,P,circle]
  · rw [coord]; simp [S,xyz,N]
  · exact (h rfl).elim
  · simp [S,coord,xyz,N,P,circle]
  · simp [S,coord,xyz,N,P,circle]
  · simp [S,coord,xyz,N,P,circle]
  · have hlk : l ≠ k := fun e => h (congrArg P e)
    rcases distinct hlk with e|e <;> simp [S,e]

private theorem count (hx : Configuration bipyramid) :
    (InnerValues bipyramid).ncard ≤ 4 := by
  have ha : S.ncard ≤ 4 := by
    unfold S
    have h := Set.ncard_insert_le (0:ℝ) {cos θ,cos (2*θ)}
    have h' := Set.ncard_insert_le (cos θ) {cos (2*θ)}
    rw [Set.ncard_singleton] at h'
    exact (Set.ncard_insert_le (-1:ℝ) _).trans (Nat.succ_le_succ (h.trans (Nat.succ_le_succ h')))
  have he : InnerValues bipyramid ⊆ S := by
    rintro _ ⟨i,j,hij,rfl⟩
    exact contrib (Set.mem_range_self i) (Set.mem_range_self j) (hx.1.ne hij.ne)
  exact (Set.ncard_le_ncard he (by simp [S])).trans ha

private def potential (d : ℝ) := 2 * d⁻¹
private def term (k : ℕ) (d : ℝ) :=
  ((-1:ℝ)^k * (k.factorial:ℝ) * 2) * d^(-(k:ℤ)-1)
private theorem power (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term k) (term (k+1) x) x := by
  have h := (hasDerivAt_zpow (-(k:ℤ)-1) x (Or.inl hx.ne')).const_mul
    ((-1:ℝ)^k * (k.factorial:ℝ) * 2)
  change HasDerivAt (term k) _ x at h
  rw [show -(k:ℤ)-1-1 = -((k+1:ℕ):ℤ)-1 by omega] at h
  convert h using 1
  unfold term
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  ring

private theorem it (k : ℕ) (d : ℝ) (hd : 0 < d) :
    iteratedDeriv k potential d = term k d := by
  induction k generalizing d with
  | zero => simp [potential,term]
  | succ k ih =>
    have he : iteratedDeriv k potential =ᶠ[𝓝 d] term k :=
      (lt_mem_nhds hd).mono fun x hx => ih x hx
    rw [iteratedDeriv_succ,he.deriv_eq,(power k hd).deriv]

private theorem spectrum : Spectrum invOne := by
  refine ⟨potential,⟨⟨1,2,by norm_num,by norm_num,by norm_num [potential]⟩,?_⟩,0,?_⟩
  · intro k d hd
    have he : iteratedDeriv k potential =ᶠ[𝓝 d] term k :=
      (lt_mem_nhds hd).mono fun x hx => it k x hx
    refine ⟨((power k hd).congr_of_eventuallyEq he).differentiableAt,?_⟩
    rw [it k d hd,term,← mul_assoc,← mul_assoc,← mul_assoc,← pow_two]
    positivity
  · intro t ht
    unfold invOne potential
    rw [show 2-2*t = 2*(1-t) by ring,mul_inv_rev]
    ring

private theorem energy_two (X : Points 7) :
    Energy (dot invOne) X = 2*Energy (dot rieszTwo) X := by
  unfold Energy
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold dot invOne rieszTwo
  rw [show 2-2*⟪X i,X j⟫ = 2*(1-⟪X i,X j⟫) by ring,one_div,one_div,mul_inv_rev]
  ring

end

end M607

theorem verifiedM607 (hM106 : M106) (hM606 : M606) (hM211 : M211) : M607 := by
  have hx := hM606.2.1.1
  have real (X : Points 7) (hX : Configuration X) (h : shape X = shape bipyramid) :
      Realizable X := by
    apply (hM211.2 7 X).mpr
    refine ⟨invOne,M607.spectrum,hX,?_⟩
    intro Y hY
    rw [M607.energy_two,M607.energy_two,(hM606.1 X hX).2.mpr h]
    exact mul_le_mul_of_nonneg_left (hM606.1 Y hY).1 (by norm_num)
  have reduce := hM211.1 7 (Or.inl rfl)
  obtain ⟨k,hk,hm⟩ := (reduce bipyramid).mp (real _ hx rfl)
  refine ⟨⟨k,hk.trans (M607.count hx),hm⟩,?_⟩
  let T := Shapes (fun X : Points 7 => HasType X D5h [2,5])
  have hT : shape bipyramid ∈ T := ⟨bipyramid,hx,M607.type hx,rfl⟩
  obtain ⟨U,hu,he⟩ := hM106.2.2 _ hT
  refine ⟨U,hu,?_,?_,?_⟩
  · rw [he]
    exact Set.singleton_nonempty _
  · rw [he]
    simp
  · intro X hX ht _
    obtain ⟨k,_,hf⟩ := (reduce X).mp (real X hX (hM106.1 X hX ht))
    exact ⟨k,hf⟩

end Sphere.Proofs
