import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M346Proof

open Real

private lemma ip (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

noncomputable def pt (h t : ℝ) :=
  xyz (√(2/3)*cos t) (√(2/3)*sin t) (h / √3)

noncomputable def layer (h a : ℝ) : Set E :=
  Set.range fun j : Fin 4 => pt h (j.val*(π/2)+a)

private lemma turn (a s : ℝ) (hs : Sign s) :
    ∃ R : O, ∀ h t, R (pt h t) = pt h (s*(t-a)) := by
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x => xyz (x 0*cos a+x 1*sin a) (s*(x 1*cos a-x 0*sin a)) (x 2)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [xyz] <;> ring
      map_smul' := by
        intro k x
        ext i
        fin_cases i <;> simp [xyz] <;> ring }
  have iso (x y) : ⟪T x,T y⟫ = ⟪x,y⟫ := by
    rw [ip, ip x y]
    simp [T,xyz]
    rcases hs with rfl | rfl <;>
      linear_combination (x 0*y 0+x 1*y 1)*sin_sq_add_cos_sq a
  refine ⟨(T.isometryOfInner iso).toLinearIsometryEquiv rfl, ?_⟩
  intro h t
  change T (pt h t) = _
  ext i
  rcases hs with rfl | rfl <;> fin_cases i <;>
    simp [T,pt,xyz,cos_sub,sin_sub] <;> ring

private lemma full (h t : ℝ) : pt h (t + 2*π) = pt h t := by
  simp [pt]

private lemma periodic (h : ℝ) : Function.Periodic (layer h) (π/2) := by
  intro t
  have step (j : Fin 4) :
      pt h (j.val*(π/2)+(t+π/2)) = pt h ((j+1).val*(π/2)+t) := by
    fin_cases j <;> norm_num
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · rw [show (3:ℝ)*(π/2)+(t+π/2) = t+2*π by ring,full]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,(step i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i-1,by simpa only [sub_add_cancel] using step (i-1)⟩

private lemma turn_layer {s a : ℝ} {R : O} (hs : Sign s)
    (hr : ∀ h t, R (pt h t) = pt h (s*(t-a))) (h b : ℝ) :
    R '' layer h b = layer h (s*(b-a)) := by
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4,
      R (pt h (j.val*(π/2)+b)) = pt h ((σ j).val*(π/2)+s*(b-a)) := by
    rcases hs with rfl | rfl
    · refine ⟨Equiv.refl _,fun j => ?_⟩
      rw [hr, Equiv.refl_apply]
      congr 1
      ring
    · refine ⟨Equiv.neg _,fun j => ?_⟩
      rw [hr]
      change _ = pt h ((-j).val*(π/2)+ -1*(b-a))
      by_cases hj : j = 0
      · simp [hj]
      · rw [← full h (-1*(j.val*(π/2)+b-a))]
        congr 1
        have sum : (j.val:ℝ) + (-j).val = 4 := by
          have h₀ : j.val + (-j).val = 4 := by revert hj; fin_cases j <;> decide
          exact_mod_cast h₀
        linear_combination -(π/2)*sum
  ext x
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨σ j,(hσ j).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact ⟨_,⟨j,rfl⟩,hσ j⟩


private lemma recover {Y : Points 4} {h : ℝ} (sh : Sign h)
    (norm : ∀ i, ‖Y i‖ = 1)
    (height : ∀ i, Y i 2 = h / √3)
    (bound : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 1/3) :
    ∃ t : ℝ, Set.range Y = layer h t := by
  let u := fun i => (⟨Y i 0,Y i 1⟩ : ℂ)
  let θ := fun i => (u i).arg
  have hs : (h/√3)^2 = 1/3 := by
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rcases sh with rfl | rfl <;> norm_num
  have eq (i) : Y i = pt h (θ i) := by
    have e : ⟪Y i,Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm i,one_pow]
    rw [ip,height] at e
    have sq : ‖u i‖^2 = 2/3 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change Y i 0*Y i 0 + Y i 1*Y i 1 = _
      linarith
    have rad : √(2/3) = ‖u i‖ := by rw [← sq, Real.sqrt_sq (norm_nonneg _)]
    have nz : 0 < ‖u i‖ := by rw [← rad]; positivity
    unfold pt θ
    rw [rad, Complex.cos_arg (norm_pos_iff.mp nz), Complex.sin_arg,
      mul_div_cancel₀ _ nz.ne',mul_div_cancel₀ _ nz.ne']
    ext k
    fin_cases k
    · rfl
    · rfl
    · exact height i
  let σ := Tuple.sort θ
  let a := θ ∘ σ
  have sep (i j : Fin 4) (ne : i ≠ j) : cos (a j - a i) ≤ 0 := by
    have b := bound (σ i) (σ j) (σ.injective.ne ne)
    rw [eq, eq (σ j),ip] at b
    change √(2/3)*cos (a i)*(√(2/3)*cos (a j)) +
      √(2/3)*sin (a i)*(√(2/3)*sin (a j)) + h/√3*(h/√3) ≤ 1/3 at b
    have d : √(2/3)*cos (a i)*(√(2/3)*cos (a j)) +
        √(2/3)*sin (a i)*(√(2/3)*sin (a j)) = (2/3)*cos (a j-a i) := by
      rw [cos_sub]
      linear_combination (cos (a i)*cos (a j)+sin (a i)*sin (a j))*
        sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
    linarith
  have lower {x : ℝ} (hx : 0 ≤ x) (hc : cos x ≤ 0) : π/2 ≤ x := by
    by_contra! ht
    exact hc.not_gt (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht⟩)
  have gap (i j : Fin 4) (ij : i < j) : π/2 ≤ a j-a i :=
    lower (sub_nonneg.mpr (Tuple.monotone_sort θ ij.le)) (sep i j ij.ne)
  have g1 := gap 0 1 (by decide)
  have g2 := gap 1 2 (by decide)
  have g3 := gap 2 3 (by decide)
  have g4 : π/2 ≤ (a 0-a 3)+2*π := by
    apply lower
    · have l : -π < a 0 := Complex.neg_pi_lt_arg _
      have r : a 3 ≤ π := Complex.arg_le_pi _
      linarith
    · rw [cos_add_two_pi]
      exact sep 3 0 (by decide)
  have all (j : Fin 4) : Y (σ j) = pt h (j.val*(π/2)+a 0) := by
    rw [eq]
    change pt h (a j) = _
    congr 1
    fin_cases j <;> norm_num <;> linarith
  refine ⟨a 0,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact ⟨j,(all j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨σ j,all j⟩

end M346Proof

open Real M346Proof

theorem verifiedM346 (hM336 : M336) (hM338 : M338) (hM307 : M307) : M346 := by
  intro X hX height
  obtain ⟨Y,Z,layers,_⟩ := hM336 X 1 hX height
  obtain ⟨⟨σ,hy,hz⟩,unit,op⟩ := layers.2.2.1
  have sum := (hM338 X Y Z 1 layers).1
  have nonneg (W : Points 4) : 0 ≤ betaSum W :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have cy : betaSum Y = 0 := by linarith [nonneg Y,nonneg Z]
  have cz : betaSum Z = 0 := by linarith [nonneg Y,nonneg Z]
  let e := center4 Y
  let north := xyz 0 0 1
  have ne : ‖e‖ = ‖north‖ := by
    have northUnit : ‖north‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,ip]
      change (0:ℝ)*0+0*0+1*1 = 1
      norm_num
    change ‖e‖^2 = 1 at unit
    nlinarith [norm_nonneg e,norm_nonneg north]
  let Q : O := (Submodule.span ℝ ({e-north} : Set E))ᗮ.reflection
  have qe : Q e = north := Submodule.reflection_sub ne
  let T : Points 8 := fun i => Q (X i)
  have layerOf (W : Points 4) (J : Fin 4 → Fin 8) (inj : Function.Injective J)
      (hw : ∀ i, W i = √3 • X (J i)) (zero : betaSum W = 0)
      {s : ℝ} (hs : Sign s) (hc : center4 W = s • e) :
      ∃ t, Set.range (T ∘ J) = layer s t := by
    have proj (i) : ⟪W i,center4 W⟫ = 1 := by
      have d := (hM307 W (√3) (by
        intro i
        rw [hw, norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
          hX.1.1.2,mul_one])).1 i
      have bz (a) : ⟪axis4 W a,center4 W⟫ = 0 := by
        have small : beta4 W a ^ 2 ≤ betaSum W :=
          Finset.single_le_sum (fun i _ => sq_nonneg (beta4 W i)) (Finset.mem_univ _)
        rw [real_inner_comm]
        change beta4 W a = _
        nlinarith
      rw [d,inner_add_left,sum_inner]
      simp only [real_inner_smul_left,bz,mul_zero,Finset.sum_const_zero,add_zero]
      rw [real_inner_self_eq_norm_sq,hc,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      change s^2 * ‖e‖^2 = 1
      rw [show ‖e‖^2 = 1 from unit]
      rcases hs with rfl | rfl <;> norm_num
    refine recover hs (fun i => (Q.norm_map _).trans (hX.1.1.2 _)) ?_ ?_
    · intro i
      have p := proj i
      rw [hw,hc,real_inner_smul_right,real_inner_smul_left] at p
      have z : (T ∘ J) i 2 = ⟪X (J i),e⟫ := by
        rw [← Q.inner_map_map,qe,ip]
        change Q (X (J i)) 2 = Q (X (J i)) 0*0 + Q (X (J i)) 1*0 + Q (X (J i)) 2*1
        ring
      rw [z,eq_div_iff (by positivity : √3 ≠ 0)]
      rcases hs with rfl | rfl <;> linarith
    · intro i j hij
      change ⟪Q (X (J i)),Q (X (J j))⟫ ≤ _
      rw [Q.inner_map_map]
      rcases lt_or_gt_of_ne (inj.ne hij) with lt | gt
      · exact hX.2 _ _ lt
      · rw [real_inner_comm]; exact hX.2 _ _ gt
  let A : Fin 4 → Fin 8 := σ ∘ Fin.castAdd 4
  let B : Fin 4 → Fin 8 := σ ∘ Fin.natAdd 4
  obtain ⟨u,tu⟩ := layerOf Y A (σ.injective.comp (Fin.castAdd_injective 4 4))
    hy cy (Or.inl rfl : Sign 1) (by rw [one_smul])
  obtain ⟨v,tv⟩ := layerOf Z B (σ.injective.comp (Fin.natAdd_injective 4 4))
    hz cz (Or.inr rfl : Sign (-1)) (by rw [neg_one_smul];exact op)
  have union : Set.range T = layer 1 u ∪ layer (-1) v := by
    rw [← tu,← tv]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact Fin.addCases (m := 4) (n := 4)
        (motive := fun j => T (σ j) ∈ Set.range (T ∘ A) ∪ Set.range (T ∘ B))
        (fun k => Or.inl ⟨k,rfl⟩) (fun k => Or.inr ⟨k,rfl⟩) j
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨A i,rfl⟩
      · exact ⟨B i,rfl⟩
  have hp : 0 < π/2 := by positivity
  let δ := toIcoMod hp (-(π/4)) (v-u)
  have bounds : δ ∈ Set.Ico (-(π/4)) (-(π/4)+π/2) := toIcoMod_mem_Ico _ _ _
  obtain ⟨k,ek⟩ := ((toIcoMod_eq_iff hp).mp (show toIcoMod hp (-(π/4)) (v-u) = δ from rfl)).2
  have alt : layer (-1) v = layer (-1) (δ+u) := by
    rw [show v = δ+u+k • (π/2) from by linarith, (periodic (-1)).zsmul k]
  obtain ⟨s,hs,hδ⟩ : ∃ s : ℝ, Sign s ∧ s*δ = |δ| := by
    rcases le_total 0 δ with h | h
    · exact ⟨1,Or.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul,abs_of_nonpos h]⟩
  obtain ⟨R,hr⟩ := M346Proof.turn u s hs
  refine ⟨Q.trans R,|δ|,abs_nonneg _,abs_le.mpr ⟨bounds.1,by linarith [bounds.2]⟩,?_⟩
  change Set.range (R ∘ T) = _
  rw [Set.range_comp,union,alt,Set.image_union,turn_layer hs hr,turn_layer hs hr,
    sub_self,mul_zero,add_sub_cancel_right,hδ]
  ext x
  constructor
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨j,1,Or.inl rfl,by simp [pt]⟩
    · exact ⟨j,-1,Or.inr rfl,by norm_num [pt]⟩
  · rintro ⟨j,t,st,rfl⟩
    rcases st with rfl | rfl
    · left; exact ⟨j,by simp [pt]⟩
    · right; exact ⟨j,by norm_num [pt]⟩

end Sphere.Proofs
