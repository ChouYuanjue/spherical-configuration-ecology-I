import SphereWork.M629.Involutions

noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma mapped_config {n : ℕ} (Q : O) {X : Points n} (hX : Configuration X) :
    Configuration (Q ∘ X) :=
  ⟨Q.injective.comp hX.1,fun i => by simpa using hX.2 i⟩

lemma mapped_inner (Q : O) (x y : E) : ⟪Q x,Q y⟫ = ⟪x,y⟫ :=
  LinearIsometry.inner_map_map Q.toLinearIsometry x y

lemma mapped_cap {n : ℕ} (Q : O) {X : Points n} {c : ℝ} (h : MaxLt X c) :
    MaxLt (Q ∘ X) c := by
  intro i j hi
  simpa only [Function.comp_apply,mapped_inner] using h i j hi

lemma mapped_energy {n : ℕ} (Q : O) (X : Points n) (g : ℝ → ℝ) :
    Energy (dot g) (Q ∘ X) = Energy (dot g) X := by
  simp only [Energy,dot,Function.comp_apply,mapped_inner]

lemma map_labels_conjugate {n : ℕ} (Q f : O) (X : Points n) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, f (X i) = X (σ i)) (i : Fin n) :
    (Q*f*Q⁻¹) ((Q ∘ X) i) = (Q ∘ X) (σ i) := by
  simp only [Function.comp_apply,conj_apply,h]

lemma sign_eq_one_of_odd (s : ℝ) (p : ℕ) (hs : Sign s) (hp : Odd p)
    (hpow : s^p=1) : s=1 := by
  rcases hs with hs | hs
  · exact hs
  · rw [hs,hp.neg_one_pow] at hpow
    norm_num at hpow

lemma no_five_latitude (D : Points 5) (hD : Configuration D) (hb : MaxLt D sevenCut)
    (t : ℝ) (ht : ∀ i, D i 2 = t) : False := by
  let r := Real.sqrt (1-t^2)
  have hs (i : Fin 5) : D i 0 ^ 2 + D i 1 ^ 2 = 1-t^2 := by
    have hi : ⟪D i,D i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hD.2,one_pow]
    rw [coord_inner,ht i] at hi
    nlinarith only [hi]
  have hn : 0 ≤ 1-t^2 := by rw [← hs 0]; positivity
  have hr2 : r^2 = 1-t^2 := Real.sq_sqrt hn
  have hr : 0 < r := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _) _
    intro hz
    change 0 = r at hz
    have hzero (i : Fin 5) : D i 0 = 0 ∧ D i 1 = 0 := by
      have hh := hs i
      rw [← hr2,← hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
      constructor <;> nlinarith [sq_nonneg (D i 0),sq_nonneg (D i 1)]
    have he : D 0 = D 1 := by
      ext i
      fin_cases i
      · exact (hzero 0).1.trans (hzero 1).1.symm
      · exact (hzero 0).2.trans (hzero 1).2.symm
      · exact (ht 0).trans (ht 1).symm
    exact (by decide : (0:Fin 5) ≠ 1) (hD.1 he)
  let P (i : Fin 5) : E := xyz (D i 0/r) (D i 1/r) 0
  have hxy (i : Fin 5) : D i 0 ^ 2 + D i 1 ^ 2 = r^2 := (hs i).trans hr2.symm
  have hP (i : Fin 5) : ‖P i‖ = 1 := by
    have hh : ‖P i‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,coord_inner]
      change D i 0/r*(D i 0/r)+D i 1/r*(D i 1/r)+0*0=1
      field_simp [hr.ne']
      nlinarith only [hxy i]
    nlinarith [norm_nonneg (P i)]
  have hrel (i j : Fin 5) : ⟪D i,D j⟫ = r^2*⟪P i,P j⟫+t^2 := by
    rw [coord_inner,coord_inner,ht,ht]
    change D i 0*D j 0+D i 1*D j 1+t*t =
      r^2*(D i 0/r*(D j 0/r)+D i 1/r*(D j 1/r)+0*0)+t^2
    field_simp [hr.ne']
    ring
  have hPC : MaxLt P sevenCut := by
    intro i j hi
    have h := hb i j hi
    have hpi : ⟪P i,P j⟫ ≤ 1 := (unit_inner_bounds (hP i) (hP j)).2
    have hd : ⟪P i,P j⟫ ≤ ⟪D i,D j⟫ := by
      rw [hrel,hr2]
      nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hpi)]
    exact hd.trans_lt h
  have hperp (i : Fin 5) : ⟪P i,north⟫ = 0 := by rw [inner_north]; rfl
  exact plane_five P north norm_north hP hperp hPC

lemma nonfixed_label (X : Points 7) (hspan : FullRank X) (f : O)
    (hf : f ≠ 1) (σ : Equiv.Perm (Fin 7)) (hl : ∀ i, f (X i) = X (σ i)) :
    ∃ i, σ i ≠ i := by
  by_contra! hfix
  apply hf
  exact iso_eq_one_of_labels hspan f (fun i => by rw [hl,hfix i])

lemma no_large_prime (X : Points 7) (hx : Configuration X) (hmax : MaxLt X sevenCut)
    (hspan : FullRank X) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (f : O) (σ : Equiv.Perm (Fin 7)) (hf : f≠1) (hfp : f^p=1) (hσp : σ^p=1)
    (hl : ∀ i, f (X i) = X (σ i)) : False := by
  obtain ⟨Q,z,s,hz,hs,hF⟩ := axis_classification f
  let F := Q*f*Q⁻¹
  let Y := Q ∘ X
  have hY := mapped_config Q hx
  have hYcap := mapped_cap Q hmax
  have hpmod : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hpodd : Odd p := ⟨p/2,by omega⟩
  have hFp : F^p=1 := by change (Q*f*Q⁻¹)^p = 1; rw [conjugate_power,hfp]; simp
  have hss : s=1 := sign_eq_one_of_odd s p hs hpodd (rotC_parameters_of_power_eq_one F z s hF p hFp).2
  have hF' (x : E) : F x = rotC z 1 x := by rw [← hss]; exact hF x
  have hlabels (j : Fin 7) : F (Y j) = Y (σ j) := map_labels_conjugate Q f X σ hl j
  obtain ⟨i,hi⟩ := nonfixed_label X hspan f hf σ hl
  let I (j : Fin 5) : Fin 7 := (σ^j.val) i
  have hInj : Function.Injective I :=
    (orbit_injective σ hp hσp i hi).comp (Fin.castLE_injective hp5)
  let D : Points 5 := Y ∘ I
  have hD : Configuration D := ⟨hY.1.comp hInj,fun j => hY.2 (I j)⟩
  have hDcap : MaxLt D sevenCut := fun a b hab =>
    maxLt_ne hYcap (I a) (I b) (fun h => hab.ne (hInj h))
  have he (j : Fin 5) : D j 2 = Y i 2 := by
    have hpq := powers_labels Y F σ hlabels j.val i
    change (F^j.val) (Y i)=D j at hpq
    rw [←hpq,rotC_pow F z 1 hF',one_pow,height_rotC,one_mul]
  exact no_five_latitude D hD hDcap (Y i 2) he

end Sphere.Proofs.M629Work
