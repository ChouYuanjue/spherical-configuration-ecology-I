import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M460Work
noncomputable section
open MeasureTheory
variable {n : ℕ} {X Y : Points n}

/- The two-orbit comparison uses the integral identity from M415
   and the private sign-orbit coordinates from M459. -/
private lemma energy_integral {μ : Measure ℝ} (hμ : PosMeasure μ)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t : ℝ, t < 1 → f t = c + Laplace μ t)
    {X : Points 8} (hx : Configuration X) :
    Integrable (fun s => Energy (dot (expPot s)) X) μ ∧
    Energy (dot f) X = (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j => i < j), c) +
      ∫ s, Energy (dot (expPot s)) X ∂μ := by
  have lt (i j : Fin 8) (hij : i < j) : ⟪X i,X j⟫ < 1 := by
    have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr (hx.1.ne hij.ne))
    rw [norm_sub_sq_real,hx.2 i,hx.2 j] at hp
    linarith
  have edge (i j : Fin 8) (h : j ∈ Finset.univ.filter (fun j => i < j)) :
      Integrable (fun s => expPot s ⟪X i,X j⟫) μ :=
    hμ.2.2 _ (lt i j (Finset.mem_filter.mp h).2)
  have row (i : Fin 8) : Integrable (fun s =>
      ∑ j ∈ Finset.univ.filter (fun j => i < j), expPot s ⟪X i,X j⟫) μ :=
    integrable_finsetSum _ (edge i)
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  unfold Energy dot
  rw [integral_finsetSum _ (fun i _ => row i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (edge i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j h => hf _ (lt i j (Finset.mem_filter.mp h).2)

/-- The measure may be infinite; integrability is proved before comparison. -/
private lemma spectral (hM201 : M201) {X Y : Points 8} (hr : Realizable X)
    (hy : Configuration Y)
    (he : ∀ s, 0 < s → Energy (dot (expPot s)) Y < Energy (dot (expPot s)) X) :
    False := by
  obtain ⟨V,hV,hmin⟩ := hr
  let f : ℝ → ℝ := fun t => V (2-2*t)
  have hs : Spectrum f := ⟨V,hV,0,fun _ _ => (add_zero _).symm⟩
  obtain ⟨μ,c,hμ,hf⟩ := (hM201 f).mp hs
  obtain ⟨ix,ex⟩ := energy_integral hμ hf hmin.1
  obtain ⟨iy,ey⟩ := energy_integral hμ hf hy
  let D := fun s => Energy (dot (expPot s)) X - Energy (dot (expPot s)) Y
  have ht : ∀ᵐ s ∂μ, 0 < s := by
    rw [ae_iff]
    simp only [not_lt]
    exact hμ.2.1
  have hp : ∀ᵐ s ∂μ, 0 < D s := ht.mono fun s h => sub_pos.mpr (he s h)
  have hn : 0 ≤ᵐ[μ] D := hp.mono fun _ h => h.le
  have hpos : 0 < ∫ s, D s ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro eq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn (ix.sub iy)).mp eq.symm
    have := ae_neBot.mpr hμ.1
    obtain ⟨s,h₁,h₂⟩ := (hp.and hz).exists
    exact h₁.ne' h₂
  unfold D at hpos
  rw [integral_sub ix iy] at hpos
  have eq (Z : Points 8) (hz : Configuration Z) : Energy (dot f) Z = Energy (chord V) Z := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold dot f chord
    rw [norm_sub_sq_real, hz.2 i, hz.2 j]
    congr 1
    ring
  rw [eq X hmin.1] at ex
  rw [eq _ hy] at ey
  have le := hmin.2 _ hy
  rw [ex,ey,add_le_add_iff_left] at le
  exact (sub_pos.mp hpos).not_ge le


private def mass (t : Fin 3 → ℝ) := ∑ i, t i ^ 2
private def prod3 (t : Fin 3 → ℝ) := ∏ i, t i
private def Valid (t : Fin 3 → ℝ) := (∑ i, t i)=0 ∧ ∀ i, |t i| < 1/3
private def plus (t : Fin 3 → ℝ) (i : Fin 3) := Real.sqrt (1/3+t i)
private def minus (t : Fin 3 → ℝ) (i : Fin 3) := Real.sqrt (1/3-t i)
private def rad (t : Fin 3 → ℝ) (i : Fin 3) := plus t i * minus t i
private def six (t : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![t 0,-t 0,t 1,-t 1,t 2,-t 2]
private def four (r : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![-r 0-r 1-r 2,-r 0+r 1+r 2,r 0-r 1+r 2,r 0+r 1-r 2]

variable {t u : Fin 3 → ℝ}

private lemma left (ht : Valid t) (i : Fin 3) : 0 < 1/3+t i := by
  linarith [(abs_lt.mp (ht.2 i)).1]
private lemma right (ht : Valid t) (i : Fin 3) : 0 < 1/3-t i := by
  linarith [(abs_lt.mp (ht.2 i)).2]
private lemma lpos (ht : Valid t) (i : Fin 3) : 0 < plus t i := Real.sqrt_pos.mpr (left ht i)
private lemma rpos (ht : Valid t) (i : Fin 3) : 0 < minus t i := Real.sqrt_pos.mpr (right ht i)
private lemma lsq (ht : Valid t) (i : Fin 3) : plus t i ^ 2 = 1/3+t i :=
  Real.sq_sqrt (left ht i).le
private lemma rsq (ht : Valid t) (i : Fin 3) : minus t i ^ 2 = 1/3-t i :=
  Real.sq_sqrt (right ht i).le
private lemma rad_sq (ht : Valid t) (i : Fin 3) : rad t i ^ 2 = 1/9-t i^2 := by
  rw [rad,mul_pow,lsq ht,rsq ht]
  ring



/- The two parity orbits, with the second one obtained by negating
   an even-parity orbit. This indexing keeps track of all multiplicities. -/
private def phase (a : Fin 3 → ℝ) : Fin 4 → E :=
  ![xyz (a 0) (a 1) (a 2),xyz (a 0) (-a 1) (-a 2),
    xyz (-a 0) (a 1) (-a 2),xyz (-a 0) (-a 1) (a 2)]

private def sample (t : Fin 3 → ℝ) : Points 8 :=
  ![phase (plus t) 0,phase (plus t) 1,phase (plus t) 2,phase (plus t) 3,
    -phase (minus t) 0,-phase (minus t) 1,-phase (minus t) 2,-phase (minus t) 3]

private lemma low (t : Fin 3 → ℝ) (i : Fin 4) :
    sample t (Fin.castAdd 4 i) = phase (plus t) i := by fin_cases i <;> rfl
private lemma high (t : Fin 3 → ℝ) (i : Fin 4) :
    sample t (Fin.natAdd 4 i) = -phase (minus t) i := by fin_cases i <;> rfl

private lemma even_phase (a : Fin 3 → ℝ) :
    Set.range (phase (fun i => Real.sqrt (a i))) = signedGroup a 1 := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    let σ : Fin 4 → Fin 3 → ℝ :=
      ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
    refine ⟨σ i,?_,?_,?_⟩
    · intro j;fin_cases i <;> fin_cases j <;> norm_num [σ,Sign]
    · fin_cases i <;> norm_num [σ,Fin.prod_univ_succ]
    · intro j;fin_cases i <;> fin_cases j <;> norm_num [phase,xyz,σ]
  · rintro ⟨ε,hε,hp,h⟩
    simp [Fin.prod_univ_succ] at hp
    have he : w=xyz (ε 0*Real.sqrt (a 0)) (ε 1*Real.sqrt (a 1)) (ε 2*Real.sqrt (a 2)) := by
      apply PiLp.ext;intro j;fin_cases j <;> exact h _
    rcases hε 0 with e|e <;> rcases hε 1 with f|f <;> rcases hε 2 with g|g <;>
      norm_num [e,f,g] at hp <;> norm_num [e,f,g] at he
    · exact ⟨0,he.symm⟩
    · exact ⟨1,he.symm⟩
    · exact ⟨2,he.symm⟩
    · exact ⟨3,he.symm⟩

private lemma parity_flip {a : Fin 3 → ℝ} {w : E} {s : ℝ} (h : w ∈ signedGroup a s) :
    -w ∈ signedGroup a (-s) := by
  obtain ⟨ε,hε,rfl,he⟩ := h
  refine ⟨fun i => -ε i,?_,?_,?_⟩
  · intro i
    rcases hε i with h|h <;> simp [Sign,h]
  · simp [Fin.prod_univ_succ]
  · intro i
    simp [he]

private lemma image (t : Fin 3 → ℝ) :
    Set.range (sample t) =
      signedGroup (fun i => 1/3+t i) 1 ∪ signedGroup (fun i => 1/3-t i) (-1) := by
  ext w
  have h₁ : Set.range (phase (plus t)) = signedGroup (fun i => 1/3+t i) 1 :=
    even_phase _
  have h₂ : Set.range (phase (minus t)) = signedGroup (fun i => 1/3-t i) 1 :=
    even_phase _
  constructor
  · rintro ⟨i,rfl⟩
    have hi : (∃ j : Fin 4, i=Fin.castAdd 4 j) ∨ ∃ j : Fin 4, i=Fin.natAdd 4 j := by
      by_cases h : i.val < 4
      · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
      · exact Or.inr ⟨⟨i.val-4,by omega⟩,Fin.ext (by simp;omega)⟩
    rcases hi with ⟨j,rfl⟩|⟨j,rfl⟩
    · left
      rw [low,←h₁]
      exact Set.mem_range_self j
    · right
      rw [high]
      apply parity_flip
      rw [←h₂]
      exact Set.mem_range_self j
  · rintro (h|h)
    · rw [←h₁] at h
      obtain ⟨j,hj⟩ := h
      exact ⟨Fin.castAdd 4 j,(low _ _).trans hj⟩
    · have hh := parity_flip h
      rw [neg_neg,←h₂] at hh
      obtain ⟨j,hj⟩ := hh
      exact ⟨Fin.natAdd 4 j,by rw [high,hj,neg_neg]⟩

private lemma ip (u v : E) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma pnorm (a : Fin 3 → ℝ) (h : mass a=1) (i : Fin 4) : ‖phase a i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,ip]
  rw [mass,Fin.sum_univ_three] at h
  fin_cases i <;> simp [phase,xyz] <;> linarith

private lemma plus_mass (ht : Valid t) : mass (plus t)=1 := by
  have he := ht.1
  rw [Fin.sum_univ_three] at he
  simp only [mass,Fin.sum_univ_three,lsq ht]
  linarith
private lemma minus_mass (ht : Valid t) : mass (minus t)=1 := by
  have he := ht.1
  rw [Fin.sum_univ_three] at he
  simp only [mass,Fin.sum_univ_three,rsq ht]
  linarith

private def code (w : E) : ℕ :=
  if 0 < w 0 then
    if 0 < w 1 then (if 0 < w 2 then 0 else 7) else (if 0 < w 2 then 6 else 1)
  else
    if 0 < w 1 then (if 0 < w 2 then 5 else 2) else (if 0 < w 2 then 3 else 4)

private lemma config (ht : Valid t) : Configuration (sample t) := by
  have hcode (i : Fin 8) : code (sample t i)=i.val := by
    have hl (i : Fin 3) := (lpos ht i).not_gt
    have hr (i : Fin 3) := (rpos ht i).not_gt
    fin_cases i <;> simp [sample,phase,code,xyz,lpos ht,rpos ht,hl,hr]
  constructor
  · intro i j e
    apply Fin.ext
    rw [←hcode,←hcode,e]
  · intro i
    fin_cases i
    · exact pnorm _ (plus_mass ht) 0
    · exact pnorm _ (plus_mass ht) 1
    · exact pnorm _ (plus_mass ht) 2
    · exact pnorm _ (plus_mass ht) 3
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 0)
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 1)
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 2)
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 3)

private lemma frame_eq {X : Points 8} (hd : Design2 X) (w : E) :
    ∑ i, ⟪w,X i⟫^2 = (8/3)*⟪w,w⟫ := by
  have p (u v : E) : ⟪u,v⟫ = ∑ a, u a*v a := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  have e (i : Fin 8) : ⟪w,X i⟫^2 =
      ∑ a, ∑ b, w a*w b*(X i a*X i b) := by
    rw [p,sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [Finset.sum_comm,p,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,hd.2]
  simp [mul_ite]
  ring

private lemma frame {X : Points 8} (hd : Design2 X) (Q : O) (k : Fin 3) :
    ∑ i, (Q (X i) k)^2 = 8/3 := by
  let z : E := EuclideanSpace.single k (1:ℝ)
  have h (v : E) : ⟪z,v⟫=v k := by simp [z,EuclideanSpace.inner_single_left]
  have e (i : Fin 8) : Q (X i) k = ⟪Q.symm z,X i⟫ := by
    rw [←h,←Q.inner_map_map (Q.symm z),Q.apply_symm_apply]
  simp_rw [e]
  rw [frame_eq hd,Q.symm.inner_map_map,h]
  simp [z]

private def pair (u v : Fin 3 → ℝ) : Points 8 :=
  Fin.append (phase (fun i => √(u i))) (fun j => -phase (fun i => √(v i)) j)

private lemma pair_hi (u v : Fin 3 → ℝ) (i : Fin 4) :
    pair u v (Fin.natAdd 4 i) = -phase (fun j => √(v j)) i := by
  fin_cases i <;> rfl

private lemma pair_cover (u v : Fin 3 → ℝ) :
    signedGroup u 1 ∪ signedGroup v (-1) ⊆ Set.range (pair u v) := by
  rintro w (h|h)
  · rw [←even_phase] at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨Fin.castAdd 4 i,by simp [pair]⟩
  · have he := parity_flip h
    rw [neg_neg,←even_phase] at he
    obtain ⟨i,hi⟩ := he
    exact ⟨Fin.natAdd 4 i,by rw [pair_hi,hi,neg_neg]⟩

private lemma pair_sum {v : Fin 3 → ℝ} (hv : ∀ i, 0<v i) (i : Fin 4) (k : Fin 3) :
    (phase (fun j => √(v j)) i k)^2 = v k := by
  fin_cases i <;> fin_cases k <;>
    simp [phase,xyz,Real.sq_sqrt (hv _).le]

private lemma constraints {X : Points 8} {u v : Fin 3 → ℝ}
    (hc : Configuration X) (hd : Design2 X) (hp : twoParity X u v) (k : Fin 3) :
    u k+v k=2/3 := by
  obtain ⟨hs,_,_,Q,he⟩ := hp
  have h (i : Fin 8) : Q (X i) ∈ Set.range (pair u v) :=
    pair_cover u v (he ▸ (show Q (X i) ∈ Set.range (fun i => Q (X i)) from Set.mem_range_self i))
  choose τ hτ using h
  have hi : Function.Injective τ := by
    intro i j e
    exact hc.1 (Q.injective (by rw [←hτ,←hτ,e]))
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hi)
  have s : ∑ i, (pair u v i k)^2=8/3 := by
    rw [←Equiv.sum_comp σ (fun i => (pair u v i k)^2)]
    change (∑ i, (pair u v (τ i) k)^2)=_
    simp_rw [hτ]
    exact frame hd Q k
  rw [Fin.sum_univ_add (a:=4) (b:=4)] at s
  simp only [pair_hi] at s
  simp [pair,pair_sum (fun i => (hs i).1),pair_sum (fun i => (hs i).2)] at s
  linarith

private lemma balanced {X : Points 8} {u v : Fin 3 → ℝ}
    (hc : Configuration X) (hd : Design2 X) (hp : twoParity X u v) :
    ∃ t, deviationsD2 X t := by
  let t : Fin 3 → ℝ := fun i => u i-1/3
  refine ⟨t,?_,?_,?_⟩
  · simp [t,Finset.sum_sub_distrib,hp.2.1]
  · intro i
    dsimp [t]
    have hi := hp.1 i
    exact abs_lt.mpr ⟨by linarith,by linarith [constraints hc hd hp i]⟩
  · have h₁ : (fun i => 1/3+t i)=u := by funext i;dsimp [t];ring
    have h₂ : (fun i => 1/3-t i)=v := by funext i;dsimp [t];linarith [constraints hc hd hp i]
    rwa [h₁,h₂]

private lemma ordered {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2 * Energy (dot f) X = ∑ i, ((∑ j, f ⟪X i,X j⟫)-f ⟪X i,X i⟫) := by
  let g := fun i j : Fin n => if i < j then f ⟪X i,X j⟫ else 0
  have e : Energy (dot f) X = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) X = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs;rw [e]
  conv_lhs => rhs;rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  have eq : f ⟪X i,X i⟫ = ∑ j, if i=j then f ⟪X i,X j⟫ else 0 := by simp
  conv_rhs => rhs;rw [eq]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring

private lemma row0 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 0,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row1 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 1,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row2 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 2,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row3 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 3,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row (a b : Fin 3 → ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a i,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  fin_cases i
  · exact row0 a b f
  · exact row1 a b f
  · exact row2 a b f
  · exact row3 a b f

private lemma self_row (a : Fin 3 → ℝ) (h : mass a=1) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a i,phase a j⟫ =
      f 1 + ∑ k, f (2*(a k)^2-1) := by
  rw [row,Fin.sum_univ_four,Fin.sum_univ_three]
  have he : a 0^2+a 1^2+a 2^2=1 := by simpa only [mass,Fin.sum_univ_three] using h
  have h₀ : -four (fun k => a k*a k) 0 = 1 := by simp [four];linarith
  have h₁ : -four (fun k => a k*a k) 1 = 2*a 0^2-1 := by simp [four];linarith
  have h₂ : -four (fun k => a k*a k) 2 = 2*a 1^2-1 := by simp [four];linarith
  have h₃ : -four (fun k => a k*a k) 3 = 2*a 2^2-1 := by simp [four];linarith
  rw [h₀,h₁,h₂,h₃]
  ring

private lemma cross_row (a b : Fin 3 → ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f (-⟪phase a i,phase b j⟫) =
      ∑ j, f (four (fun k => a k*b k) j) := by
  simpa using row a b i (fun t => f (-t))

private lemma transport {X : Points 8} (hx : Configuration X) (h : deviationsD2 X t)
    (f : ℝ → ℝ) : Energy (dot f) X = Energy (dot f) (sample t) := by
  obtain ⟨_,_,_,_,_,Q,he⟩ := h
  have hor (i : Fin 8) : Q (X i) ∈ Set.range (sample t) := by
    rw [image,←he]
    exact Set.mem_range_self i
  choose τ hτ using hor
  have hi : Function.Injective τ := by
    intro i j e
    exact hx.1 (Q.injective (by rw [←hτ,←hτ,e]))
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hi)
  have eq (i j : Fin 8) : ⟪X i,X j⟫ = ⟪sample t (σ i),sample t (σ j)⟫ := by
    change _ = ⟪sample t (τ i),sample t (τ j)⟫
    rw [hτ,hτ,Q.inner_map_map]
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [eq]
  have hf (i : Fin 8) : ∑ j, f ⟪sample t (σ i),sample t (σ j)⟫ =
      ∑ j, f ⟪sample t (σ i),sample t j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪sample t (σ i),sample t j⟫)
  simp_rw [hf]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪sample t i,sample t j⟫)-
    f ⟪sample t i,sample t i⟫)

private def off (f : ℝ → ℝ) (a : Fin 3 → ℝ) := ∑ k, f (2*(a k)^2-1)
private def mixed (f : ℝ → ℝ) (t : Fin 3 → ℝ) := ∑ j, f (four (rad t) j)

private lemma energy (ht : Valid t) (f : ℝ → ℝ) :
    Energy (dot f) (sample t) = 2*(off f (plus t)+off f (minus t))+4*mixed f t := by
  have diag (i : Fin 8) : ⟪sample t i,sample t i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,(config ht).2 i,one_pow]
  let g := fun i => (∑ j, f ⟪sample t i,sample t j⟫)-f ⟪sample t i,sample t i⟫
  have r₁ (i : Fin 4) : g (Fin.castAdd 4 i) = off f (plus t)+mixed f t := by
    unfold g
    rw [diag,Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [low,high,inner_neg_right]
    rw [self_row _ (plus_mass ht),cross_row]
    change f 1+off f (plus t)+mixed f t-f 1=_
    ring
  have r₂ (i : Fin 4) : g (Fin.natAdd 4 i) = off f (minus t)+mixed f t := by
    unfold g
    rw [diag,Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [low,high,inner_neg_right,inner_neg_left,neg_neg]
    rw [self_row _ (minus_mass ht),cross_row]
    have he : (fun k => minus t k*plus t k) = rad t := by funext i;exact mul_comm _ _
    rw [he]
    change mixed f t+(f 1+off f (minus t))-f 1=_
    ring
  have he : 2*Energy (dot f) (sample t) = ∑ i, g i := ordered _ _
  rw [Fin.sum_univ_add (a:=4) (b:=4)] at he
  simp only [r₁,r₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  linarith only [he]

/- Cyclic row sums as in M445; here both levels have the same
   absolute height, so no balancing hypothesis is needed. -/
namespace Square
variable {a b θ : ℝ}

private def lo (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
private def hi (i : Fin 4) : Fin 8 := Fin.natAdd 4 i
private def angle (i : Fin 4) : ℝ := i.val*(π/2)
private def ringPt (a θ : ℝ) (i : Fin 4) := polar a (θ+angle i)
private def cost (f : ℝ → ℝ) (a b θ : ℝ) := ∑ j, f (crossRing 4 a b θ j)
private def within (f : ℝ → ℝ) (a : ℝ) := 2*f (a^2)+f (2*a^2-1)

private lemma low (a b θ : ℝ) (i : Fin 4) :
    doubleSquares a b θ (lo i) = ringPt a 0 i := by
  change (if i.val < 4 then polar a (i.val*(π/2)) else _) = _
  rw [ite_eq_left i.isLt,ringPt,zero_add];rfl
private lemma high (a b θ : ℝ) (i : Fin 4) :
    doubleSquares a b θ (hi i) = ringPt b θ i := by
  simp [doubleSquares,hi,ringPt,angle,add_comm]

private lemma cyclic (i j : Fin 4) (θ : ℝ) :
    cos (θ+angle (i+j)-angle i) = cos (θ+angle j) := by
  have e : (i+j).val=i.val+j.val ∨ (i+j).val+4=i.val+j.val := by
    rw [Fin.val_add];omega
  rcases e with h|h
  · unfold angle
    rw [h,Nat.cast_add]
    congr 1;ring
  · have he : ((i+j).val : ℝ)+4=i.val+j.val := by exact_mod_cast h
    rw [show θ+angle (i+j)-angle i=θ+angle j-2*π by
      unfold angle
      linear_combination (π/2)*he]
    exact Real.cos_sub_two_pi _

private lemma polar_dot (a b α β : ℝ) : ⟪polar a α,polar b β⟫ =
    a*b + √(1-a^2)*√(1-b^2)*cos (β-α) := by
  rw [ip,cos_sub]
  simp [polar,xyz]
  ring

private lemma mixed (a b θ : ℝ) (i j : Fin 4) :
    ⟪ringPt a 0 i,ringPt b θ (i+j)⟫ = crossRing 4 a b θ j := by
  rw [ringPt,ringPt,polar_dot,zero_add,cyclic]
  unfold crossRing angle
  rw [Nat.cast_ofNat,show 2*π*j.val/4=(j.val:ℝ)*(π/2) by ring]

private lemma internal (ha : a^2 < 1) (θ : ℝ) (i j : Fin 4) :
    ⟪ringPt a θ i,ringPt a θ (i+j)⟫ = a^2+(1-a^2)*cos (angle j) := by
  rw [ringPt,ringPt,polar_dot,add_sub_add_left_eq_sub,←sq,←sq,
    Real.sq_sqrt (sub_nonneg.mpr ha.le)]
  have e := cyclic i j 0
  simp only [zero_add] at e
  rw [e]

private lemma row (ha : a^2 < 1) (θ : ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪ringPt a θ i,ringPt a θ j⟫ = f 1 + within f a := by
  rw [←Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a θ i,ringPt a θ j⟫)]
  have h₀ : cos (angle 0)=1 := by simp [angle]
  have h₁ : cos (angle 1)=0 := by simp [angle]
  have h₂ : cos (angle 2) = -1 := by rw [show angle 2=π by norm_num [angle];ring,cos_pi]
  have h₃ : cos (angle 3)=0 := by
    rw [show angle 3=π+π/2 by norm_num [angle];ring,cos_add]
    simp
  change (∑ j, f ⟪ringPt a θ i,ringPt a θ (i+j)⟫) = _
  simp only [internal ha,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  simp [within]
  ring

private lemma across (a b θ : ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪ringPt a 0 i,ringPt b θ j⟫ = cost f a b θ := by
  rw [←Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a 0 i,ringPt b θ j⟫)]
  change (∑ j, f ⟪ringPt a 0 i,ringPt b θ (i+j)⟫) = _
  simp only [mixed,cost]

private lemma total (ha : a^2 < 1) (hb : b^2 < 1) (θ : ℝ) (f : ℝ → ℝ) :
    Energy (dot f) (doubleSquares a b θ) =
      2*(within f a+within f b)+4*cost f a b θ := by
  let W := doubleSquares a b θ
  have diag (z t : ℝ) (h : z^2 < 1) (i : Fin 4) :
      ⟪ringPt z t i,ringPt z t i⟫ = 1 := by
    simpa [angle] using internal h t i 0
  have h₁ (i : Fin 4) :
      (∑ j, f ⟪W (lo i),W j⟫)-f ⟪W (lo i),W (lo i)⟫=within f a+cost f a b θ := by
    rw [Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [W,←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,
      low,high,diag _ _ ha,row ha,across]
    ring
  have h₂ (i : Fin 4) :
      (∑ j, f ⟪W (hi i),W j⟫)-f ⟪W (hi i),W (hi i)⟫ =
        within f b+∑ j, f ⟪ringPt a 0 j,ringPt b θ i⟫ := by
    rw [Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [W,←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,
      low,high,diag _ _ hb,row hb,real_inner_comm (ringPt a 0 _) (ringPt b θ i)]
    ring
  have he := ordered W f
  rw [Fin.sum_univ_add (a:=4) (b:=4)] at he
  simp only [←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,h₁,h₂,
    Finset.sum_add_distrib] at he
  rw [Finset.sum_comm] at he
  simp only [across,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  change Energy _ W = _
  linarith only [he]

private lemma angle_lt (j : Fin 4) (hj : j≠0) : cos (angle j)<1 := by
  have he : angle j ∈ Set.Ioo 0 (2*π) := by
    have hp : (0:ℝ) < j.val := by exact_mod_cast Fin.pos_of_ne_zero hj
    have hu : (j.val:ℝ) < 4 := by exact_mod_cast j.isLt
    unfold angle
    constructor
    · positivity
    · nlinarith [Real.pi_pos]
  have hm := Real.cos_le_one (angle j)
  apply lt_of_le_of_ne hm
  intro h
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
  have hlo : (0:ℝ)<k := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ 2*π)
    rw [hk];exact he.1
  have hhi : (k:ℝ)<1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
    rw [hk,one_mul];exact he.2
  have h₁ : 0<k := by exact_mod_cast hlo
  have h₂ : k<1 := by exact_mod_cast hhi
  omega

private lemma far (j : Fin 4) : cos (π/4+2*π*j.val/4)<1 := by
  have hx : 2*(π/4+2*π*j.val/4)=(((j.val:ℤ)+1):ℤ)*π-π/2 := by push_cast;ring
  have he : cos (2*(π/4+2*π*j.val/4))=0 := by
    rw [hx,Real.cos_int_mul_pi_sub,cos_pi_div_two,mul_zero]
  rw [cos_two_mul] at he
  nlinarith

private lemma cross_lt (ha : a^2 < 1) (hb : b^2 < 1) (j : Fin 4) :
    crossRing 4 a b (π/4) j < 1 := by
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr ha.le)
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr hb.le)
  have e : a*b+√(1-a^2)*√(1-b^2) ≤ 1 := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (√(1-a^2)-√(1-b^2)),h₁,h₂]
  have hp := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr ha)) (Real.sqrt_pos.mpr (sub_pos.mpr hb))
  rw [crossRing,Nat.cast_ofNat]
  exact (add_lt_add_right (mul_lt_of_lt_one_right hp (far j)) _).trans_le e

private lemma unit_ring (ha : a^2<1) (θ : ℝ) (i : Fin 4) : ‖ringPt a θ i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq]
  simpa [angle] using internal ha θ i 0

private lemma ring_inj (ha : a^2<1) (θ : ℝ) : Function.Injective (ringPt a θ) := by
  intro i j e
  have h := internal ha θ i (j-i)
  rw [add_sub_cancel,←e,real_inner_self_eq_norm_sq,unit_ring ha] at h
  by_contra hn
  have he := angle_lt (j-i) (sub_ne_zero.mpr (Ne.symm hn))
  linarith only [h,mul_pos (sub_pos.mpr ha) (sub_pos.mpr he)]

private lemma index (i : Fin 8) : (∃ j, i=lo j) ∨ ∃ j, i=hi j := by
  by_cases h : i.val < 4
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨i.val-4,by omega⟩,Fin.ext (by simp [hi];omega)⟩

private lemma cfg (ha : a^2 < 1) (hb : b^2 < 1) :
    Configuration (doubleSquares a b (π/4)) := by
  have ne (i j : Fin 4) : ringPt a 0 i ≠ ringPt b (π/4) j := by
    intro e
    have h := mixed a b (π/4) i (j-i)
    rw [add_sub_cancel,←e,real_inner_self_eq_norm_sq,unit_ring ha,one_pow] at h
    exact (cross_lt ha hb (j-i)).ne' h
  constructor
  · intro i j e
    rcases index i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases index j with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [low,high] at e
    · exact congrArg lo (ring_inj ha 0 e)
    · exact (ne _ _ e).elim
    · exact (ne _ _ e.symm).elim
    · exact congrArg hi (ring_inj hb _ e)
  · intro i
    rcases index i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [low];exact unit_ring ha _ _
    · rw [high];exact unit_ring hb _ _

private def strip (f : ℝ → ℝ) (r : ℝ) :=
  f (-1/3+2*r)+f (-1/3-2*r)

private def crossCost (f : ℝ → ℝ) (x y : ℝ) := strip f x+strip f y

private lemma strip_abs (f : ℝ → ℝ) (r : ℝ) : strip f |r|=strip f r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,strip,strip]
    ring_nf

private lemma direction {x y : ℝ} (hy : 0≤y) (hle : y≤x)
    (he : x^2+y^2=1/9) :
    ∃ θ, 0≤θ ∧ θ≤π/4 ∧ cos θ = 3*x ∧ sin θ=3*y := by
  have hx : 0≤x := hy.trans hle
  have hu : 3*x≤1 := by nlinarith [sq_nonneg y]
  let θ := arccos (3*x)
  have hc : cos θ=3*x := Real.cos_arccos (by linarith) hu
  have hl := Real.arccos_nonneg (3*x)
  have ht : θ≤π/4 := by
    have hπ := Real.pi_pos
    by_contra! h
    have hi := Real.strictAntiOn_cos (show π/4 ∈ Set.Icc (0:ℝ) π from
      ⟨by linarith,by linarith⟩) ⟨hl,Real.arccos_le_pi _⟩ h
    rw [hc,Real.cos_pi_div_four] at hi
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg hx hy)]
  refine ⟨θ,hl,ht,hc,?_⟩
  rw [show sin θ=√(1-(3*x)^2) from Real.sin_arccos _]
  rw [show 1-(3*x)^2=(3*y)^2 by nlinarith,Real.sqrt_sq (by positivity)]

/- In the zero-deviation case the two variable pairs of inner products
   are the cosines and sines of a single square-to-square phase. -/
private lemma angle_pair {x y : ℝ} (f : ℝ → ℝ) (hx : 0≤x) (hy : 0≤y)
    (he : x^2+y^2=1/9) :
    ∃ θ, 0≤θ ∧ θ≤π/4 ∧ crossCost f x y=crossCost f (cos θ/3) (sin θ/3) := by
  rcases le_total x y with h|h
  · obtain ⟨θ,ht,hu,hc,hs⟩ := direction hx h (by linarith : y^2+x^2=1/9)
    refine ⟨θ,ht,hu,?_⟩
    rw [hc,hs,show 3*y/3=y by ring,show 3*x/3=x by ring]
    exact add_comm _ _
  · obtain ⟨θ,ht,hu,hc,hs⟩ := direction hy h he
    refine ⟨θ,ht,hu,?_⟩
    rw [hc,hs,show 3*y/3=y by ring,show 3*x/3=x by ring]

private lemma across_levels (ha : a^2<1) (θ : ℝ) (j : Fin 4) :
    crossRing 4 a (-a) θ j = -a^2+(1-a^2)*cos (θ+angle j) := by
  rw [crossRing,neg_sq,←sq,Real.sq_sqrt (sub_nonneg.mpr ha.le)]
  unfold angle
  rw [Nat.cast_ofNat,show 2*π*j.val/4=(j.val:ℝ)*(π/2) by ring]
  ring

private lemma breakdown (ha : a^2<1) (θ : ℝ) (f : ℝ → ℝ) :
    cost f a (-a) θ =
      f (-a^2+(1-a^2)*cos θ)+f (-a^2-(1-a^2)*sin θ)+
      f (-a^2-(1-a^2)*cos θ)+f (-a^2+(1-a^2)*sin θ) := by
  rw [cost,Fin.sum_univ_four]
  have h₀ : cos (θ+angle 0)=cos θ := by simp [angle]
  have h₁ : cos (θ+angle 1) = -sin θ := by simp [angle,cos_add]
  have h₂ : cos (θ+angle 2) = -cos θ := by
    rw [show angle 2=π by norm_num [angle];ring,cos_add_pi]
  have h₃ : cos (θ+angle 3)=sin θ := by
    rw [show angle 3=π+π/2 by norm_num [angle];ring,cos_add]
    simp [cos_add,sin_add]
  simp only [across_levels ha,h₀,h₁,h₂,h₃,mul_neg,sub_eq_add_neg]

private lemma competitor (f : ℝ → ℝ) {h : ℝ} (hp : 0<h) (hu : h<1) :
    ∃ Z : Points 8, Configuration Z ∧ Energy (dot f) Z=squareEnergy f h := by
  have e : (√h)^2=h := Real.sq_sqrt hp.le
  have h₁ : (√h)^2 < 1 := by rwa [e]
  have h₂ : (-√h)^2 < 1 := by rwa [neg_sq]
  have r : (1-h)*(√2/2)=(1-h)/√2 := by
    have hpos : √2 ≠ 0 := by positivity
    have ht : √2/2=1/√2 := by
      field_simp
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
    rw [ht];ring
  refine ⟨_,cfg h₁ h₂,?_⟩
  rw [total h₁ h₂,breakdown h₁,cos_pi_div_four,sin_pi_div_four,
      within,within,neg_sq,e,r,squareEnergy]
  ring

private lemma cross_bound (hM444 : M444) {f : ℝ → ℝ} (hf : Spectrum f)
    (ht : 0≤θ) (hu : θ≤π/4) :
    8*f (1/3)+4*f (2*(1/3)-1)+4*crossCost f (cos θ/3) (sin θ/3) ≥
      squareEnergy f (1/3) := by
  let z : ℝ := √(1/3)
  have ez : z^2=1/3 := Real.sq_sqrt (by norm_num)
  have hz : z^2<1 := by rw [ez];norm_num
  have hz' : |z|<1 := by rw [abs_lt];constructor <;> nlinarith
  have hcost : cost f z (-z) (π/4) ≤ cost f z (-z) θ := by
    rcases hu.eq_or_lt with rfl|hθ
    · exact le_rfl
    · have he (j : Fin 4) : crossRing 4 z (-z) θ j < 1 := by
        rw [across_levels hz,ez]
        linarith [Real.cos_le_one (θ+angle j)]
      exact (hM444 4 z (-z) θ f (by decide) hz' (by rwa [abs_neg]) ht hθ he hf).1.le
  have r : (1-1/3)*(√2/2)=(1-1/3)/√2 := by
    have hpos : √2 ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  rw [breakdown hz,breakdown hz,ez,cos_pi_div_four,sin_pi_div_four,r] at hcost
  rw [squareEnergy,crossCost,strip,strip]
  ring_nf at hcost ⊢
  linarith only [hcost]

private lemma compare (hM444 : M444) (hM446 : M446) {f : ℝ → ℝ} (hf : Spectrum f)
    {x y : ℝ} (hy : 0≤y) (he : x^2+y^2=1/9) :
    ∃ Z : Points 8, Configuration Z ∧ Energy (dot f) Z <
      8*f (1/3)+4*f (2*(1/3)-1)+4*crossCost f x y := by
  obtain ⟨θ,ht,hu,eθ⟩ := angle_pair f (abs_nonneg x) hy (by rwa [sq_abs])
  rw [crossCost,strip_abs] at eθ
  obtain ⟨h,hl,hr,_,e⟩ := hM446 f hf
  obtain ⟨Z,hZ,hE⟩ := competitor f (show 0<h from
    (show 0<sqMin by unfold sqMin;positivity).trans hl) (by linarith)
  refine ⟨Z,hZ,?_⟩
  rw [hE]
  have eq : crossCost f x y = crossCost f (cos θ/3) (sin θ/3) := eθ
  rw [eq]
  exact (e _ (by norm_num) (by norm_num) hr.ne').trans_le (cross_bound hM444 hf ht hu)

end Square

private lemma radial (ht : Valid t) (i : Fin 3) : 0 < rad t i :=
  mul_pos (lpos ht i) (rpos ht i)

private lemma radial_zero (ht : Valid t) {i : Fin 3} (hi : t i=0) : rad t i=1/3 := by
  apply (sq_eq_sq₀ (radial ht i).le (by norm_num)).mp
  rw [rad_sq ht,hi]
  norm_num

private lemma radial_neg (ht : Valid t) {i j : Fin 3} (h : t i= -t j) :
    rad t i=rad t j := by
  apply (sq_eq_sq₀ (radial ht i).le (radial ht j).le).mp
  rw [rad_sq ht,rad_sq ht,h,neg_sq]

private def pattern (f : ℝ → ℝ) (x y : ℝ) :=
  8*f (1/3)+4*f (2*(1/3)-1)+4*Square.crossCost f x y

private lemma zero_orbit (ht : Valid t) (hz : (∏ i, t i)=0)
    (f : ℝ → ℝ) :
    ∃ k : Fin 3, Energy (dot f) (sample t) = pattern f (t k) (rad t k) := by
  have h := ht.1
  rw [Fin.sum_univ_three] at h
  rw [Fin.prod_univ_three,mul_eq_zero,mul_eq_zero] at hz
  rw [energy ht,off,off,mixed,Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_four]
  simp only [lsq ht,rsq ht]
  rcases hz with (z|z)|z
  · have e : t 2= -t 1 := by linarith
    refine ⟨1,?_⟩
    simp [pattern,Square.crossCost,Square.strip,four,radial_zero ht z,radial_neg ht e,z,e]
    ring_nf
  · have e : t 2= -t 0 := by linarith
    refine ⟨0,?_⟩
    simp [pattern,Square.crossCost,Square.strip,four,radial_zero ht z,radial_neg ht e,z,e]
    ring_nf
  · have e : t 1= -t 0 := by linarith
    refine ⟨0,?_⟩
    simp [pattern,Square.crossCost,Square.strip,four,radial_zero ht z,radial_neg ht e,z,e]
    ring_nf

end
end M460Work
open M460Work

theorem verifiedM460 (hM458 : M458) (hM459 : M459) (hM444 : M444) (hM446 : M446) (hM201 : M201) : M460 := by
  intro X hx hh hd
  obtain ⟨u,v,hp,_⟩ := hM458 X hx hh
  obtain ⟨V,hv,hm⟩ := hx
  obtain ⟨t,ht⟩ := balanced hm.1 hd hp
  by_cases hz : (∏ i,t i)=0
  · have hf : Spectrum (kernel V) := ⟨V,hv,0,fun _ _ => (add_zero _).symm⟩
    have valid : Valid t := ⟨ht.1,ht.2.1⟩
    obtain ⟨k,he⟩ := zero_orbit valid hz (kernel V)
    obtain ⟨Z,hZ,hE⟩ := Square.compare hM444 hM446 hf (radial valid k).le
      (show (t k)^2+rad t k^2=1/9 by rw [rad_sq valid];ring)
    have hle := hm.2 Z hZ
    rw [chord_eq V hm.1.2,chord_eq V hZ.2,transport hm.1 ht,he] at hle
    exact hE.not_ge hle
  · obtain ⟨Y,_,hy,_,_,_,he⟩ := hM459 X t hm.1 ht hz
    exact spectral hM201 ⟨V,hv,hm⟩ hy he

end Sphere.Proofs
