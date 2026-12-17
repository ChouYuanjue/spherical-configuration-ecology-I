import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


namespace Sphere.Proofs.M465Work
open Sphere.Tasks
open Classical
noncomputable section

private def horizontal (x : E) : E := xyz (-x 0) (-x 1) (x 2)
private def axial (x : E) : E := xyz (x 0) (-x 1) (-x 2)
private def pair (x : E) : E := if x 0 = 0 ∧ x 1 = 0 then axial x else horizontal x

private lemma pair_twice (x : E) : pair (pair x) = x := by
  classical
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · obtain ⟨hx,hy⟩ := h
    apply PiLp.ext; intro i; fin_cases i <;> simp [pair, axial, horizontal, xyz, hx, hy]
  · have h' : ¬(horizontal x 0 = 0 ∧ horizontal x 1 = 0) := by simpa [horizontal,xyz] using h
    have first : pair x = horizontal x := by simp [pair,h]
    rw [first]
    change (if horizontal x 0 = 0 ∧ horizontal x 1 = 0 then _ else _) = _
    rw [if_neg h']
    apply PiLp.ext; intro i; fin_cases i <;> simp [horizontal,xyz]

private lemma pair_ne (x : E) (hx : ‖x‖ = 1) : pair x ≠ x := by
  intro eq
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · have hz : -(x 2) = x 2 := by simpa [pair,h,axial,xyz] using congrArg (fun p : E => p 2) eq
    have hx0 : x = 0 := by
      apply PiLp.ext; intro i;fin_cases i
      · simpa using h.1
      · simpa using h.2
      · change x 2 = 0;linarith
    simp [hx0] at hx
  · apply h
    constructor
    · have z : -(x 0) = x 0 := by simpa [pair,h,horizontal,xyz] using congrArg (fun p : E => p 0) eq
      linarith
    · have z : -(x 1) = x 1 := by simpa [pair,h,horizontal,xyz] using congrArg (fun p : E => p 1) eq
      linarith

private lemma pair_mem {n : ℕ} (Y : Points n) (hgroup : D2 ⊆ properPart Y)
    {x : E} (hx : x ∈ Set.range Y) : pair x ∈ Set.range Y := by
  have carries {g : E → E} (hg : g ∈ D2) : g x ∈ Set.range Y := by
    obtain ⟨Q,hd,heq,hp⟩ := hgroup hg
    rw [← hp]
    exact ⟨x,hx,rfl⟩
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · rw [pair,if_pos h]
    apply carries
    refine ⟨0,-1,Or.inr rfl,?_⟩
    funext p;simp [turn,axial,xyz]
  · rw [pair,if_neg h]
    apply carries
    refine ⟨1,1,Or.inl rfl,?_⟩
    funext p;simp [turn,horizontal,xyz]

private lemma no_seven_involution (f : Fin 7 → Fin 7)
    (hf : ∀ i, f (f i) = i) (hne : ∀ i, f i ≠ i) : False := by
  classical
  let A := Finset.univ.filter (fun i : Fin 7 => i < f i)
  let B := Finset.univ.filter (fun i : Fin 7 => f i < i)
  have memA (i : Fin 7) : i ∈ A ↔ i < f i := by simp [A]
  have memB (i : Fin 7) : i ∈ B ↔ f i < i := by simp [B]
  have hcard : A.card = B.card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi;apply (memB _).2; simpa only [hf] using (memA _).1 hi
    · intro i hi j hj hij; simpa only [hf] using congrArg f hij
    · intro j hj;refine ⟨f j,(memA _).2 ?_,hf j⟩
      simpa only [hf] using (memB _).1 hj
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun i ha hb =>
    (not_lt_of_ge ((memA i).1 ha).le) ((memB i).1 hb)
  have hun : A ∪ B = Finset.univ := by
    ext i;simp only [Finset.mem_union,memA,memB,Finset.mem_univ,iff_true]
    exact lt_or_gt_of_ne (Ne.symm (hne i))
  have hsum := Finset.card_union_of_disjoint hdis
  rw [hun] at hsum
  have hseven : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  omega

private lemma seven {X : Points 7} (hr : Realizable X) : ¬properType X D2 := by
  rintro ⟨Q,hQ⟩
  obtain ⟨V,hv,hh⟩ := hr
  let Y : Points 7 := fun i => Q (X i)
  have hc : Configuration Y := ⟨Q.injective.comp hh.1.1,fun i => (Q.norm_map _).trans (hh.1.2 i)⟩
  have carry (i : Fin 7) : ∃ j, Y j = pair (Y i) :=
    pair_mem Y (by rw [show properPart Y = D2 from hQ]) ⟨i,rfl⟩
  let f : Fin 7 → Fin 7 := fun i => (carry i).choose
  have hs (i : Fin 7) : Y (f i) = pair (Y i) := (carry i).choose_spec
  apply no_seven_involution f
  · intro i;apply hc.1;rw [hs,hs,pair_twice]
  · intro i e;exact pair_ne _ (hc.2 i) ((hs i).symm.trans (congrArg Y e))

end
end Sphere.Proofs.M465Work


namespace Sphere.Proofs
namespace M465Class
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
open Classical Real
noncomputable section

private def B (i : Fin 3) : E := EuclideanSpace.single i (1:ℝ)

private lemma B_apply (i j : Fin 3) : (B i) j = if j=i then 1 else 0 := by
  simp [B, EuclideanSpace.single, Pi.single_apply]

private lemma B_norm (i : Fin 3) : ‖B i‖=1 := by
  simp [B]

private lemma ip (x y : E) : ⟪x,y⟫=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma inner_B (x : E) (i : Fin 3) : ⟪x,B i⟫=x i := by
  fin_cases i <;> simp [ip,B_apply]

private def half (i : Fin 3) (x : E) : E :=
  2 • (x i • B i) - x

private lemma half_apply (i j : Fin 3) (x : E) :
    half i x j = if j=i then x j else -x j := by
  by_cases h : j=i <;> simp [half,B_apply,h] <;> ring

private lemma standard_D2 : D2={id,half 0,half 1,half 2} := by
  have ha : turn 0 1 1 = id := by funext x;apply PiLp.ext;intro i;fin_cases i <;> simp [turn,xyz]
  have hb : turn 0 (-1) (-1) = half 0 := by funext x;apply PiLp.ext;intro i;fin_cases i <;> simp [turn,xyz,half_apply]
  have hc : turn π (-1) (-1) = half 1 := by funext x;apply PiLp.ext;intro i;fin_cases i <;> simp [turn,xyz,half_apply]
  have hd : turn π 1 1 = half 2 := by funext x;apply PiLp.ext;intro i;fin_cases i <;> simp [turn,xyz,half_apply]
  ext g
  change (∃ j : Fin 2, ∃ s, Sign s ∧ g=turn (j.val*π) s s) ↔
     g=id ∨ g=half 0 ∨ g=half 1 ∨ g=half 2
  constructor
  · rintro ⟨j,s,h,rfl⟩
    fin_cases j <;> rcases h with rfl|rfl <;> simp [ha,hb,hc,hd]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,1,Or.inl rfl,by simpa using ha.symm⟩
    · exact ⟨0,-1,Or.inr rfl,by simpa using hb.symm⟩
    · exact ⟨1,-1,Or.inr rfl,by simpa using hc.symm⟩
    · exact ⟨1,1,Or.inl rfl,by simpa using hd.symm⟩

private lemma half_mem (i : Fin 3) : half i ∈ D2 := by rw [standard_D2];fin_cases i <;> simp

private lemma nonidentity_half (i : Fin 3) : half i ≠ id := by
  intro e
  let j := if i=0 then (1 : Fin 3) else 0
  have hj : j ≠ i := by dsimp [j];split <;> omega
  have h := congrArg (fun x : E => x j) (congrFun e (B j))
  change half i (B j) j = (B j) j at h
  rw [half_apply,if_neg hj,B_apply,if_pos rfl] at h
  norm_num at h

private lemma preserve_half {X : Points n} (hg : properPart X=D2)
    (i : Fin 3) : Preserves X (half i) := by
  have h := half_mem i
  rw [←hg] at h
  obtain ⟨Q,hd,hh,hp⟩ := h
  exact hh ▸ hp

private lemma no_zero {X : Points n} (hc : Configuration X)
    (hg : properPart X=D2) (hn : ¬ hasOpposite X) (i : Fin n) (k : Fin 3) : X i k ≠ 0 := by
  intro hx
  have eq : half k (X i)=-X i := by
    apply PiLp.ext;intro j
    rw [half_apply]
    by_cases hj : j=k
    · subst j;simp [hx]
    · simp [hj]
  have hm : half k (X i) ∈ Set.range X := (preserve_half hg k) ▸
    Set.mem_image_of_mem (half k) ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hm
  rw [eq] at hj
  have hne : j ≠ i := by
    intro e
    subst j
    have h1 : (2 : ℝ) • X i=0 := by
      rw [two_smul]
      calc X i + X i = X i + (-X i) := congrArg (fun z => X i+z) hj
           _ = 0 := add_neg_cancel _
    have hz := (smul_eq_zero.mp h1).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
    have hu := hc.2 i
    simp [hz] at hu
  exact hn ⟨j,i,hne,hj⟩

private def D (U : O) := LinearMap.det U.toLinearEquiv.toLinearMap

private lemma det_sign (U : O) : D U=1 ∨ D U = -1 := by
  let b := EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)
  have h := b.det_to_matrix_orthonormalBasis_real (b.map U)
  have eq : b.toBasis.det (b.map U)=D U := by
    change b.toBasis.det (U.toLinearEquiv.toLinearMap ∘ b.toBasis)=_
    rw [b.toBasis.det_comp,b.toBasis.det_self,mul_one]
    rfl
  rwa [eq] at h

private lemma d_mul (U V : O) : D (U*V)=D U*D V :=
  LinearMap.det_comp U.toLinearEquiv.toLinearMap V.toLinearEquiv.toLinearMap

private lemma d_symm (U : O) : D U.symm=D U := by
  have eq : U*U.symm=1 := by apply LinearIsometryEquiv.ext;intro x;exact U.apply_symm_apply x
  have h := congrArg D eq
  rw [show D 1=1 from LinearMap.det_id] at h
  rcases det_sign U with e|e <;> rw [d_mul,e] at h <;> linarith

private lemma pres_mul {X : Points n} (U V : O) (hu : Preserves X U) (hv : Preserves X V) :
    Preserves X (U*V) := by
  change (fun x => U (V x)) '' Set.range X = _
  rw [← Set.image_image (U : E→E) (V : E→E) (Set.range X),hv,hu]

private lemma pres_symm {X : Points n} (U : O) (hu : Preserves X U) :
    Preserves X U.symm := by
  calc
    U.symm '' Set.range X = U.symm '' (U '' Set.range X) := congrArg (fun s => U.symm '' s) hu.symm
    _ = Set.range X := by
      rw [Set.image_image]
      simp [U.symm_apply_apply]

private lemma normalizes {X : Points n} (hg : properPart X=D2) (U : O) (hu : Preserves X U)
    (i : Fin 3) : ∃ j : Fin 3, ∀ x, U (half i x) = half j (U x) := by
  have hi := half_mem i
  rw [←hg] at hi
  obtain ⟨V,dv,hV,hp⟩ := hi
  have hp' : Preserves X V := hV ▸ hp
  let W := U*V*U.symm
  have hW : (W : E → E) ∈ properPart X := by
    refine ⟨W,?_,rfl,pres_mul _ _ (pres_mul _ _ hu hp') (pres_symm U hu)⟩
    change D W=1
    have d : D V=1 := dv
    rcases det_sign U with e|e <;> simp [W,d_mul,d_symm,d,e]
  rw [hg,standard_D2] at hW
  rcases (show (W : E→E)=id ∨ (W : E→E)=half 0 ∨ (W : E→E)=half 1 ∨ (W : E→E)=half 2 from hW) with t|t|t|t
  · exfalso
    apply nonidentity_half i
    funext x
    have q := congrFun t (U x)
    change U (V (U.symm (U x)))=U x at q
    rw [U.symm_apply_apply] at q
    rw [←hV] at q
    exact U.injective q
  · refine ⟨0,fun x => ?_⟩
    have q := congrFun t (U x)
    change U (V (U.symm (U x)))=half 0 (U x) at q
    rwa [U.symm_apply_apply,←hV] at q
  · refine ⟨1,fun x => ?_⟩
    have q := congrFun t (U x)
    change U (V (U.symm (U x)))=half 1 (U x) at q
    rwa [U.symm_apply_apply,←hV] at q
  · refine ⟨2,fun x => ?_⟩
    have q := congrFun t (U x)
    change U (V (U.symm (U x)))=half 2 (U x) at q
    rwa [U.symm_apply_apply,←hV] at q

private lemma signed_column {X : Points n} (hg : properPart X=D2) (U : O)
    (hu : Preserves X U) (i : Fin 3) : ∃ j, ∃ a : ℝ, (a=1 ∨ a= -1) ∧ U (B i)=a • B j := by
  obtain ⟨j,hj⟩ := normalizes hg U hu i
  have hh : half i (B i)=B i := by
    apply PiLp.ext;intro k;by_cases e : k=i <;> simp [half_apply,B_apply,e]
  have fix := hj (B i)
  rw [hh] at fix
  let a := U (B i) j
  have vec : U (B i)=a • B j := by
    apply PiLp.ext;intro k
    by_cases e : k=j
    · subst k;simp [B_apply,a]
    · have h := congrArg (fun v : E => v k) fix
      change U (B i) k = half j (U (B i)) k at h
      rw [half_apply,if_neg e] at h
      simp [B_apply,e];linarith
  have hn := (U.norm_map (B i)).trans (B_norm i)
  rw [vec,norm_smul,B_norm,norm_eq_abs,mul_one] at hn
  exact ⟨j,a,by simpa using abs_eq_abs.mp (show |a|=|(1 : ℝ)| by simpa using hn),vec⟩

private lemma columns {X : Points n} (hg : properPart X=D2) (U : O) (hu : Preserves X U) :
    ∃ (p : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ),
      (∀ i, Sign (a i)) ∧ ∀ i, U (B i)=a i • B (p i) := by
  choose p a ha hp using signed_column hg U hu
  have inj : Function.Injective p := by
    intro i j eq
    by_contra h
    have z := U.inner_map_map (B i) (B j)
    rw [hp,hp,real_inner_smul_left,real_inner_smul_right,eq,inner_B,B_apply,if_pos rfl,
      inner_B,B_apply,if_neg (Ne.symm h), mul_one] at z
    rcases ha i with t|t <;> rcases ha j with u|u <;> norm_num [t,u] at z
  exact ⟨Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩,a,ha,hp⟩

private lemma coord_of_col {U : O} {p : Equiv.Perm (Fin 3)} {a : Fin 3 → ℝ}
    (h : ∀ i, U (B i)=a i • B (p i)) (x : E) (i : Fin 3) :
    U x (p i) = a i * x i := by
  have hh := U.inner_map_map x (B i)
  rw [h,real_inner_smul_right,inner_B,inner_B] at hh
  have hn := U.norm_map (B i)
  rw [h,norm_smul,B_norm,B_norm,norm_eq_abs,mul_one] at hn
  have ht : a i * a i=1 := by
    have sh := congrArg (fun t : ℝ => t^2) hn
    simpa [sq_abs,pow_two] using sh
  calc
    U x (p i) = (a i*a i)*U x (p i) := by rw [ht,one_mul]
    _ = a i * x i := by rw [mul_assoc,hh]

private lemma column_injective {a b : ℝ} (ha : a ≠ 0) {i j : Fin 3}
    (e : a • B i=b • B j) : i=j := by
  by_contra h
  have z := congrArg (fun v : E => v i) e
  simp [B_apply,h] at z
  exact ha z

private lemma column_uniq {U : O} {p q : Equiv.Perm (Fin 3)} {a b : Fin 3→ℝ}
    (ha : ∀ i, Sign (a i))
    (h : ∀ i, U (B i)=a i • B (p i))
    (k : ∀ i, U (B i)=b i • B (q i)) : p=q := by
  apply Equiv.ext;intro i
  exact column_injective (by rcases ha i with hi|hi <;> simp [hi]) ((h i).symm.trans (k i))

private def perm_iso (p : Equiv.Perm (Fin 3)) : O := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

private lemma perm_apply (p : Equiv.Perm (Fin 3)) (x : E) (i : Fin 3) :
    perm_iso p x i = x (p.symm i) := rfl

private lemma perm_symm (p : Equiv.Perm (Fin 3)) : (perm_iso p).symm=perm_iso p.symm := by
  exact LinearIsometryEquiv.piLpCongrLeft_symm p

private lemma perm_B (p : Equiv.Perm (Fin 3)) (i : Fin 3) :
    perm_iso p (B i)=B (p i) := by
  apply PiLp.ext;intro j
  rw [perm_apply,B_apply,B_apply]
  have h : p.symm j=i ↔ j=p i := p.symm_apply_eq
  simp [h]

private lemma perm_half (p : Equiv.Perm (Fin 3)) (i : Fin 3) (x : E) :
    perm_iso p (half i x)= half (p i) (perm_iso p x) := by
  apply PiLp.ext;intro j
  rw [perm_apply,half_apply,half_apply]
  have h : p.symm j=i ↔ j=p i := p.symm_apply_eq
  simp [h,perm_apply]

private lemma half_col (i j : Fin 3) :
    half i (B j)= (if j=i then (1 : ℝ) else -1) • B j := by
  apply PiLp.ext;intro k
  by_cases hj : j=i
  · subst j;by_cases hk : k=i <;> simp [half_apply,B_apply,hk]
  · by_cases hk : k=j
    · subst k;simp [half_apply,B_apply,hj]
    · by_cases hk' : k=i <;> simp [half_apply,B_apply,hj,Ne.symm hj,hk,hk']

private lemma in_D2_axis (W : O) (hw : (W : E→E) ∈ D2) (i : Fin 3) :
    ∃ b : ℝ, W (B i) = b • B i := by
  rw [standard_D2] at hw
  rcases (show (W : E→E)=id ∨ (W : E→E)=half 0 ∨ (W : E→E)=half 1 ∨ (W : E→E)=half 2 from hw) with h|h|h|h
  · exact ⟨1,by rw [congrFun h];simp⟩
  · exact ⟨_,(congrFun h (B i)).trans (half_col 0 i)⟩
  · exact ⟨_,(congrFun h (B i)).trans (half_col 1 i)⟩
  · exact ⟨_,(congrFun h (B i)).trans (half_col 2 i)⟩

private lemma axis_involution {X : Points n} (hg : properPart X=D2) (U : O)
    (hu : Preserves X U) (hd : D U = -1) (p : Equiv.Perm (Fin 3)) (a : Fin 3→ℝ)
    (ha : ∀ i, Sign (a i)) (h : ∀ i, U (B i)=a i • B (p i)) :
    p*p=1 := by
  have hm : ((U*U : O) : E→E) ∈ D2 := by
    rw [←hg]
    exact ⟨_,by change D (U*U)=1;rw [d_mul,hd];norm_num,rfl,pres_mul _ _ hu hu⟩
  apply Equiv.ext;intro i
  change p (p i)=i
  obtain ⟨b,hb⟩ := in_D2_axis _ hm i
  change U (U (B i)) = _ at hb
  rw [h,map_smul,h,smul_smul] at hb
  have nz (j : Fin 3) : a j ≠ 0 := by rcases ha j with e|e <;> simp [e]
  exact column_injective (mul_ne_zero (nz i) (nz (p i))) hb

private lemma det_cols_special {U : O} {p : Equiv.Perm (Fin 3)} {a : Fin 3→ℝ}
    (h : ∀ i, U (B i)=a i • B (p i)) :
    (p=1 → D U=a 0*a 1*a 2) ∧ (p=Equiv.swap 0 1 → D U= -(a 0*a 1*a 2)) := by
  classical
  let b := (EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)).toBasis
  let F := U.toLinearEquiv.toLinearMap
  let M := F.toMatrix b b
  have repr (x : E) (i : Fin 3) : b.repr x i = x i := rfl
  have hb (i : Fin 3) : b i = B i := by simp [b,B,EuclideanSpace.basisFun_apply]
  have entry (i j : Fin 3) : M i j = a j * (if i=p j then 1 else 0) := by
    rw [show M i j = _ from LinearMap.toMatrix_apply b b F i j]
    change b.repr (U (b j)) i = _
    rw [hb,h,repr]
    simp [B_apply]
  have detE : D U = M.det := (LinearMap.det_toMatrix b F).symm
  have e0 : Equiv.swap (0:Fin 3) 1 0=1 := by decide
  have e1 : Equiv.swap (0:Fin 3) 1 1=0 := by decide
  have e2 : Equiv.swap (0:Fin 3) 1 2=2 := by decide
  constructor
  · rintro rfl
    rw [detE,Matrix.det_fin_three]
    simp [entry]
  · intro hP
    have et (i j : Fin 3) :
        M i j = a j * (if i=Equiv.swap (0:Fin 3) 1 j then 1 else 0) := by
      simpa only [hP] using entry i j
    have m00 : M 0 0=0 := by simpa [e0] using et 0 0
    have m01 : M 0 1=a 1 := by simpa [e1] using et 0 1
    have m02 : M 0 2=0 := by simpa [e2] using et 0 2
    have m10 : M 1 0=a 0 := by simpa [e0] using et 1 0
    have m11 : M 1 1=0 := by simpa [e1] using et 1 1
    have m12 : M 1 2=0 := by simpa [e2] using et 1 2
    have m20 : M 2 0=0 := by simpa [e0] using et 2 0
    have m21 : M 2 1=0 := by simpa [e1] using et 2 1
    have m22 : M 2 2=a 2 := by simpa [e2] using et 2 2
    rw [detE,Matrix.det_fin_three,m00,m01,m02,m10,m11,m12,m20,m21,m22]
    ring


private lemma conj_pres {X : Points n} {U : O} (h : Preserves X U) (P : O) :
    Preserves (fun i => P (X i)) (P*U*P.symm) := by
  change (P*U*P.symm : O) '' _ = _
  have r : Set.range (fun i => P (X i))=P '' Set.range X := Set.range_comp P X
  rw [r,Set.image_image]
  have eq : (fun x => (P*U*P.symm) (P x)) = fun x => P (U x) := by
    funext x
    change P (U (P.symm (P x)))=_
    rw [P.symm_apply_apply]
  rw [eq,← Set.image_image (P : E→E) (U : E→E) (Set.range X),h]

private lemma conj_inv_pres {X : Points n} (P U : O) (h : Preserves (fun i => P (X i)) U) :
    Preserves X (P.symm*U*P) := by
  have t := conj_pres h P.symm
  simpa only [P.symm_apply_apply,P.symm_symm] using t

private lemma d_conj (P U : O) : D (P*U*P.symm)=D U := by
  rcases det_sign P with e|e <;> simp [d_mul,d_symm,e]

private lemma conjugate_proper {X : Points n} (h : properPart X=D2)
    (q : Equiv.Perm (Fin 3)) : properPart (fun i => perm_iso q (X i))=D2 := by
  let P := perm_iso q
  have cov (q : Equiv.Perm (Fin 3)) (U : O) (hu : (U : E→E) ∈ D2) :
      ((perm_iso q*U*(perm_iso q).symm : O) : E→E) ∈ D2 := by
    rw [standard_D2] at hu
    rcases (show (U : E→E)=id ∨ (U : E→E)=half 0 ∨ (U : E→E)=half 1 ∨ (U : E→E)=half 2 from hu) with he|he|he|he
    · have eq : ((perm_iso q*U*(perm_iso q).symm : O) : E→E)=id := by
        funext x
        change perm_iso q (U ((perm_iso q).symm x))=x
        rw [congrFun he];exact (perm_iso q).apply_symm_apply x
      rw [eq,standard_D2];simp
    all_goals
      have hf (i : Fin 3) (t : (U : E→E)=half i) :
          ((perm_iso q*U*(perm_iso q).symm : O) : E→E) = half (q i) := by
        funext x
        change perm_iso q (U ((perm_iso q).symm x))=_
        rw [congrFun t,perm_half,(perm_iso q).apply_symm_apply]
      rw [hf _ he];exact half_mem _
  ext g
  constructor
  · rintro ⟨U,hd,rfl,hu⟩
    let W := P.symm*U*P
    have wmem : (W : E→E) ∈ D2 := by
      rw [←h]
      refine ⟨W,?_,rfl,conj_inv_pres P U hu⟩
      change D W=1
      have dog : D U=1 := hd
      rcases det_sign P with e|e <;> simp [W,d_mul,d_symm,e,dog]
    have back := cov q W wmem
    have eq : ((P*W*P.symm : O) : E→E)=U := by
      funext x
      change P (P.symm (U (P (P.symm x)))) = _
      rw [P.apply_symm_apply,P.apply_symm_apply]
    change ((P*W*P.symm : O) : E→E) ∈ D2 at back
    rwa [eq] at back
  · intro hg
    have eq : ∃ (u : E→E), u ∈ D2 ∧
        (fun x => P (u (P.symm x)))=g := by
      rw [standard_D2] at hg
      rcases (show g=id ∨ g=half 0 ∨ g=half 1 ∨ g=half 2 from hg) with rfl|rfl|rfl|rfl
      · refine ⟨id,by rw [standard_D2];simp,?_⟩
        funext x;exact P.apply_symm_apply x
      · refine ⟨half (q.symm 0),half_mem _,?_⟩
        funext x;exact (perm_half q _ _).trans (by rw [P.apply_symm_apply,q.apply_symm_apply])
      · refine ⟨half (q.symm 1),half_mem _,?_⟩
        funext x;exact (perm_half q _ _).trans (by rw [P.apply_symm_apply,q.apply_symm_apply])
      · refine ⟨half (q.symm 2),half_mem _,?_⟩
        funext x;exact (perm_half q _ _).trans (by rw [P.apply_symm_apply,q.apply_symm_apply])
    obtain ⟨u,hum,he⟩ := eq
    rw [←h] at hum
    obtain ⟨U,hd,hr,hu⟩ := hum
    have e : g=((P*U*P.symm : O) : E→E) := by
      rw [hr] at he
      exact he.symm
    rw [e]
    refine ⟨P*U*P.symm,?_,rfl,conj_pres (hr ▸ hu) P⟩
    change D (P*U*P.symm)=1
    rw [d_conj];exact hd

private lemma conj_cols {U : O} {p : Equiv.Perm (Fin 3)} {a : Fin 3→ℝ}
    (h : ∀ i, U (B i)=a i • B (p i)) (q : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (perm_iso q*U*(perm_iso q).symm) (B i) =
      a (q.symm i) • B ((q*p*q⁻¹) i) := by
  change perm_iso q (U ((perm_iso q).symm (B i))) = _
  rw [perm_symm,perm_B,h,map_smul,perm_B]
  rfl

private lemma perm_dichotomy (p : Equiv.Perm (Fin 3)) (h : p*p=1) :
    p=1 ∨ ∃ q : Equiv.Perm (Fin 3), q*p*q⁻¹=Equiv.swap 0 1 := by
  revert p
  decide

private def oddSwap (a b c : ℝ) (x : E) : E := xyz (b*x 1) (a*x 0) (c*x 2)

private lemma swap_form {U : O} {a : Fin 3→ℝ} (hc : ∀ i, U (B i)=a i • B ((Equiv.swap 0 1) i)) :
    (U : E→E) = oddSwap (a 0) (a 1) (a 2) := by
  have e0 : Equiv.swap (0:Fin 3) 1 0=1 := by decide
  have e1 : Equiv.swap (0:Fin 3) 1 1=0 := by decide
  have e2 : Equiv.swap (0:Fin 3) 1 2=2 := by decide
  funext x
  apply PiLp.ext
  intro i
  have h0 := coord_of_col hc x 0
  have h1 := coord_of_col hc x 1
  have h2 := coord_of_col hc x 2
  fin_cases i <;> simp_all [oddSwap,xyz]

private lemma sign_triples {a b c : ℝ} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (h : a*b*c=1) :
    (a=1 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b= -1 ∧ c= -1) ∨
    (a= -1 ∧ b=1 ∧ c= -1) ∨ (a= -1 ∧ b= -1 ∧ c=1) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    first | (norm_num at h; done) | norm_num

private lemma diagonal_neg_half {U : O} {a : Fin 3→ℝ} (ha : ∀ i, Sign (a i))
    (hc : ∀ i, U (B i)=a i • B i) (h : a 0*a 1*a 2= -1) :
    (fun x => -(U x)) ∈ D2 := by
  have hh := sign_triples (a := -(a 0)) (b := -(a 1)) (c := -(a 2))
    (by rcases ha 0 with e|e <;> simp [e,Sign])
    (by rcases ha 1 with e|e <;> simp [e,Sign])
    (by rcases ha 2 with e|e <;> simp [e,Sign]) (by linarith)
  have coord (x : E) (i : Fin 3) : U x i=a i*x i := @coord_of_col U 1 a hc x i
  rw [standard_D2]
  change (fun x => -(U x))=id ∨ (fun x => -(U x))=half 0 ∨
      (fun x => -(U x))=half 1 ∨ (fun x => -(U x))=half 2
  rcases hh with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · left;funext x;apply PiLp.ext;intro i
    have A : a 0 = -1 := by linarith
    have B : a 1 = -1 := by linarith
    have C : a 2 = -1 := by linarith
    fin_cases i <;> simp [coord,A,B,C]
  · right;left;funext x;apply PiLp.ext;intro i
    have A : a 0 = -1 := by linarith
    have B : a 1 = 1 := by linarith
    have C : a 2 = 1 := by linarith
    fin_cases i <;> simp [coord,half_apply,A,B,C]
  · right;right;left;funext x;apply PiLp.ext;intro i
    have A : a 0 = 1 := by linarith
    have B : a 1 = -1 := by linarith
    have C : a 2 = 1 := by linarith
    fin_cases i <;> simp [coord,half_apply,A,B,C]
  · right;right;right;funext x;apply PiLp.ext;intro i
    have A : a 0 = 1 := by linarith
    have B : a 1 = 1 := by linarith
    have C : a 2 = -1 := by linarith
    fin_cases i <;> simp [coord,half_apply,A,B,C]

private lemma no_neg_diagonal {X : Points 8} (hg : properPart X=D2)
    (hc : Configuration X) (hn : ¬hasOpposite X) (U : O) (hu : Preserves X U)
    (hd : D U= -1) {a : Fin 3→ℝ} (ha : ∀ i, Sign (a i))
    (hh : ∀ i, U (B i)=a i • B i) : False := by
  have prod : a 0*a 1*a 2= -1 := ( (det_cols_special (p := 1) hh).1 rfl).symm.trans hd
  have negm := diagonal_neg_half ha hh prod
  rw [←hg] at negm
  obtain ⟨V,dv,hV,hp⟩ := negm
  have p' : Preserves X V := hV ▸ hp
  have p2 := pres_mul _ _ p' (pres_symm U hu)
  have e : ((V*U.symm : O) : E→E) = fun x => -x := by
    funext x
    change V (U.symm x) = _
    rw [← congrFun hV, U.apply_symm_apply]
  rw [e] at p2
  have hm : -(X 0) ∈ Set.range X := p2 ▸ Set.mem_image_of_mem (fun x : E => -x) ⟨0,rfl⟩
  obtain ⟨j,hj⟩ := hm
  apply hn
  refine ⟨j,0,?_,hj⟩
  rintro rfl
  have q := congrArg (fun x : E => x 0) hj
  have z : X 0 0=0 := by change X 0 0 = -(X 0 0) at q;linarith
  exact no_zero hc hg hn 0 0 z

private def StdImproper : Set (E→E) :=
  {oddSwap 1 1 1,oddSwap 1 (-1) (-1),oddSwap (-1) 1 (-1),oddSwap (-1) (-1) 1}

private lemma swap_mem {U : O} (hd : D U= -1) {a : Fin 3→ℝ} (ha : ∀ i, Sign (a i))
    (h : ∀ i, U (B i)=a i • B (Equiv.swap 0 1 i)) : (U : E→E) ∈ StdImproper := by
  have prod := (det_cols_special h).2 rfl
  rw [hd] at prod
  have hp : a 0*a 1*a 2=1 := by linarith
  rw [swap_form h]
  rcases sign_triples (ha 0) (ha 1) (ha 2) hp with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩ <;>
    simp [e,f,g,StdImproper]

private lemma all_swaps {X : Points n} (hg : properPart X=D2) {U : O}
    (hu : Preserves X U) (dU : D U= -1) (h : (U : E→E) ∈ StdImproper) :
    FullGroup X = D2 ∪ StdImproper := by
  have table : ∀ (v w : E→E), v∈StdImproper → w∈StdImproper →
      ∃ d∈D2, ∀ x, w x=d (v x) := by
    intro v w hv hw
    simp only [StdImproper,Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
    rcases hv with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl
    all_goals
      first
      | exact ⟨id,by rw [standard_D2];simp,fun _ => rfl⟩
      | refine ⟨half 0,half_mem 0,?_⟩;intro x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [oddSwap,xyz,half_apply] <;> done
      | refine ⟨half 1,half_mem 1,?_⟩;intro x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [oddSwap,xyz,half_apply] <;> done
      | refine ⟨half 2,half_mem 2,?_⟩;intro x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [oddSwap,xyz,half_apply] <;> done
  have copies (g : E→E) (hm : g∈StdImproper) : g∈FullGroup X := by
    obtain ⟨d,dm,hp⟩ := table _ _ h hm
    rw [←hg] at dm
    obtain ⟨V,hv,he,hp'⟩ := dm
    have t : Preserves X V := he ▸ hp'
    have eq : ((V*U : O) : E→E) = g := by
      funext x
      change V (U x)=_
      rw [← congrFun he, hp]
    exact ⟨⟨_,eq⟩,by rw [←eq];exact pres_mul _ _ t hu⟩
  have covers : ∀ d∈D2, ∀ v∈StdImproper, d ∘ v∈StdImproper := by
    intro d hd v hv
    simp only [standard_D2,Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    simp only [StdImproper,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hd with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl
    all_goals
      simp only [StdImproper,Set.mem_insert_iff,Set.mem_singleton_iff]
      first
      | left;funext x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [Function.comp_apply,oddSwap,xyz,half_apply] <;> done
      | right;left;funext x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [Function.comp_apply,oddSwap,xyz,half_apply] <;> done
      | right;right;left;funext x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [Function.comp_apply,oddSwap,xyz,half_apply] <;> done
      | right;right;right;funext x;apply PiLp.ext;intro i;fin_cases i <;> norm_num [Function.comp_apply,oddSwap,xyz,half_apply] <;> done
  ext g
  constructor
  · rintro ⟨⟨V,rfl⟩,hv⟩
    rcases det_sign V with dv|dv
    · left;rw [←hg];exact ⟨V,dv,rfl,hv⟩
    · right
      let W := V*U.symm
      have wm : (W : E→E) ∈ D2 := by
        rw [←hg]
        refine ⟨W,?_,rfl,pres_mul _ _ hv (pres_symm U hu)⟩
        change D W=1
        simp [W,d_mul,d_symm,dU,dv]
      have eq : (V : E→E) = (W : E→E) ∘ (U : E→E) := by
        funext x
        change V x=V (U.symm (U x))
        rw [U.symm_apply_apply]
      rw [eq];exact covers _ wm _ h
  · rintro (hm|hm)
    · rw [←hg] at hm
      obtain ⟨U,_,h,hs⟩ := hm
      exact ⟨⟨U,h.symm⟩,hs⟩
    · exact copies _ hm

private lemma conj_group {X : Points n} (P : O) :
    FullGroup (fun i => P (X i)) = (fun (g : E→E) x => P (g (P.symm x))) '' FullGroup X := by
  ext g
  constructor
  · rintro ⟨⟨U,rfl⟩,hp⟩
    refine ⟨(P.symm*U*P : O),⟨⟨_,rfl⟩,conj_inv_pres P U hp⟩,?_⟩
    funext x
    change P (P.symm (U (P (P.symm x))))=_
    rw [P.apply_symm_apply,P.apply_symm_apply]
  · rintro ⟨v,⟨⟨U,rfl⟩,hp⟩,rfl⟩
    exact ⟨⟨P*U*P.symm,rfl⟩,conj_pres hp P⟩

private lemma conj_proper_general {X : Points n} (P : O) :
    properPart (fun i => P (X i)) = (fun (g : E→E) x => P (g (P.symm x))) '' properPart X := by
  ext g
  constructor
  · rintro ⟨U,hd,rfl,hp⟩
    refine ⟨(P.symm*U*P : O),⟨P.symm*U*P,?_,rfl,conj_inv_pres P U hp⟩,?_⟩
    · change D (P.symm*U*P)=1
      have hu : D U=1 := hd
      rcases det_sign P with h|h <;> simp [d_mul,d_symm,hu,h]
    · funext x
      change P (P.symm (U (P (P.symm x))))=_
      rw [P.apply_symm_apply,P.apply_symm_apply]
  · rintro ⟨v,⟨U,hd,rfl,hp⟩,rfl⟩
    exact ⟨P*U*P.symm,show D (P*U*P.symm)=1 from (d_conj P U).trans hd,rfl,conj_pres hp P⟩

private lemma conj_inj (P : O) :
    Function.Injective (fun (g : E→E) (x : E) => P (g (P.symm x))) := by
  intro f g h;funext x;apply P.injective
  have hp := congrFun h (P x)
  simpa only [P.symm_apply_apply] using hp

private lemma move_count {X : Points n} (P : O) :
    (properPart (fun i => P (X i))).ncard = (properPart X).ncard := by
  rw [conj_proper_general]
  exact Set.ncard_image_of_injective _ (conj_inj P)

private lemma rewrite_std (G : Set (E→E)) {X : Points n} (U : O)
    (h : FullGroup X=G) {x : E} :
    orbit (FullGroup (fun i => U (X i))) (U x) = U '' orbit G x := by
  rw [conj_group U,h]
  ext y
  constructor
  · rintro ⟨g,⟨f,hf,rfl⟩,rfl⟩
    refine ⟨f x,⟨f,hf,rfl⟩,?_⟩
    simp
  · rintro ⟨z,⟨f,hf,rfl⟩,rfl⟩
    refine ⟨fun a => U (f (U.symm a)),⟨f,hf,rfl⟩,?_⟩
    simp

private lemma transport_sizes {X : Points n} (U : O) {L : List ℕ}
    (h : OrbitSizes (fun i => U (X i)) (FullGroup (fun i => U (X i))) L) :
    OrbitSizes X (FullGroup X) L := by
  obtain ⟨p,hp,h⟩ := h
  have aa (i : Fin L.length) : U.symm (p i) ∈ Set.range X := by
    obtain ⟨j,hj⟩ := (hp i).1
    exact ⟨j,by rw [←hj];simp⟩
  have iv (i : Fin L.length) (x : E) :
      U x ∈ orbit (FullGroup (fun i => U (X i))) (p i) ↔
      x ∈ orbit (FullGroup X) (U.symm (p i)) := by
    have e := rewrite_std (FullGroup X) U rfl (x := U.symm (p i))
    rw [U.apply_symm_apply] at e
    rw [e]
    constructor
    · rintro ⟨y,hy,he⟩;exact (U.injective he) ▸ hy
    · intro hh;exact ⟨x,hh,rfl⟩
  refine ⟨fun i => U.symm (p i),fun i => ⟨aa i,?_⟩,?_⟩
  · have e := rewrite_std (FullGroup X) U rfl (x := U.symm (p i))
    rw [U.apply_symm_apply] at e
    have ed := congrArg Set.ncard e
    rw [Set.ncard_image_of_injective _ U.injective] at ed
    exact ed.symm.trans (hp i).2
  · intro x hx
    obtain ⟨i,hi,hu⟩ := h (U x) (by obtain ⟨j,rfl⟩ := hx;exact ⟨j,rfl⟩)
    exact ⟨i,(iv i x).mp hi,fun j hj => hu j ((iv j x).mpr hj)⟩

private def prodPoint (x : E) := x 0*x 1*x 2

private lemma product_perm (p : Equiv.Perm (Fin 3)) (x : E) : prodPoint (perm_iso p x)=prodPoint x := by
  have e : (∏ i : Fin 3, perm_iso p x i) = ∏ i : Fin 3, x i :=
    Fintype.prod_equiv p.symm _ _ (fun i => perm_apply p x i)
  simpa [prodPoint, Fin.prod_univ_succ,mul_assoc] using e

private lemma product_half (g : E→E) (h : g∈D2) (x : E) :
    prodPoint (g x)=prodPoint x := by
  simp only [standard_D2,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [prodPoint,half_apply]

private lemma product_swap (g : E→E) (h : g∈StdImproper) (x : E) :
    prodPoint (g x)=prodPoint x := by
  simp only [StdImproper,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl
  · change ((1:ℝ)*x 1)*(1*x 0)*(1*x 2)=x 0*x 1*x 2;ring
  · change ((-1:ℝ)*x 1)*(1*x 0)*((-1)*x 2)=x 0*x 1*x 2;ring
  · change ((1:ℝ)*x 1)*((-1)*x 0)*((-1)*x 2)=x 0*x 1*x 2;ring
  · change ((-1:ℝ)*x 1)*((-1)*x 0)*(1*x 2)=x 0*x 1*x 2;ring


private lemma classify_in_frame {X : Points 8} (hg : properPart X=D2)
    (hc : Configuration X) (hn : ¬hasOpposite X) :
    FullGroup X=D2 ∨ ∃ p : Equiv.Perm (Fin 3),
      FullGroup (fun i => perm_iso p (X i))=D2 ∪ StdImproper := by
  classical
  by_cases ht : ∃ U : O, Preserves X U ∧ D U = -1
  · obtain ⟨U,hu,hd⟩ := ht
    obtain ⟨p,a,hs,hp⟩ := columns hg U hu
    rcases perm_dichotomy p (axis_involution hg U hu hd p a hs hp) with p0|⟨q,hq⟩
    · exact (no_neg_diagonal hg hc hn U hu hd hs (by simpa [p0] using hp)).elim
    · right
      let P := perm_iso q
      let V := P*U*P.symm
      have t : Preserves (fun i => P (X i)) V := conj_pres hu P
      have dV : D V = -1 := (d_conj P U).trans hd
      have col (i : Fin 3) : V (B i)=a (q.symm i) • B (Equiv.swap 0 1 i) := by
        simpa only [hq] using conj_cols hp q i
      exact ⟨q,all_swaps (conjugate_proper hg q) t dV (swap_mem dV (fun i => hs (q.symm i)) col)⟩
  · left
    ext g
    constructor
    · rintro ⟨⟨U,rfl⟩,hp⟩
      rcases det_sign U with h|h
      · rw [←hg];exact ⟨U,h,rfl,hp⟩
      · exact (ht ⟨U,hp,h⟩).elim
    · intro h
      rw [←hg] at h
      obtain ⟨U,_,e,hp⟩ := h
      exact ⟨⟨U,e.symm⟩,hp⟩

private lemma classify_pres_prod {X : Points 8} (h : FullGroup X=D2 ∨
      ∃ p : Equiv.Perm (Fin 3), FullGroup (fun i => perm_iso p (X i))=D2 ∪ StdImproper)
    (g : E→E) (hg : g∈FullGroup X) (x : E) : prodPoint (g x)=prodPoint x := by
  rcases h with h|⟨p,hp⟩
  · exact product_half _ (h ▸ hg) x
  · let P := perm_iso p
    let f := fun y => P (g (P.symm y))
    have hmem : f∈FullGroup (fun i => P (X i)) := by rw [conj_group];exact ⟨g,hg,rfl⟩
    rw [show FullGroup (fun i => P (X i)) = _ from hp] at hmem
    have eq := hmem.elim (fun t => product_half f t (P x)) (fun t => product_swap f t (P x))
    dsimp [f] at eq
    rw [P.symm_apply_apply] at eq
    change prodPoint (perm_iso p (g x)) = prodPoint (perm_iso p x) at eq
    rw [product_perm,product_perm] at eq
    exact eq

private lemma D2_in_group (a b : Fin 3→ℝ) {X : Points n}
    (h : Set.range X = signedGroup a 1 ∪ signedGroup b (-1)) : D2 ⊆ properPart X := by
  -- The four even sign changes preserve each sign class.
  have maps (d : Fin 3→ℝ) (s : ℝ) (k : Fin 3) {x : E} (hx : x∈signedGroup d s) :
      half k x ∈ signedGroup d s := by
    obtain ⟨ε,hs,hp,he⟩ := hx
    let u : Fin 3→ℝ := fun i => (if i=k then 1 else -1)*ε i
    refine ⟨u,?_,?_,?_⟩
    · intro i
      by_cases e : i=k
      · simpa [u,e] using hs k
      · rcases hs i with hh|hh <;> simp [u,e,hh,Sign]
    · have ee : ∏ i, (if i=k then (1:ℝ) else -1)=1 := by
        fin_cases k <;> norm_num [Fin.prod_univ_succ]
      simp only [u,Finset.prod_mul_distrib,ee,one_mul,hp]
    · intro i
      rw [half_apply,he]
      by_cases e : i=k <;> simp [u,e]
  have perm (k : Fin 3) : Preserves X (half k) := by
    rw [Preserves,h]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.elim (fun z => Or.inl (maps a 1 k z)) (fun z => Or.inr (maps b (-1) k z))
    · intro hx
      refine ⟨half k x,hx.elim (fun z => Or.inl (maps a 1 k z)) (fun z => Or.inr (maps b (-1) k z)),?_⟩
      apply PiLp.ext;intro j;rw [half_apply,half_apply];split <;> simp_all
  let make (k : Fin 3) : O := {
    toFun := half k
    invFun := half k
    left_inv x := by apply PiLp.ext;intro j;rw [half_apply,half_apply];split <;> simp_all
    right_inv x := by apply PiLp.ext;intro j;rw [half_apply,half_apply];split <;> simp_all
    map_add' x y := by
      apply PiLp.ext;intro i
      rw [half_apply]
      by_cases e : i=k <;> simp [half_apply,e] <;> ring
    map_smul' r x := by
      apply PiLp.ext;intro i
      rw [half_apply]
      by_cases e : i=k <;> simp [half_apply,e]
    norm_map' x := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
      change half k x 0 * half k x 0 + half k x 1 * half k x 1 +
        half k x 2 * half k x 2 = x 0*x 0+x 1*x 1+x 2*x 2
      fin_cases k <;> norm_num [half_apply] <;> ring
  }
  have d (k : Fin 3) : D (make k)=1 := by
    let a : Fin 3→ℝ := fun i => if i=k then 1 else -1
    have h : ∀ i, (make k) (B i)=a i • B ((1 : Equiv.Perm (Fin 3)) i) :=
      half_col k
    rw [(det_cols_special h).1 rfl]
    fin_cases k <;> norm_num [a]
  intro g hg
  simp only [standard_D2,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact ⟨1,LinearMap.det_id,rfl,by simp [Preserves]⟩
  · exact ⟨make 0,d 0,rfl,perm 0⟩
  · exact ⟨make 1,d 1,rfl,perm 1⟩
  · exact ⟨make 2,d 2,rfl,perm 2⟩

private lemma D2_size (x : E) (h : ∀ i : Fin 3, x i ≠ 0) : (orbit D2 x).ncard=4 := by
  have xx : orbit D2 x={x,half 0 x,half 1 x,half 2 x} := by
    rw [standard_D2]
    ext y
    simp only [orbit,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨g,gg,rfl⟩;rcases gg with rfl|rfl|rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨id,by simp,rfl⟩
      · exact ⟨half 0,by simp,rfl⟩
      · exact ⟨half 1,by simp,rfl⟩
      · exact ⟨half 2,by simp,rfl⟩
  have diff (i : Fin 3) (p q : E) (H : p i = x i) (K : q i = -x i) : p ≠ q := by
    intro eq
    have e := congrArg (fun v : E => v i) eq
    rw [H,K] at e
    exact h i (by linarith)
  have x0 : x≠half 0 x := diff 1 _ _ rfl (by simp [half_apply])
  have x1 : x≠half 1 x := diff 0 _ _ rfl (by simp [half_apply])
  have x2 : x≠half 2 x := diff 0 _ _ rfl (by simp [half_apply])
  have e01 : half 0 x≠half 1 x := diff 0 _ _ (by simp [half_apply]) (by simp [half_apply])
  have e02 : half 0 x≠half 2 x := diff 0 _ _ (by simp [half_apply]) (by simp [half_apply])
  have e12 : half 1 x≠half 2 x := diff 1 _ _ (by simp [half_apply]) (by simp [half_apply])
  rw [xx,Set.ncard_insert_of_notMem (by simp [x0,x1,x2]) (by simp),
    Set.ncard_insert_of_notMem (by simp [e01,e02]) (by simp),
    Set.ncard_insert_of_notMem (by simp [e12]) (by simp)]
  simp

private def plus (a : Fin 3→ℝ) : E := xyz (√(a 0)) (√(a 1)) (√(a 2))
private def minus (b : Fin 3→ℝ) : E := xyz (-√(b 0)) (-√(b 1)) (-√(b 2))

private lemma plus_coord (a : Fin 3→ℝ) (i : Fin 3) : plus a i=√(a i) := by fin_cases i <;> rfl
private lemma minus_coord (a : Fin 3→ℝ) (i : Fin 3) : minus a i= -√(a i) := by fin_cases i <;> rfl

private lemma plus_mem (a : Fin 3→ℝ) : plus a ∈ signedGroup a 1 :=
  ⟨fun _ => 1,fun _ => Or.inl rfl,by simp,fun i => by simp [plus_coord]⟩
private lemma minus_mem (a : Fin 3→ℝ) : minus a ∈ signedGroup a (-1) :=
  ⟨fun _ => -1,fun _ => Or.inr rfl,by norm_num [Fin.prod_univ_succ],fun i => by simp [minus_coord]⟩

private lemma orbit_key (a : Fin 3→ℝ) (x : E) (h : x∈signedGroup a 1) :
    x∈orbit D2 (plus a) := by
  obtain ⟨ε,hs,hp,he⟩ := h
  have hr : ε 0*ε 1*ε 2=1 := by simpa [Fin.prod_univ_succ,mul_assoc] using hp
  have pick (i : Fin 3) : x i=ε i*(plus a i) := by rw [he,plus_coord]
  rcases sign_triples (hs 0) (hs 1) (hs 2) hr with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · refine ⟨id,by rw [standard_D2];simp,?_⟩
    apply PiLp.ext;intro i;fin_cases i <;> simp [pick,e,f,g]
  · refine ⟨half 0,half_mem 0,?_⟩
    apply PiLp.ext;intro i;fin_cases i <;> simp [half_apply,pick,e,f,g]
  · refine ⟨half 1,half_mem 1,?_⟩
    apply PiLp.ext;intro i;fin_cases i <;> simp [half_apply,pick,e,f,g]
  · refine ⟨half 2,half_mem 2,?_⟩
    apply PiLp.ext;intro i;fin_cases i <;> simp [half_apply,pick,e,f,g]

private lemma orbit_key_neg (a : Fin 3→ℝ) (x : E) (h : x∈signedGroup a (-1)) :
    x∈orbit D2 (minus a) := by
  obtain ⟨ε,hs,hp,he⟩ := h
  have pos : -x∈signedGroup a 1 := by
    refine ⟨fun i => -ε i,fun i => ?_,?_,?_⟩
    · rcases hs i with e|e <;> simp [e,Sign]
    · have h : ε 0*(ε 1*ε 2)= -1 := by simpa [Fin.prod_univ_succ] using hp
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change (-ε 0)*((-ε 1)*(-ε 2))=1
      linarith
    · intro i
      change -(x i)=_
      rw [he];ring
  obtain ⟨g,hg,hx⟩ := orbit_key a (-x) pos
  refine ⟨g,hg,?_⟩
  have eq : minus a = -plus a := by
    apply PiLp.ext;intro i;rw [minus_coord];simp [plus_coord]
  have lg : g (-(plus a))= -(g (plus a)) := by
    simp only [standard_D2,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · rfl
    all_goals
      apply PiLp.ext;intro i
      rw [half_apply]
      simp only [PiLp.neg_apply]
      rw [half_apply]
      split <;> simp
  rw [eq,lg,hx,neg_neg]

private lemma class_prod {a : Fin 3→ℝ} (ha : ∀ i, 0<a i) {s : ℝ} {x : E}
    (h : x∈signedGroup a s) :
    prodPoint x = s * (√(a 0)*√(a 1)*√(a 2)) := by
  obtain ⟨ε,_,hp,he⟩ := h
  have hr : ε 0*ε 1*ε 2=s := by simpa [Fin.prod_univ_succ,mul_assoc] using hp
  unfold prodPoint
  rw [he,he,he,←hr]
  ring

private lemma exact_orbits {X : Points 8} (a b : Fin 3→ℝ)
    (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (hx : Set.range X = signedGroup a 1 ∪ signedGroup b (-1))
    (hg : properPart X=D2)
    (hp : ∀ g∈FullGroup X, ∀ x, prodPoint (g x)=prodPoint x) :
    OrbitSizes X (FullGroup X) [4,4] := by
  have za : 0 < √(a 0)*√(a 1)*√(a 2) := mul_pos (mul_pos (Real.sqrt_pos.2 (ha 0)) (Real.sqrt_pos.2 (ha 1))) (Real.sqrt_pos.2 (ha 2))
  have zb : 0 < √(b 0)*√(b 1)*√(b 2) := mul_pos (mul_pos (Real.sqrt_pos.2 (hb 0)) (Real.sqrt_pos.2 (hb 1))) (Real.sqrt_pos.2 (hb 2))
  have ppos : 0<prodPoint (plus a) := by rw [class_prod ha (plus_mem a)];simpa using za
  have nneg : prodPoint (minus b)<0 := by rw [class_prod hb (minus_mem b)];linarith
  have sub : D2 ⊆ FullGroup X := by
    intro g hm;rw [←hg] at hm
    obtain ⟨U,d,e,h⟩ := hm
    exact ⟨⟨U,e.symm⟩,h⟩
  have pp : orbit (FullGroup X) (plus a)=orbit D2 (plus a) := by
    ext y;constructor
    · rintro ⟨g,he,rfl⟩
      have t : g (plus a) ∈ Set.range X := he.2 ▸ Set.mem_image_of_mem g (by rw [hx];exact Or.inl (plus_mem a))
      rw [hx] at t
      rcases t with t|t
      · exact orbit_key _ _ t
      · have n := class_prod hb t
        rw [hp _ he] at n
        have r : (-1 : ℝ) * (√(b 0)*√(b 1)*√(b 2)) < 0 := by linarith
        linarith
    · rintro ⟨g,h,rfl⟩;exact ⟨g,sub h,rfl⟩
  have nn : orbit (FullGroup X) (minus b)=orbit D2 (minus b) := by
    ext y;constructor
    · rintro ⟨g,he,rfl⟩
      have t : g (minus b) ∈ Set.range X := he.2 ▸ Set.mem_image_of_mem g (by rw [hx];exact Or.inr (minus_mem b))
      rw [hx] at t
      rcases t with t|t
      · have n := class_prod ha t
        rw [hp _ he] at n
        have r : (1 : ℝ) * (√(a 0)*√(a 1)*√(a 2)) > 0 := by linarith
        linarith
      · exact orbit_key_neg _ _ t
    · rintro ⟨g,h,rfl⟩;exact ⟨g,sub h,rfl⟩
  have onlyplus {y} (h : y∈orbit (FullGroup X) (plus a)) : 0<prodPoint y := by
    obtain ⟨g,hg,rfl⟩ := h
    rwa [hp _ hg]
  have onlyminus {y} (h : y∈orbit (FullGroup X) (minus b)) : prodPoint y<0 := by
    obtain ⟨g,hg,rfl⟩ := h
    rwa [hp _ hg]
  let p : Fin 2 → E := ![plus a,minus b]
  refine ⟨p,?_,?_⟩
  · intro i
    fin_cases i
    · change plus a∈Set.range X ∧ (orbit (FullGroup X) (plus a)).ncard=4
      rw [hx,pp]
      exact ⟨Or.inl (plus_mem a),D2_size _ (fun k => by rw [plus_coord];exact (Real.sqrt_pos.2 (ha k)).ne')⟩
    · change minus b∈Set.range X ∧ (orbit (FullGroup X) (minus b)).ncard=4
      rw [hx,nn]
      exact ⟨Or.inr (minus_mem b),D2_size _ (fun k => by rw [minus_coord];exact (neg_lt_zero.mpr (Real.sqrt_pos.2 (hb k))).ne)⟩
  · intro y hy
    rw [hx] at hy
    rcases hy with hy|hy
    · refine ⟨0,?_,?_⟩
      · change y∈orbit (FullGroup X) (plus a)
        rw [pp];exact orbit_key _ _ hy
      · intro i hi
        fin_cases i
        · rfl
        · exfalso
          have nw := onlyminus (show y∈orbit (FullGroup X) (minus b) from hi)
          have pz : 0<prodPoint y := by rw [class_prod ha hy];positivity
          linarith
    · refine ⟨1,?_,?_⟩
      · change y∈orbit (FullGroup X) (minus b)
        rw [nn];exact orbit_key_neg _ _ hy
      · intro i hi
        fin_cases i
        · exfalso
          have nz := onlyplus (show y∈orbit (FullGroup X) (plus a) from hi)
          have pz : prodPoint y<0 := by rw [class_prod hb hy];linarith
          linarith
        · rfl

private lemma D2_nonempty : D2.Nonempty := ⟨id,by rw [standard_D2];simp⟩

private lemma D2_finite : D2.Finite := by rw [standard_D2];simp

private lemma proper_finite {X : Points n} (h : properType X D2) : (properPart X).Finite := by
  obtain ⟨P,hP⟩ := h
  have z : (properPart (fun i => P (X i))).Finite := hP.symm ▸ D2_finite
  rw [conj_proper_general P] at z
  exact (Set.finite_image_iff (conj_inj P).injOn).mp z

private lemma proper_size {X : Points n} (h : properType X D2) : (properPart X).ncard=D2.ncard := by
  obtain ⟨P,hP⟩ := h
  rw [← move_count P,hP]

private lemma proper_eq {X : Points n} (h : properType X D2) (hs : D2 ⊆ properPart X) :
    properPart X=D2 :=
  (Set.eq_of_subset_of_ncard_le hs (proper_size h).le (proper_finite h)).symm

private lemma conjugated_type {X : Points n} (P : O) (h : properType X D2) :
    properType (fun i => P (X i)) D2 := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨P.symm.trans Q,?_⟩
  change properPart (fun i => Q (P.symm (P (X i))))=_
  simpa only [P.symm_apply_apply] using hQ

private lemma rotate (Q : O) (hr : Realizable X) : Realizable (fun i => Q (X i)) := by
  obtain ⟨V,hv,hm⟩ := hr
  refine ⟨V,hv,⟨fun _ _ he => hm.1.1 (Q.injective he),
    fun i => (Q.norm_map _).trans (hm.1.2 i)⟩,?_⟩
  intro Z hz
  have eq : Energy (chord V) (fun i => Q (X i)) = Energy (chord V) X := by
    simp only [Energy,chord,←Q.map_sub,Q.norm_map]
  rw [eq]
  exact hm.2 Z hz

private lemma eight_reduction (hM458 : M458) (hM437 : M437) {X : Points 8}
    (hr : Realizable X) (ht : properType X D2) :
    OrbitSizes X (FullGroup X) [4,4] ∧
      ((∃ P : O, FullGroup (fun i => P (X i))=D2) ∨
        ∃ P : O, FullGroup (fun i => P (X i))=D2 ∪ StdImproper) := by
  have hd : containsD2 X := by
    obtain ⟨P,hP⟩ := ht
    refine ⟨P,fun g hg => ?_⟩
    rw [←hP] at hg
    obtain ⟨U,_,e,h⟩ := hg
    exact ⟨⟨U,e.symm⟩,h⟩
  obtain ⟨a,b,⟨hab,_,_,Q,hQ⟩,_⟩ := hM458 X hr hd
  let Y : Points 8 := fun i => Q (X i)
  have hY := rotate Q hr
  have hc : Configuration Y := by obtain ⟨_,_,h⟩ := hY;exact h.1
  have he := proper_eq (conjugated_type Q ht) (D2_in_group a b hQ)
  have cls := classify_in_frame he hc (hM437.2 Y hY)
  have hh := exact_orbits a b (fun i => (hab i).1) (fun i => (hab i).2) hQ he (classify_pres_prod cls)
  refine ⟨transport_sizes Q hh,?_⟩
  rcases cls with hg|⟨p,hp⟩
  · exact Or.inl ⟨Q,hg⟩
  · exact Or.inr ⟨Q.trans (perm_iso p),hp⟩


-- Gram-preserving rotation followed by a finite comparison of the eight actions.
-- The planar rotation construction is adapted from M326 at the fixed baseline.
private lemma tiltInnerSum (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma tiltNormXYZ (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, tiltInnerSum, Fin.sum_univ_three]
  have h0 : (xyz x y z).ofLp 0 = x := rfl
  have h1 : (xyz x y z).ofLp 1 = y := rfl
  have h2 : (xyz x y z).ofLp 2 = z := rfl
  rw [h0, h1, h2]
  ring

private noncomputable def tiltMkRot (c0 s0 : ℝ) (hcs : c0 ^ 2 + s0 ^ 2 = 1) : O where
  toFun := fun v => xyz (c0 * v.ofLp 0 - s0 * v.ofLp 1) (s0 * v.ofLp 0 + c0 * v.ofLp 1) (v.ofLp 2)
  invFun := fun v => xyz (c0 * v.ofLp 0 + s0 * v.ofLp 1) (-s0 * v.ofLp 0 + c0 * v.ofLp 1) (v.ofLp 2)
  map_add' := fun x y => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp [xyz] <;> ring
  map_smul' := fun r x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp [xyz] <;> ring
  left_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc c0 * (c0 * x.ofLp 0 - s0 * x.ofLp 1) + s0 * (s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [hcs, one_mul]
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc -s0 * (c0 * x.ofLp 0 - s0 * x.ofLp 1) + c0 * (s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [hcs, one_mul]
    · rfl
  right_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc c0 * (c0 * x.ofLp 0 + s0 * x.ofLp 1) - s0 * (-s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [hcs, one_mul]
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc s0 * (c0 * x.ofLp 0 + s0 * x.ofLp 1) + c0 * (-s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [hcs, one_mul]
    · rfl
  norm_map' := fun x => by
    change ‖xyz (c0 * x.ofLp 0 - s0 * x.ofLp 1) (s0 * x.ofLp 0 + c0 * x.ofLp 1) (x.ofLp 2)‖ = ‖x‖
    have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, tiltInnerSum, Fin.sum_univ_three]
      ring
    have h2 : ‖xyz (c0 * x.ofLp 0 - s0 * x.ofLp 1) (s0 * x.ofLp 0 + c0 * x.ofLp 1) (x.ofLp 2)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [tiltNormXYZ, hx]
      calc (c0 * x.ofLp 0 - s0 * x.ofLp 1) ^ 2 + (s0 * x.ofLp 0 + c0 * x.ofLp 1) ^ 2 + x.ofLp 2 ^ 2
          = (c0 ^ 2 + s0 ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + x.ofLp 2 ^ 2 := by ring
        _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by rw [hcs, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2


private abbrev tilt_K : ℝ := Real.sqrt 2 / 2
private lemma tilt_Ksq : tilt_K ^ 2 = (1:ℝ)/2 := by
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
private def tiltRot : O := tiltMkRot tilt_K tilt_K (by rw [tilt_Ksq];norm_num)
private lemma tiltRot_apply (x : E) :
    tiltRot x = xyz (tilt_K*x 0-tilt_K*x 1) (tilt_K*x 0+tilt_K*x 1) (x 2) := rfl
private lemma tiltRot_symm (x : E) :
    tiltRot.symm x = xyz (tilt_K*x 0+tilt_K*x 1) (-tilt_K*x 0+tilt_K*x 1) (x 2) := rfl

private def tiltMap (g : E → E) : E → E := fun x => tiltRot (g (tiltRot.symm x))
private lemma tilt_angle2 : 2*(π/2) = π := by ring
private lemma tilt_c3 : Real.cos (3*(π/2)) = 0 := by
  rw [show 3*(π/2)=π/2+π by ring,Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
private lemma tilt_s3 : Real.sin (3*(π/2)) = -1 := by
  rw [show 3*(π/2)=π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]

private lemma tilt_id : tiltMap id = turn (0*(π/2)) 1 1 := by
  funext x
  have hx : tiltMap id x = x := tiltRot.apply_symm_apply x
  rw [hx]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn,xyz]

private lemma tilt_h0 :
    tiltMap (half 0) = turn (1 * (π/2)) (-1) (-1) := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_h1 :
    tiltMap (half 1) = turn (3 * (π/2)) (-1) (-1) := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_h2 :
    tiltMap (half 2) = turn (2 * (π/2)) 1 1 := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_o0 :
    tiltMap (oddSwap 1 1 1) = turn (2 * (π/2)) (-1) 1 := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_o1 :
    tiltMap (oddSwap 1 (-1) (-1)) = turn (1 * (π/2)) 1 (-1) := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_o2 :
    tiltMap (oddSwap (-1) 1 (-1)) = turn (3 * (π/2)) 1 (-1) := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_o3 :
    tiltMap (oddSwap (-1) (-1) 1) = turn (0 * (π/2)) (-1) 1 := by
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [tiltMap,tiltRot_apply,tiltRot_symm,half_apply,oddSwap,turn,xyz,tilt_c3,tilt_s3, tilt_angle2]
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals ring

private lemma tilt_D2d_set :
    D2d = {turn (0*(π/2)) 1 1,turn (1*(π/2)) (-1) (-1),turn (3*(π/2)) (-1) (-1),
      turn (2*(π/2)) 1 1,turn (2*(π/2)) (-1) 1,turn (1*(π/2)) 1 (-1),
      turn (3*(π/2)) 1 (-1),turn (0*(π/2)) (-1) 1} := by
  ext g
  simp only [D2d,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨j,s,hs,rfl⟩
    fin_cases j <;> rcases hs with rfl|rfl <;> norm_num
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,1,Or.inl rfl,by norm_num⟩
    · exact ⟨1,-1,Or.inr rfl,by norm_num⟩
    · exact ⟨3,-1,Or.inr rfl,by norm_num⟩
    · exact ⟨2,1,Or.inl rfl,by norm_num⟩
    · exact ⟨2,-1,Or.inr rfl,by norm_num⟩
    · exact ⟨1,1,Or.inl rfl,by norm_num⟩
    · exact ⟨3,1,Or.inl rfl,by norm_num⟩
    · exact ⟨0,-1,Or.inr rfl,by norm_num⟩

private lemma tilt : ∃ P : O,
    (fun (g : E → E) x => P (g (P.symm x))) '' (D2 ∪ StdImproper) = D2d := by
  refine ⟨tiltRot,?_⟩
  change tiltMap '' (D2 ∪ StdImproper) = D2d
  rw [standard_D2,StdImproper,Set.image_union]
  simp only [Set.image_insert_eq,Set.image_singleton,tilt_id,tilt_h0,tilt_h1,tilt_h2,
    tilt_o0,tilt_o1,tilt_o2,tilt_o3,tilt_D2d_set]
  ext g
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]

end
end M465Class

open Sphere.Tasks M465Class M465Work

theorem verifiedM465 (hM458 : M458) (hM437 : M437) : M465 := by
  refine ⟨fun X hr => seven hr,?_⟩
  intro X hr ht
  obtain ⟨ho,hf⟩ := eight_reduction hM458 hM437 hr ht
  rcases hf with hf|⟨Q,hQ⟩
  · exact Or.inl ⟨hf,ho⟩
  · obtain ⟨P,hP⟩ := tilt
    refine Or.inr ⟨⟨Q.trans P,?_⟩,ho⟩
    change FullGroup (fun i => P (Q (X i))) = _
    rwa [conj_group P,hQ]

end Sphere.Proofs
