import SphereTasks.Part4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M464Work
noncomputable section
variable {n : ℕ} {X Y : Points n} {G : Set (E → E)}

/- Enumerate orbit representatives in the order specified by the task.
   This avoids using a sorted-order convention for orbit sizes. -/
private def count (R : Finset E) (w : E → ℕ) (k : ℕ) :=
  (R.filter (fun x => w x=k)).card

private lemma enumerate (R : Finset E) (w : E → ℕ) (L : List ℕ)
    (h : ∀ k, count R w k=L.count k) :
    ∃ p : Fin L.length → E, Function.Injective p ∧
      (∀ i, p i∈R ∧ w (p i)=L.get i) ∧ ∀ x ∈ R, ∃ i, p i=x := by
  induction L generalizing R with
  | nil =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro x hx
    have he : 0<count R w (w x) :=
      Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    rw [h,List.count_nil] at he
    exact (lt_irrefl _ he).elim
  | cons k L ih =>
    have he : 0<count R w k := by simp [h]
    obtain ⟨a,ha⟩ := Finset.card_pos.mp he
    obtain ⟨hr,hw⟩ := Finset.mem_filter.mp ha
    have h' (j : ℕ) : count (R.erase a) w j=L.count j := by
      have hc := h j
      rw [List.count_cons] at hc
      unfold count at hc ⊢
      rw [Finset.filter_erase]
      by_cases e : k=j
      · subst j
        rw [Finset.card_erase_of_mem ha,hc]
        simp
      · rw [Finset.erase_eq_of_notMem (by simp [hw,e]),hc]
        simp [e]
    obtain ⟨p,hp,hw',hf⟩ := ih _ h'
    have hn : a∉Set.range p := by
      rintro ⟨i,rfl⟩
      exact (Finset.mem_erase.mp (hw' i).1).1 rfl
    refine ⟨Fin.cons a p,Fin.cons_injective_iff.mpr ⟨hn,hp⟩,?_,?_⟩
    · intro i
      change Fin (L.length+1) at i
      cases i using Fin.cases with
      | zero => exact ⟨hr,hw⟩
      | succ i => exact ⟨(Finset.mem_erase.mp (hw' i).1).2,(hw' i).2⟩
    · intro x hx
      by_cases e : x=a
      · exact ⟨0,e.symm⟩
      obtain ⟨i,hi⟩ := hf x (Finset.mem_erase.mpr ⟨e,hx⟩)
      exact ⟨i.succ,hi⟩

private def support (X : Points n) : Finset E := Finset.univ.image X
private def reps (X : Points n) (q : E → E) := (support X).image q

private lemma mem_univ {x : E} : x ∈ support X ↔ x ∈ Set.range X := by
  simp [support,Set.mem_range]

private lemma mem_reps {q : E → E} {x : E} :
    x ∈ reps X q ↔ ∃ y ∈ Set.range X, q y=x := by
  simp only [reps,Finset.mem_image,mem_univ]

private lemma table (q : E → E) (w : E → ℕ)
    (h₁ : ∀ x ∈ reps X q, x ∈ Set.range X)
    (h₂ : ∀ x ∈ reps X q, ∀ y, y∈orbit G x ↔ q y=x)
    (h₃ : ∀ x ∈ reps X q, (orbit G x).ncard=w x)
    (L : List ℕ) (h : ∀ k, count (reps X q) w k=L.count k) :
    OrbitSizes X G L := by
  obtain ⟨p,hp,hw,hf⟩ := enumerate _ _ _ h
  refine ⟨p,fun i => ⟨h₁ _ (hw i).1,(h₃ _ (hw i).1).trans (hw i).2⟩,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hf _ (mem_reps.mpr ⟨x,hx,rfl⟩)
  refine ⟨i,(h₂ _ (hw i).1 x).mpr hi.symm,?_⟩
  intro j hj
  exact hp (((h₂ _ (hw j).1 _).mp hj).symm.trans hi.symm)

private lemma sum_slice (q : E → E) (w : E → ℕ)
    (h : ∀ x ∈ reps X q, ((support X).filter (fun y => q y=x)).card = w x)
    (P : E → Prop) [DecidablePred P] (hp : ∀ y, P (q y) ↔ P y) :
    {x | x ∈ Set.range X ∧ P x}.ncard = ∑ x ∈ reps X q, if P x then w x else 0 := by
  have e : {x | x ∈ Set.range X ∧ P x} =
      (↑((support X).filter P) : Set E) := by
    ext y
    simp [mem_univ]
  have f : ∀ i ∈ support X, q i ∈ reps X q :=
    fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [e]
  simp only [Set.ncard_coe_finset]
  rw [Finset.card_filter,←Finset.sum_fiberwise_of_maps_to f]
  refine Finset.sum_congr rfl fun x hx => ?_
  have g : (∑ i ∈ (support X).filter (fun y => q y=x), if P i then 1 else 0) =
      ∑ _i ∈ (support X).filter (fun y => q y=x), if P x then 1 else 0 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [←(Finset.mem_filter.mp hy).2]
    simp [hp]
  rw [g,Finset.sum_const,h x hx]
  split <;> simp

private lemma fib_card (q : E → E) (w : E → ℕ)
    (h₁ : ∀ x ∈ reps X q, x ∈ Set.range X)
    (h₂ : ∀ x ∈ reps X q, ∀ y, y∈orbit (FullGroup X) x ↔ q y=x)
    (h₃ : ∀ x ∈ reps X q, (orbit (FullGroup X) x).ncard=w x)
    (x : E) (hx : x ∈ reps X q) :
    ((support X).filter (fun y => q y=x)).card = w x := by
  have e : (↑((support X).filter (fun y => q y=x)) : Set E)=orbit (FullGroup X) x := by
    ext y
    rw [Finset.mem_coe,Finset.mem_filter,mem_univ,h₂ _ hx]
    refine ⟨And.right,fun he => ⟨?_,he⟩⟩
    obtain ⟨g,hg,rfl⟩ := (h₂ _ hx y).mpr he
    exact hg.2 ▸ Set.mem_image_of_mem g (h₁ x hx)
  rw [←h₃ _ hx,←e]
  simp only [Set.ncard_coe_finset]

private def px (v : E) := xyz (-v 0) (v 1) (v 2)
private def py (v : E) := xyz (v 0) (-v 1) (v 2)
private def pz (v : E) := xyz (-v 0) (-v 1) (v 2)

private lemma standard : C2v={id,px,py,pz} := by
  have e₁ : turn 0 1 1=id := by
    funext v;apply PiLp.ext;intro i
    fin_cases i <;> simp [turn,xyz]
  have e₂ : turn π (-1) 1=px := by funext v;simp [px,turn,xyz]
  have e₃ : turn 0 (-1) 1=py := by funext v;simp [py,turn,xyz]
  have e₄ : turn π 1 1=pz := by funext v;simp [pz,turn,xyz]
  ext g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨j,s,h,rfl⟩
    fin_cases j <;> rcases h with rfl|rfl <;> simp [e₁,e₂,e₃,e₄]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,1,Or.inl rfl,by simp [e₁]⟩
    · exact ⟨1,-1,Or.inr rfl,by simp [e₂]⟩
    · exact ⟨0,-1,Or.inr rfl,by simp [e₃]⟩
    · exact ⟨1,1,Or.inl rfl,by simp [e₄]⟩

private def key (v : E) := xyz |v 0| |v 1| (v 2)
private def size (v : E) : ℕ :=
  if v 0=0 then if v 1=0 then 1 else 2 else if v 1=0 then 2 else 4

private lemma orbit_eq (x : E) : orbit C2v x={x,px x,py x,pz x} := by
  rw [standard]
  ext y
  simp only [orbit,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨g,h,rfl⟩
    rcases h with rfl|rfl|rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨id,by simp,rfl⟩
    · exact ⟨px,by simp,rfl⟩
    · exact ⟨py,by simp,rfl⟩
    · exact ⟨pz,by simp,rfl⟩

private lemma key_eq (x y : E) : y∈orbit C2v x ↔ key y=key x := by
  rw [orbit_eq]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> simp [key,px,py,pz,xyz]
  · intro h
    have h₀ : |y 0|=|x 0| := congrArg (fun v : E => v 0) h
    have h₁ : |y 1|=|x 1| := congrArg (fun v : E => v 1) h
    have h₂ : y 2=x 2 := (show key y 2=key x 2 from congrArg (fun v : E => v 2) h)
    rcases abs_eq_abs.mp h₀ with e|e <;> rcases abs_eq_abs.mp h₁ with f|f
    · left;apply PiLp.ext;intro i;fin_cases i <;> simp [e,f,h₂]
    · right;right;left;apply PiLp.ext;intro i;fin_cases i <;> simp [py,xyz,e,f,h₂]
    · right;left;apply PiLp.ext;intro i;fin_cases i <;> simp [px,xyz,e,f,h₂]
    · right;right;right;apply PiLp.ext;intro i;fin_cases i <;> simp [pz,xyz,e,f,h₂]

private lemma representative (hg : FullGroup X=C2v) (x : E) (hx : x∈reps X key) :
    x∈Set.range X ∧ key x=x := by
  obtain ⟨y,hy,rfl⟩ := mem_reps.mp hx
  have e : key (key y)=key y := by simp [key,xyz]
  obtain ⟨g,h',hf⟩ := (key_eq y (key y)).mpr e
  rw [←hg] at h'
  exact ⟨hf ▸ (show g y ∈ Set.range X from h'.2 ▸ Set.mem_image_of_mem g hy),e⟩

private lemma distinct {x y : E} (i : Fin 3) (h : x i ≠ y i) : x ≠ y :=
  fun e => h (congrArg (fun v : E => v i) e)

private lemma card (x : E) : (orbit C2v x).ncard=size x := by
  have x₀ (h : x 0=0) : px x=x ∧ pz x=py x := by
    constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
      simp [px,py,pz,xyz,h]
  have x₁ (h : x 1=0) : py x=x ∧ pz x=px x := by
    constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
      simp [px,py,pz,xyz,h]
  have e₀ (h : x 0≠0) : x≠px x ∧ x≠pz x ∧ py x≠pz x ∧ px x≠py x := by
    have e : x 0≠ -x 0 := by exact fun f => h (by linarith)
    exact ⟨distinct 0 e,distinct 0 e,distinct 0 e,distinct 0 e.symm⟩
  have e₁ (h : x 1≠0) : x≠py x ∧ px x≠pz x := by
    have e : x 1≠ -x 1 := by exact fun f => h (by linarith)
    exact ⟨distinct 1 e,distinct 1 e⟩
  rw [orbit_eq,size]
  by_cases a : x 0=0
  · by_cases b : x 1=0
    · simp [a,b,(x₀ a).1,(x₁ b).1,(x₀ a).2]
    · simp [a,b,(x₀ a).1,(x₀ a).2,(e₁ b).1]
  · by_cases b : x 1=0
    · have he : ({x,px x,py x,pz x} : Set E)={x,px x} := by
        rw [(x₁ b).1,(x₁ b).2]
        ext y
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        tauto
      simp [he,a,b,(e₀ a).1]
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := e₀ a
      obtain ⟨h₅,h₆⟩ := e₁ b
      rw [Set.ncard_insert_of_notMem (by simp [h₁,h₅,h₂]) (by simp),
          Set.ncard_insert_of_notMem (by simp [h₄,h₆]) (by simp)]
      simp [a,b,h₃]

private lemma classes (hg : FullGroup X=C2v) :
    (∀ x ∈ reps X key, x ∈ Set.range X) ∧
    (∀ x ∈ reps X key, ∀ y, y∈orbit (FullGroup X) x ↔ key y=x) ∧
    (∀ x ∈ reps X key, (orbit (FullGroup X) x).ncard=size x) := by
  refine ⟨fun x hx => (representative hg x hx).1,?_,?_⟩
  · intro x hx y
    rw [hg,key_eq,(representative hg x hx).2]
  · intro x _
    rw [hg,card]

private def axial (X : Points n) : Set E :=
  {x | x ∈ Set.range X ∧ x 0=0 ∧ x 1=0}
private def level (X : Points n) (i : Fin 3) : Set E :=
  {x | x ∈ Set.range X ∧ x i=0}

private def mult (X : Points n) := count (reps X key) size

private lemma stats (hc : Configuration X) (hg : FullGroup X=C2v) :
    let a := mult X 1
    let b := mult X 2
    let c := mult X 4
    (axial X).ncard=a ∧ a+2*b+4*c=n ∧
    (level X 0).ncard+(level X 1).ncard=2*a+2*b ∧
    ∃ t : ℕ, (level X 0).ncard=a+2*t := by
  obtain ⟨h₁,h₂,h₃⟩ := classes hg
  have H := fib_card _ _ h₁ h₂ h₃
  have ht := sum_slice key size H (fun _ => True) (fun y => Iff.rfl)
  simp only [and_true,Set.ofPred_mem_eq,ite_true,Set.ncard_range_of_injective hc.1,
    Nat.card_eq_fintype_card,Fintype.card_fin] at ht
  have ha := sum_slice key size H (fun x => x 0=0 ∧ x 1=0) (by simp [key,xyz])
  have hl := sum_slice key size H (fun x => x 0=0) (by simp [key,xyz])
  have hr := sum_slice key size H (fun x => x 1=0) (by simp [key,xyz])
  dsimp only [axial,level,mult,count]
  refine ⟨?_,?_,?_,?_⟩
  · rw [ha,Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : x 0=0 <;> by_cases b : x 1=0 <;> simp [size,a,b]
  · rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.mul_sum,
        Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    refine Eq.trans ?_ ht.symm
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : x 0=0 <;> by_cases b : x 1=0 <;> simp [size,a,b]
  · rw [hl,hr,Finset.card_filter,Finset.card_filter,Finset.mul_sum,Finset.mul_sum,
        ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : x 0=0 <;> by_cases b : x 1=0 <;> simp [size,a,b]
  · refine ⟨((reps X key).filter (fun x => x 0=0 ∧ x 1≠0)).card,?_⟩
    rw [hl,Finset.card_filter,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : x 0=0 <;> by_cases b : x 1=0 <;> simp [size,a,b]

private lemma from_stats (hg : FullGroup X=C2v) (L : List ℕ)
    (hall : ∀ k∈L, k=1 ∨ k=2 ∨ k=4)
    (h₁ : mult X 1=L.count 1) (h₂ : mult X 2=L.count 2)
    (h₄ : mult X 4=L.count 4) : OrbitSizes X (FullGroup X) L := by
  obtain ⟨h,j,r⟩ := classes hg
  refine table _ _ h j r L ?_
  intro k
  by_cases hk : k=1 ∨ k=2 ∨ k=4
  · rcases hk with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₄
  · have hn : k ∉ L := fun e => hk (hall k e)
    have hz (x : E) : size x ≠ k := by
      rintro rfl
      apply hk
      by_cases a : x 0=0 <;> by_cases b : x 1=0 <;> simp [size,a,b]
    simp [count,hz,List.count_eq_zero_of_not_mem hn]

/- Shape transport, adapted from the project proof of M102. -/
private lemma preserves_of_range_eq {n : ℕ} {X Y : Points n}
    (h : Set.range X = Set.range Y) : FullGroup X = FullGroup Y := by
  ext g
  simp [FullGroup, Preserves, h]

private lemma range_eq_image_of_perm {n : ℕ} (X Y : Points n) (Q : O)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, X i = Q (Y (σ i))) :
    Set.range X = Q '' Set.range Y := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Y (σ i), ⟨σ i, rfl⟩, (h i).symm⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨σ.symm j, by rw [h (σ.symm j), σ.apply_symm_apply]⟩

private lemma orbit_image_eq {n : ℕ} (X Y : Points n) (Q : O)
    (hrange : Set.range X = Q '' Set.range Y) (y : E) :
    orbit (FullGroup X) (Q y) = Q '' orbit (FullGroup Y) y := by
  ext z
  constructor
  · rintro ⟨g, ⟨⟨U, rfl⟩, hpres⟩, rfl⟩
    let V : O := Q.trans (U.trans Q.symm)
    have hVpres : Preserves Y V := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hQu : Q u ∈ Set.range X := by rw [hrange]; exact ⟨u, hu, rfl⟩
        have hUQu : U (Q u) ∈ Set.range X := by
          rw [← hpres]; exact ⟨Q u, hQu, rfl⟩
        rw [hrange] at hUQu
        obtain ⟨v, hv, hQv⟩ := hUQu
        have : V u = v := by
          change Q.symm (U (Q u)) = v
          rw [← hQv, Q.symm_apply_apply]
        rwa [this]
      · intro hw
        have hQw : Q w ∈ Set.range X := by rw [hrange]; exact ⟨w, hw, rfl⟩
        rw [← hpres, hrange] at hQw
        obtain ⟨x, ⟨u, hu, rfl⟩, hUx⟩ := hQw
        refine ⟨u, hu, ?_⟩
        change Q.symm (U (Q u)) = w
        rw [hUx, Q.symm_apply_apply]
    refine ⟨V y, ⟨V, ⟨⟨V, rfl⟩, hVpres⟩, rfl⟩, ?_⟩
    change Q (Q.symm (U (Q y))) = U (Q y)
    exact Q.apply_symm_apply (U (Q y))
  · rintro ⟨w, ⟨g, ⟨⟨V, rfl⟩, hpres⟩, rfl⟩, rfl⟩
    let U : O := Q.symm.trans (V.trans Q)
    have hUpres : Preserves X U := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [hrange] at ha ⊢
        obtain ⟨u, hu, rfl⟩ := ha
        refine ⟨V u, ?_, ?_⟩
        · rw [← hpres]; exact ⟨u, hu, rfl⟩
        · simp [U]
      · intro hx
        rw [hrange] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [← hpres] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        refine ⟨Q u, ?_, ?_⟩
        · rw [hrange]; exact ⟨u, hu, rfl⟩
        · simp [U]
    refine ⟨U, ⟨⟨U, rfl⟩, hUpres⟩, ?_⟩
    simp [U]

private lemma hasType_of_shape_eq {n : ℕ} (X Y : Points n) (hxy : shape X = shape Y)
    (G : Set (E → E)) (L : List ℕ) (h : HasType X G L) : HasType Y G L := by
  obtain ⟨Q, σ, hperm⟩ := (Sphere.shape_eq_iff X Y).mp hxy
  have hrange : Set.range X = Q '' Set.range Y := range_eq_image_of_perm X Y Q σ hperm
  obtain ⟨⟨R, hR⟩, ⟨p, hp1, hp2⟩⟩ := h
  constructor
  · refine ⟨Q.trans R, ?_⟩
    rw [← hR]
    symm
    apply preserves_of_range_eq
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨σ i, ?_⟩
      change R (Q (Y (σ i))) = R (X i)
      rw [← hperm i]
    · rintro ⟨i, rfl⟩
      refine ⟨σ.symm i, ?_⟩
      change R (X (σ.symm i)) = R (Q (Y i))
      rw [hperm (σ.symm i), σ.apply_symm_apply]
  · refine ⟨fun i => Q.symm (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hmem, hcard⟩ := hp1 i
      constructor
      · rw [hrange] at hmem
        obtain ⟨y, hy, hyq⟩ := hmem
        simpa [← hyq] using hy
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        rw [← hcard, horb, Set.ncard_image_of_injective _ Q.injective]
    · intro y hy
      have hQy : Q y ∈ Set.range X := by rw [hrange]; exact ⟨y, hy, rfl⟩
      obtain ⟨i, hi, huniq⟩ := hp2 (Q y) hQy
      refine ⟨i, ?_, ?_⟩
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        have hQmem : Q y ∈ Q '' orbit (FullGroup Y) (Q.symm (p i)) := horb ▸ hi
        exact (Q.injective.mem_set_image).mp hQmem
      · intro j hj
        have horb : orbit (FullGroup X) (p j) = Q '' orbit (FullGroup Y) (Q.symm (p j)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p j))
        apply huniq j
        rw [horb]
        exact ⟨y, hj, rfl⟩

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private def basis (i : Fin 3) : E := EuclideanSpace.single i (1:ℝ)
private lemma coord (i : Fin 3) (x : E) : ⟪x,basis i⟫=x i := by
  rw [real_inner_comm]
  simp [basis,EuclideanSpace.inner_single_left]
private lemma unit (i : Fin 3) : ‖basis i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,coord]
  simp [basis]

private lemma axis (hc : Configuration X) (x : E) (hx : x∈axial X) :
    x=basis 2 ∨ x= -basis 2 := by
  obtain ⟨⟨i,rfl⟩,ha,hb⟩ := hx
  have he := real_inner_self_eq_norm_sq (X i)
  rw [ip,ha,hb,hc.2] at he
  have h : X i 2=1 ∨ X i 2= -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases h with h|h
  · left;apply PiLp.ext;intro j;fin_cases j <;> simp [ha,hb,h,basis]
  · right;apply PiLp.ext;intro j;fin_cases j <;> simp [ha,hb,h,basis]

private lemma axis_bound (hc : Configuration X) : (axial X).ncard ≤ 2 := by
  have h : axial X ⊆ {basis 2,-basis 2} := fun x hx => axis hc x hx
  have ne : basis 2≠ -basis 2 := by
    intro e
    have eq := congrArg (fun v : E => v 2) e
    norm_num [basis] at eq
  exact (Set.ncard_le_ncard h (by simp)).trans (by simp [ne])

private lemma no_axis (hc : Configuration X) (hn : ¬hasOpposite X) :
    (axial X).ncard ≤ 1 := by
  have hfin : (axial X).Finite := (Set.finite_range X).subset fun _ h => h.1
  rw [Set.ncard_le_one hfin]
  intro x hx y hy
  by_contra he
  have e : x= -y := by
    rcases axis hc x hx with h|h <;> rcases axis hc y hy with k|k <;> simp_all
  obtain ⟨i,rfl⟩ := hx.1
  obtain ⟨j,rfl⟩ := hy.1
  exact hn ⟨i,j,fun f => he (congrArg X f),e⟩

private lemma mirror_counts (hg : FullGroup X=C2v) (i : Fin 3) (hi : i=0 ∨ i=1) :
    Mirror X (basis i) ∧ fixed X (basis i)=level X i := by
  have e : reflection (basis i) ∈ C2v := by
    rw [standard]
    rcases hi with rfl|rfl
    · have h : reflection (basis 0)=px := by
        funext x;rw [reflection,coord]
        apply PiLp.ext;intro j
        fin_cases j <;> simp [basis,px,xyz] <;> ring
      simp [h]
    · have h : reflection (basis 1)=py := by
        funext x;rw [reflection,coord]
        apply PiLp.ext;intro j
        fin_cases j <;> simp [basis,py,xyz] <;> ring
      simp [h]
  rw [←hg] at e
  refine ⟨⟨unit _,e.2⟩,?_⟩
  ext x
  simp only [fixed,level,Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have f := congrArg (fun v : E => v i) h
    rw [reflection,coord] at f
    simp [basis] at f
    linarith
  · intro h
    simp [reflection,coord,h]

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

private lemma energy_eq {n : ℕ} {X Y : Points n} (e : shape X=shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp e
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin n) : ∑ j, f ⟪Y (σ i),Y (σ j)⟫ =
      ∑ j, f ⟪Y (σ i),Y j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪Y (σ i),Y j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪Y i,Y j⟫)-f ⟪Y i,Y i⟫)

private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring


private lemma minimum {V : ℝ → ℝ} (h : Minimum (chord V) X) (e : shape X=shape Y) :
    Minimum (dot (kernel V)) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp e.symm
  constructor
  · constructor
    · intro i j he
      rw [hσ,hσ] at he
      exact σ.injective (h.1.1 (Q.injective he))
    · intro i
      rw [hσ,Q.norm_map,h.1.2]
  · intro Z hz
    rw [←energy_eq e,←chord_eq V h.1.2,←chord_eq V hz.2]
    exact h.2 Z hz

private lemma rotate (Q : O) (hr : Realizable X) : Realizable (fun i => Q (X i)) := by
  obtain ⟨V,hv,hm⟩ := hr
  refine ⟨V,hv,⟨fun _ _ he => hm.1.1 (Q.injective he),
    fun i => (Q.norm_map _).trans (hm.1.2 i)⟩,?_⟩
  intro Z hz
  have eq : Energy (chord V) (fun i => Q (X i)) = Energy (chord V) X := by
    simp only [Energy,chord,←Q.map_sub,Q.norm_map]
  rw [eq]
  exact hm.2 Z hz

private lemma rotated_shape (Q : O) (X : Points n) : shape (fun i => Q (X i))=shape X :=
  (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩

private lemma no_five (hM434 : M434) {X : Points 7} (hr : Realizable X)
    (hg : FullGroup X=C2v) (i : Fin 3) : (level X i).ncard≤4 := by
  obtain ⟨V,hv,hm⟩ := hr
  have he : level X i=X '' {j | ⟪X j,basis i⟫=0} := by
    ext y
    simp only [coord,level,Set.mem_ofPred_eq,Set.mem_image,Set.mem_range]
    constructor
    · rintro ⟨⟨j,rfl⟩,h⟩
      exact ⟨j,h,rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨⟨j,rfl⟩,h⟩
  rw [he,Set.ncard_image_of_injective _ hm.1.1]
  by_contra! h
  have hf : Spectrum (kernel V) := ⟨V,hv,0,fun _ _ => (add_zero _).symm⟩
  have hex : fiveCircle X := ⟨basis i,unit i,h⟩
  obtain ⟨hle,hi⟩ := hM434.2.2 X hm.1 hex _ hf
  have eq := hi.mp (le_antisymm hle ((minimum hm rfl).2 _ hM434.1))
  have hb := hasType_of_shape_eq _ _ eq.symm _ _ hM434.2.1
  obtain ⟨p,hp,_⟩ := hb.2
  have z : (orbit (FullGroup X) (p ⟨1,by decide⟩)).ncard=5 := (hp ⟨1,by decide⟩).2
  rw [hg,card,size] at z
  split_ifs at z <;> omega

private lemma seven (hM434 : M434) {X : Points 7}
    (hr : Realizable X) (hg : FullGroup X=C2v) : HasType X C2v [1,2,4] := by
  have hc : Configuration X := by obtain ⟨_,_,h⟩ := hr;exact h.1
  obtain ⟨h₁,h₂,h₃,t,h₄⟩ := stats hc hg
  have ha := axis_bound hc
  have hl := no_five hM434 hr hg 0
  have hu := no_five hM434 hr hg 1
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E,hg⟩,from_stats hg _ (by simp) ?_ ?_ ?_⟩
  · change mult X 1=1;omega
  · change mult X 2=1;omega
  · change mult X 4=1;omega

private lemma eight (hM437 : M437) (hM440 : M440) {X : Points 8}
    (hr : Realizable X) (hg : FullGroup X=C2v) :
    HasType X C2v [4,2,2] ∨ HasType X C2v [2,2,2,2] := by
  have hc : Configuration X := by obtain ⟨_,_,h⟩ := hr;exact h.1
  obtain ⟨h₁,h₂,h₃,_⟩ := stats hc hg
  have ha := no_axis hc (hM437.2 X hr)
  obtain ⟨m₀,e₀⟩ := mirror_counts hg 0 (Or.inl rfl)
  obtain ⟨m₁,e₁⟩ := mirror_counts hg 1 (Or.inr rfl)
  have hl := hM440.2 X _ hr m₀
  have hu := hM440.2 X _ hr m₁
  rw [e₀] at hl
  rw [e₁] at hu
  by_cases e : mult X 4=1
  · left
    refine ⟨⟨LinearIsometryEquiv.refl ℝ E,hg⟩,from_stats hg _ (by simp <;> tauto) ?_ ?_ ?_⟩
    · change mult X 1=0;omega
    · change mult X 2=2;omega
    · exact e
  · right
    refine ⟨⟨LinearIsometryEquiv.refl ℝ E,hg⟩,from_stats hg _ (by simp) ?_ ?_ ?_⟩
    · change mult X 1=0;omega
    · change mult X 2=4;omega
    · change mult X 4=0;omega

end
end M464Work
open M464Work

theorem verifiedM464 (hM434 : M434) (hM437 : M437) (hM440 : M440) : M464 := by
  constructor
  · rintro X hr ⟨Q,hQ⟩
    exact hasType_of_shape_eq _ _ (rotated_shape Q X) _ _ (seven hM434 (rotate Q hr) hQ)
  · rintro X hr ⟨Q,hQ⟩
    exact (eight hM437 hM440 (rotate Q hr) hQ).imp
      (hasType_of_shape_eq _ _ (rotated_shape Q X) _ _)
      (hasType_of_shape_eq _ _ (rotated_shape Q X) _ _)

end Sphere.Proofs
