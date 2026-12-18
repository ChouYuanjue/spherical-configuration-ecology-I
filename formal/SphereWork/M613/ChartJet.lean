import SphereWork.M613.Equatorial
import SphereWork.M613.Poly

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks
open scoped BigOperators Topology RealInnerProductSpace

def pointSmooth (U : ℝ → Points 7) : Prop := ∀ i j, ContDiffAt ℝ 4 (fun r => U r i j) 0

def jetPoint (U : ℝ → Points 7) (n : ℕ) (i : Fin 7) : E :=
  xyz (coeff (fun r => U r i 0) n) (coeff (fun r => U r i 1) n) (coeff (fun r => U r i 2) n)

@[simp] theorem jetPoint_apply (U : ℝ → Points 7) (n : ℕ) (i : Fin 7) (a : Fin 3) :
    jetPoint U n i a = coeff (fun r => U r i a) n := by
  fin_cases a <;> simp [jetPoint,xyz]

@[simp] theorem jetPoint_zero (U : ℝ → Points 7) : jetPoint U 0 = U 0 := by
  funext i
  apply PiLp.ext
  intro j
  simp [coeff_zero]

theorem smoothInner {U V : ℝ → Points 7} (hU : pointSmooth U) (hV : pointSmooth V)
    (i j : Fin 7) : ContDiffAt ℝ 4 (fun r => ⟪U r i,V r j⟫) 0 := by
  simp_rw [dotCoordinates]
  exact (((hU i 0).mul (hV j 0)).add ((hU i 1).mul (hV j 1))).add ((hU i 2).mul (hV j 2))

theorem coeffInner {U V : ℝ → Points 7} (hU : pointSmooth U) (hV : pointSmooth V)
    (i j : Fin 7) (n : ℕ) (hn : n ≤ 4) :
    coeff (fun r => ⟪U r i,V r j⟫) n =
      ∑ k ∈ Finset.range (n+1), ⟪jetPoint U k i,jetPoint V (n-k) j⟫ := by
  simp_rw [dotCoordinates]
  rw [coeff_add (((hU i 0).mul (hV j 0)).add ((hU i 1).mul (hV j 1))) ((hU i 2).mul (hV j 2)) n hn,
    coeff_add ((hU i 0).mul (hV j 0)) ((hU i 1).mul (hV j 1)) n hn,
    coeff_mul (hU i 0) (hV j 0) n hn,coeff_mul (hU i 1) (hV j 1) n hn,coeff_mul (hU i 2) (hV j 2) n hn,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  simp

theorem coeff_const (a : ℝ) (n : ℕ) :
    coeff (fun _ : ℝ => a) n = if n=0 then a else 0 := by
  cases n <;> simp [coeff,iteratedDeriv_const]

theorem coeff_sub {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (n : ℕ) (hn : n ≤ 4) :
    coeff (fun r => f r - g r) n = coeff f n - coeff g n := by
  have hf' : ContDiffAt ℝ n f 0 := hf.of_le (by exact_mod_cast hn)
  have hg' : ContDiffAt ℝ n g 0 := hg.of_le (by exact_mod_cast hn)
  simp only [coeff, iteratedDeriv_fun_sub hf' hg',sub_div]

def rawChart (U : ℝ → Points 7) (r : ℝ) : Points 7 := fun i =>
  (1+‖U r i‖^2)⁻¹ • ((1-‖U r i‖^2) • bipyramid i + (2:ℝ) • U r i)

private theorem rawCoord (U : ℝ → Points 7) (i : Fin 7) (j : Fin 3) (r : ℝ) :
    rawChart U r i j =
      ((1-⟪U r i,U r i⟫) * bipyramid i j + 2 * U r i j)/(1+⟪U r i,U r i⟫) := by
  unfold rawChart
  rw [real_inner_self_eq_norm_sq]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem rawSmooth {U : ℝ → Points 7} (hU : pointSmooth U) (h0 : U 0 = 0) :
    pointSmooth (rawChart U) := by
  intro i j
  simp_rw [rawCoord]
  let S : ℝ → ℝ := fun r => ⟪U r i,U r i⟫
  have hS := smoothInner hU hU i i
  change ContDiffAt ℝ 4 (fun r => ((1-S r)*bipyramid i j+2*U r i j)/(1+S r)) 0
  exact (((contDiffAt_const.sub hS).mul contDiffAt_const).add (contDiffAt_const.mul (hU i j))).div
    (contDiffAt_const.add hS) (by simp [S,h0])

def chartModel (b c d e f : E) (L M N : ℝ) (n : ℕ) : E :=
  match n with
  | 0 => b
  | 1 => (2:ℝ) • c
  | 2 => (2:ℝ) • d - (2*L) • b
  | 3 => (2:ℝ) • e - (2*L) • c - (2*M) • b
  | 4 => (2:ℝ) • f - (2*L) • d - (2*M) • c + (2*L^2-2*N) • b
  | _ => 0

theorem rawJet {U : ℝ → Points 7} (hU : pointSmooth U) (h0 : U 0 = 0)
    (i : Fin 7) (n : ℕ) (hn : n ≤ 4) :
    jetPoint (rawChart U) n i =
      let c := jetPoint U 1 i
      let d := jetPoint U 2 i
      let e := jetPoint U 3 i
      let f := jetPoint U 4 i
      chartModel (bipyramid i) c d e f ⟪c,c⟫ (2*⟪c,d⟫) (2*⟪c,e⟫+⟪d,d⟫) n := by
  let c := jetPoint U 1 i
  let d := jetPoint U 2 i
  let e := jetPoint U 3 i
  let f := jetPoint U 4 i
  let L := ⟪c,c⟫
  let M := 2*⟪c,d⟫
  let N := 2*⟪c,e⟫+⟪d,d⟫
  let T : ℝ → ℝ := fun r => ⟪U r i,U r i⟫
  let q (k : ℕ) := match k with
    | 2 => L
    | 3 => M
    | 4 => N
    | _ => 0
  have hT : ContDiffAt ℝ 4 T 0 := smoothInner hU hU i i
  have hq (k : ℕ) (hk : k ≤ 4) : coeff T k = q k := by
    change coeff (fun r => ⟪U r i,U r i⟫) k = _
    rw [coeffInner hU hU i i k hk]
    interval_cases k <;> simp [Finset.sum_range_succ,h0,q,L,M,N,c,d,e,real_inner_comm] <;> ring
  apply PiLp.ext
  intro j
  let B := bipyramid i j
  let D : ℝ → ℝ := fun r => 1+T r
  let F : ℝ → ℝ := fun r => (1-T r)*B+2*U r i j
  let dcoef (k : ℕ) := if k=0 then 1 else q k
  let fcoef (k : ℕ) := ((if k=0 then 1 else 0)-q k)*B+2*jetPoint U k i j
  have hD : ContDiffAt ℝ 4 D 0 := (contDiffAt_const (c:=(1:ℝ))).add hT
  have hF : ContDiffAt ℝ 4 F 0 :=
    (((contDiffAt_const (c:=(1:ℝ))).sub hT).mul (contDiffAt_const (c:=B))).add
    ((contDiffAt_const (c:=2)).mul (hU i j))
  have hd : D 0 = 1 := by simp [D,T,h0]
  have hdco (k : ℕ) (hk : k ≤ 4) : coeff D k = dcoef k := by
    unfold D dcoef
    rw [coeff_add contDiffAt_const hT k hk,coeff_const,hq k hk]
    cases k <;> simp [q]
  have hfco (k : ℕ) (hk : k ≤ 4) : coeff F k = fcoef k := by
    have he : F = fun r => B*(1-T r)+2*U r i j := by
      funext r; dsimp [F]; ring
    unfold fcoef
    rw [he]
    rw [coeff_add (contDiffAt_const.mul (contDiffAt_const.sub hT)) (contDiffAt_const.mul (hU i j)) k hk,
      coeff_const_mul _ (contDiffAt_const.sub hT) k hk,coeff_const_mul _ (hU i j) k hk,
      coeff_sub contDiffAt_const hT k hk,coeff_const,hq k hk,jetPoint_apply]
    ring
  let ref (k : ℕ) := chartModel (bipyramid i) c d e f L M N k j
  have hc (k : ℕ) (hk : k ≤ 4) :
      (∑ a ∈ Finset.range (k+1), dcoef a * coeff (fun r => F r/D r) (k-a)) = fcoef k := by
    have H := coeff_quotient hF hD (by rw [hd]; norm_num) k hk
    rw [hfco k hk] at H
    refine Eq.trans ?_ H
    apply Finset.sum_congr rfl
    intro a ha
    have hₐ := Finset.mem_range.mp ha
    rw [hdco a (by omega)]
  have hz0 : coeff (fun r => U r i j) 0 = 0 := by
    rw [coeff_zero,h0] <;> rfl
  have href (k : ℕ) (hk : k ≤ 4) :
      (∑ a ∈ Finset.range (k+1), dcoef a * ref (k-a)) = fcoef k := by
    interval_cases k <;> simp [Finset.sum_range_succ,dcoef,fcoef,q,B,ref,chartModel,
      PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,hz0,c,d,e,f] <;> ring
  change jetPoint (rawChart U) n i j = ref n
  rw [jetPoint_apply]
  simp_rw [rawCoord]
  exact quotientUnique dcoef fcoef _ _ (by norm_num [dcoef]) hc href n hn

end Sphere.Proofs.M613Work
