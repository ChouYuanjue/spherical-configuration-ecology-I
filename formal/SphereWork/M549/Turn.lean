import SphereWork.M549.Weight
import SphereWork.M549.LiftSym
import SphereWork.M549.PsiPos
import SphereWork.M549.Sym

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

def halfO : O := diagO (e := -1) (d := -1) (.inr rfl) (.inr rfl)
def shift : Equiv.Perm (Fin 8) := invPerm (fun i => i+4) (by decide)

lemma half_eq (x) : halfO x = hz x := by
  change diagFun (-1) (-1) x = hz x
  simp [diagFun,hz]

lemma twice (x : E) : halfO (halfO x) = x := by
  rw [half_eq,half_eq]
  simp [hz,xyz_apply0,xyz_apply1,xyz_apply2,← xyz_eta]

lemma four (i : Fin 8) : i+4+4 = i := by revert i; decide

def T : Points 8 →ₗ[ℝ] Points 8 where
  toFun v i := halfO (v (i+4))
  map_add' u v := funext fun i => map_add halfO (u (i+4)) (v (i+4))
  map_smul' r v := funext fun i => map_smul halfO r (v (i+4))

def paired (X : Points 8) : Prop := ∀ i, X (i+4) = halfO (X i)
def odd (v : Points 8) : Prop := ∀ i, v (i+4) = -(halfO (v i))

lemma paired_ring (a b h e c s : ℝ) : paired (ring8 a b h e c s) := by
  intro i
  rw [half_eq]
  fin_cases i <;> simp [ring8,hz,xyz_apply0,xyz_apply1,xyz_apply2]

lemma T_T (v : Points 8) : T (T v) = v := by
  funext i
  change halfO (halfO (v (i+4+4))) = _
  rw [four,twice]

lemma T_eq {v : Points 8} : T v = v ↔ paired v := by
  constructor
  · intro e i
    simpa only [T,LinearMap.coe_mk,AddHom.coe_mk,four] using (congrFun e (i+4)).symm
  · intro p
    exact funext fun i => by change halfO (v (i+4)) = _; rw [p i,twice]

lemma T_neg {v : Points 8} : T v = -v ↔ odd v := by
  constructor
  · intro e i
    have a : halfO (v (i+4)) = -v i := congrFun e i
    rw [← twice (v (i+4)),a,map_neg]
  · intro p
    exact funext fun i => by change halfO (v (i+4)) = -v i; rw [p i,map_neg,twice]

lemma T_inner {X : Points 8} (p : paired X) (i j) :
    ⟪X (i+4),X (j+4)⟫ = ⟪X i,X j⟫ := by rw [p i,p j,halfO.inner_map_map]

lemma T_edge {X : Points 8} (p : paired X) (v : Points 8) (i j) :
    edgeD X (T v) i j = edgeD X v (i+4) (j+4) := by
  have a (i) : X i = halfO (X (i+4)) := by rw [p i,twice]
  change ⟪halfO (v (i+4)),X j⟫ + ⟪X i,halfO (v (j+4))⟫ = _
  rw [a i,a j,halfO.inner_map_map,halfO.inner_map_map]
  rfl

lemma T_accel {X : Points 8} (p : paired X) (v : Points 8) (i j) :
    accel X (T v) i j = accel X v (i+4) (j+4) := by
  simp only [accel,T,LinearMap.coe_mk,AddHom.coe_mk,halfO.inner_map_map,halfO.norm_map,T_inner p]

lemma accel_symm (X v : Points 8) (i j) : accel X v i j = accel X v j i := by
  unfold accel
  rw [real_inner_comm (v i),real_inner_comm (X i),add_comm]

lemma T_tangent {X v : Points 8} (p : paired X) (h : Tangent X v) : Tangent X (T v) := by
  intro i
  change ⟪X i,halfO (v (i+4))⟫ = 0
  rw [← twice (X i),← p i,halfO.inner_map_map,h]

lemma T_normal {X v : Points 8} (p : paired X) (h : normalSlice X v) : normalSlice X (T v) :=
  symV_normal (Z := X) (Q := halfO) (σ := shift) p h

structure Symmetric (W : Weights) : Prop where
  swap : ∀ i j, W i j = W j i
  turn : ∀ i j, W (i+4) (j+4) = W i j

lemma coeff_sym {β : Vec 8} (x y : ℝ) (h : ∀ i, β (i+4) = β i) :
    Symmetric (coeff β x y) := by
  have a (i) : adj x y (i+4) = adj x y i := by fin_cases i <;> rfl
  have e (i j k : Fin 8) : (j+4 = i+4+k) ↔ j = i+k := by
    rw [add_right_comm i,add_left_inj]
  refine ⟨coeff_symm _ _ _,?_⟩
  intro i j
  simp only [coeff,orientedW,e,h,a]

variable {f : ℝ → ℝ} {X : Points 8} {W : Weights}

lemma D_turn (p : paired X) (h : Symmetric W) (v : Points 8) :
    D f W X (T v) = D f W X v := by
  let F : Weights := fun i j => (deriv f ⟪X i,X j⟫ + W i j)*edgeD X v i j
  have s (i j) : F i j = F j i := by
    dsimp [F]
    rw [real_inner_comm,h.swap,edgeD_symm]
  simp only [D,LinearMap.coe_mk,AddHom.coe_mk]
  change sumE _ = sumE F
  rw [← sumE_perm F s shift]
  simp only [F,show ∀ i,shift i = i+4 from fun _ => rfl,
    T_inner p,T_edge p,h.turn]

lemma Q_turn (p : paired X) (h : Symmetric W) (v : Points 8) :
    Q f W X (T v) = Q f W X v := by
  let F : Weights := fun i j => iteratedDeriv 2 f ⟪X i,X j⟫*(edgeD X v i j)^2 +
    (deriv f ⟪X i,X j⟫ + W i j)*accel X v i j
  have s (i j) : F i j = F j i := by
    dsimp [F]
    rw [real_inner_comm,h.swap,edgeD_symm,accel_symm]
  change sumE _ = sumE F
  rw [← sumE_perm F s shift]
  simp only [F,show ∀ i,shift i = i+4 from fun _ => rfl,T_inner p,T_edge p,T_accel p,h.turn]

end Contact

end Sphere.Proofs.M549Work
