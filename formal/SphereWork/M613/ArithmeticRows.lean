import SphereWork.M613.Data

noncomputable section
namespace Sphere.Proofs.M613Work.ArithmeticRows
open Sphere.Proofs.M613Work

/- Exact symbolic coefficients for the twenty-one unordered edges.
   Keeping these proofs separate lets the aggregate finite-set reduction
   be checked without replaying all 105 row computations. -/

theorem edge_0_1_0 (p A : ℝ) :
    (qresolvent p A 0 1 0).a = (1/2:ℝ) ∧
    (qresolvent p A 0 1 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_2_0 (p A : ℝ) :
    (qresolvent p A 0 2 0).a = (1:ℝ) ∧
    (qresolvent p A 0 2 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_3_0 (p A : ℝ) :
    (qresolvent p A 0 3 0).a = (1:ℝ) ∧
    (qresolvent p A 0 3 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_4_0 (p A : ℝ) :
    (qresolvent p A 0 4 0).a = (1:ℝ) ∧
    (qresolvent p A 0 4 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_5_0 (p A : ℝ) :
    (qresolvent p A 0 5 0).a = (1:ℝ) ∧
    (qresolvent p A 0 5 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_6_0 (p A : ℝ) :
    (qresolvent p A 0 6 0).a = (1:ℝ) ∧
    (qresolvent p A 0 6 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_2_0 (p A : ℝ) :
    (qresolvent p A 1 2 0).a = (1:ℝ) ∧
    (qresolvent p A 1 2 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_3_0 (p A : ℝ) :
    (qresolvent p A 1 3 0).a = (1:ℝ) ∧
    (qresolvent p A 1 3 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_4_0 (p A : ℝ) :
    (qresolvent p A 1 4 0).a = (1:ℝ) ∧
    (qresolvent p A 1 4 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_5_0 (p A : ℝ) :
    (qresolvent p A 1 5 0).a = (1:ℝ) ∧
    (qresolvent p A 1 5 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_6_0 (p A : ℝ) :
    (qresolvent p A 1 6 0).a = (1:ℝ) ∧
    (qresolvent p A 1 6 0).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_3_0 (p A : ℝ) :
    (qresolvent p A 2 3 0).a = (1:ℝ) ∧
    (qresolvent p A 2 3 0).b = (1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_4_0 (p A : ℝ) :
    (qresolvent p A 2 4 0).a = (1:ℝ) ∧
    (qresolvent p A 2 4 0).b = (-1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_5_0 (p A : ℝ) :
    (qresolvent p A 2 5 0).a = (1:ℝ) ∧
    (qresolvent p A 2 5 0).b = (-1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_6_0 (p A : ℝ) :
    (qresolvent p A 2 6 0).a = (1:ℝ) ∧
    (qresolvent p A 2 6 0).b = (1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_4_0 (p A : ℝ) :
    (qresolvent p A 3 4 0).a = (1:ℝ) ∧
    (qresolvent p A 3 4 0).b = (1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_5_0 (p A : ℝ) :
    (qresolvent p A 3 5 0).a = (1:ℝ) ∧
    (qresolvent p A 3 5 0).b = (-1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_6_0 (p A : ℝ) :
    (qresolvent p A 3 6 0).a = (1:ℝ) ∧
    (qresolvent p A 3 6 0).b = (-1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_5_0 (p A : ℝ) :
    (qresolvent p A 4 5 0).a = (1:ℝ) ∧
    (qresolvent p A 4 5 0).b = (1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_6_0 (p A : ℝ) :
    (qresolvent p A 4 6 0).a = (1:ℝ) ∧
    (qresolvent p A 4 6 0).b = (-1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_5_6_0 (p A : ℝ) :
    (qresolvent p A 5 6 0).a = (1:ℝ) ∧
    (qresolvent p A 5 6 0).b = (1/5:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_1_1 (p A : ℝ) :
    (qresolvent p A 0 1 1).a = 0 ∧
    (qresolvent p A 0 1 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_2_1 (p A : ℝ) :
    (qresolvent p A 0 2 1).a = (2:ℝ) ∧
    (qresolvent p A 0 2 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_3_1 (p A : ℝ) :
    (qresolvent p A 0 3 1).a = (-1/2:ℝ) ∧
    (qresolvent p A 0 3 1).b = (-1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_4_1 (p A : ℝ) :
    (qresolvent p A 0 4 1).a = (-1/2:ℝ) ∧
    (qresolvent p A 0 4 1).b = (1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_5_1 (p A : ℝ) :
    (qresolvent p A 0 5 1).a = (-1/2:ℝ) ∧
    (qresolvent p A 0 5 1).b = (1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_6_1 (p A : ℝ) :
    (qresolvent p A 0 6 1).a = (-1/2:ℝ) ∧
    (qresolvent p A 0 6 1).b = (-1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_2_1 (p A : ℝ) :
    (qresolvent p A 1 2 1).a = (-2:ℝ) ∧
    (qresolvent p A 1 2 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_3_1 (p A : ℝ) :
    (qresolvent p A 1 3 1).a = (1/2:ℝ) ∧
    (qresolvent p A 1 3 1).b = (1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_4_1 (p A : ℝ) :
    (qresolvent p A 1 4 1).a = (1/2:ℝ) ∧
    (qresolvent p A 1 4 1).b = (-1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_5_1 (p A : ℝ) :
    (qresolvent p A 1 5 1).a = (1/2:ℝ) ∧
    (qresolvent p A 1 5 1).b = (-1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_6_1 (p A : ℝ) :
    (qresolvent p A 1 6 1).a = (1/2:ℝ) ∧
    (qresolvent p A 1 6 1).b = (1/2:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_3_1 (p A : ℝ) :
    (qresolvent p A 2 3 1).a = 0 ∧
    (qresolvent p A 2 3 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_4_1 (p A : ℝ) :
    (qresolvent p A 2 4 1).a = 0 ∧
    (qresolvent p A 2 4 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_5_1 (p A : ℝ) :
    (qresolvent p A 2 5 1).a = 0 ∧
    (qresolvent p A 2 5 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_6_1 (p A : ℝ) :
    (qresolvent p A 2 6 1).a = 0 ∧
    (qresolvent p A 2 6 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_4_1 (p A : ℝ) :
    (qresolvent p A 3 4 1).a = 0 ∧
    (qresolvent p A 3 4 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_5_1 (p A : ℝ) :
    (qresolvent p A 3 5 1).a = 0 ∧
    (qresolvent p A 3 5 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_6_1 (p A : ℝ) :
    (qresolvent p A 3 6 1).a = 0 ∧
    (qresolvent p A 3 6 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_5_1 (p A : ℝ) :
    (qresolvent p A 4 5 1).a = 0 ∧
    (qresolvent p A 4 5 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_6_1 (p A : ℝ) :
    (qresolvent p A 4 6 1).a = 0 ∧
    (qresolvent p A 4 6 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_5_6_1 (p A : ℝ) :
    (qresolvent p A 5 6 1).a = 0 ∧
    (qresolvent p A 5 6 1).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_1_2 (p A : ℝ) :
    (qresolvent p A 0 1 2).a = 0 ∧
    (qresolvent p A 0 1 2).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_2_2 (p A : ℝ) :
    (qresolvent p A 0 2 2).a = (4:ℝ) + (2:ℝ)*A ∧
    (qresolvent p A 0 2 2).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_3_2 (p A : ℝ) :
    (qresolvent p A 0 3 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 0 3 2).b = (1/2:ℝ) + (1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_4_2 (p A : ℝ) :
    (qresolvent p A 0 4 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 0 4 2).b = (-1/2:ℝ) + (-1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_5_2 (p A : ℝ) :
    (qresolvent p A 0 5 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 0 5 2).b = (-1/2:ℝ) + (-1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_6_2 (p A : ℝ) :
    (qresolvent p A 0 6 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 0 6 2).b = (1/2:ℝ) + (1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_2_2 (p A : ℝ) :
    (qresolvent p A 1 2 2).a = (4:ℝ) + (2:ℝ)*A ∧
    (qresolvent p A 1 2 2).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_3_2 (p A : ℝ) :
    (qresolvent p A 1 3 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 1 3 2).b = (1/2:ℝ) + (1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_4_2 (p A : ℝ) :
    (qresolvent p A 1 4 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 1 4 2).b = (-1/2:ℝ) + (-1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_5_2 (p A : ℝ) :
    (qresolvent p A 1 5 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 1 5 2).b = (-1/2:ℝ) + (-1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_6_2 (p A : ℝ) :
    (qresolvent p A 1 6 2).a = (3/2:ℝ) + (-1/2:ℝ)*A ∧
    (qresolvent p A 1 6 2).b = (1/2:ℝ) + (1/2:ℝ)*A := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_3_2 (p A : ℝ) :
    (qresolvent p A 2 3 2).a = (-4:ℝ) + (-2:ℝ)*p ∧
    (qresolvent p A 2 3 2).b = (-11/5:ℝ) + (-4/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_4_2 (p A : ℝ) :
    (qresolvent p A 2 4 2).a = (-4:ℝ) + (-2:ℝ)*p ∧
    (qresolvent p A 2 4 2).b = (11/5:ℝ) + (4/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_5_2 (p A : ℝ) :
    (qresolvent p A 2 5 2).a = (-4:ℝ) + (-2:ℝ)*p ∧
    (qresolvent p A 2 5 2).b = (11/5:ℝ) + (4/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_6_2 (p A : ℝ) :
    (qresolvent p A 2 6 2).a = (-4:ℝ) + (-2:ℝ)*p ∧
    (qresolvent p A 2 6 2).b = (-11/5:ℝ) + (-4/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_4_2 (p A : ℝ) :
    (qresolvent p A 3 4 2).a = (-3/2:ℝ) + (1:ℝ)*p ∧
    (qresolvent p A 3 4 2).b = (-7/10:ℝ) + (1/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_5_2 (p A : ℝ) :
    (qresolvent p A 3 5 2).a = (-3/2:ℝ) + (1:ℝ)*p ∧
    (qresolvent p A 3 5 2).b = (7/10:ℝ) + (-1/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_6_2 (p A : ℝ) :
    (qresolvent p A 3 6 2).a = (1:ℝ) + (2:ℝ)*p ∧
    (qresolvent p A 3 6 2).b = (1/5:ℝ) + (-6/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_5_2 (p A : ℝ) :
    (qresolvent p A 4 5 2).a = (1:ℝ) + (2:ℝ)*p ∧
    (qresolvent p A 4 5 2).b = (-1/5:ℝ) + (6/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_6_2 (p A : ℝ) :
    (qresolvent p A 4 6 2).a = (-3/2:ℝ) + (1:ℝ)*p ∧
    (qresolvent p A 4 6 2).b = (7/10:ℝ) + (-1/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_5_6_2 (p A : ℝ) :
    (qresolvent p A 5 6 2).a = (-3/2:ℝ) + (1:ℝ)*p ∧
    (qresolvent p A 5 6 2).b = (-7/10:ℝ) + (1/5:ℝ)*p := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_1_3 (p A : ℝ) :
    (qresolvent p A 0 1 3).a = 0 ∧
    (qresolvent p A 0 1 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_2_3 (p A : ℝ) :
    (qresolvent p A 0 2 3).a = (6:ℝ) + (8:ℝ)*A ∧
    (qresolvent p A 0 2 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_3_3 (p A : ℝ) :
    (qresolvent p A 0 3 3).a = (-3/2:ℝ) + (-2:ℝ)*A ∧
    (qresolvent p A 0 3 3).b = (-3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_4_3 (p A : ℝ) :
    (qresolvent p A 0 4 3).a = (-3/2:ℝ) + (-2:ℝ)*A ∧
    (qresolvent p A 0 4 3).b = (3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_5_3 (p A : ℝ) :
    (qresolvent p A 0 5 3).a = (-3/2:ℝ) + (-2:ℝ)*A ∧
    (qresolvent p A 0 5 3).b = (3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_6_3 (p A : ℝ) :
    (qresolvent p A 0 6 3).a = (-3/2:ℝ) + (-2:ℝ)*A ∧
    (qresolvent p A 0 6 3).b = (-3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_2_3 (p A : ℝ) :
    (qresolvent p A 1 2 3).a = (-6:ℝ) + (-8:ℝ)*A ∧
    (qresolvent p A 1 2 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_3_3 (p A : ℝ) :
    (qresolvent p A 1 3 3).a = (3/2:ℝ) + (2:ℝ)*A ∧
    (qresolvent p A 1 3 3).b = (3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_4_3 (p A : ℝ) :
    (qresolvent p A 1 4 3).a = (3/2:ℝ) + (2:ℝ)*A ∧
    (qresolvent p A 1 4 3).b = (-3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_5_3 (p A : ℝ) :
    (qresolvent p A 1 5 3).a = (3/2:ℝ) + (2:ℝ)*A ∧
    (qresolvent p A 1 5 3).b = (-3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_6_3 (p A : ℝ) :
    (qresolvent p A 1 6 3).a = (3/2:ℝ) + (2:ℝ)*A ∧
    (qresolvent p A 1 6 3).b = (3/4:ℝ) := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_3_3 (p A : ℝ) :
    (qresolvent p A 2 3 3).a = 0 ∧
    (qresolvent p A 2 3 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_4_3 (p A : ℝ) :
    (qresolvent p A 2 4 3).a = 0 ∧
    (qresolvent p A 2 4 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_5_3 (p A : ℝ) :
    (qresolvent p A 2 5 3).a = 0 ∧
    (qresolvent p A 2 5 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_6_3 (p A : ℝ) :
    (qresolvent p A 2 6 3).a = 0 ∧
    (qresolvent p A 2 6 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_4_3 (p A : ℝ) :
    (qresolvent p A 3 4 3).a = 0 ∧
    (qresolvent p A 3 4 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_5_3 (p A : ℝ) :
    (qresolvent p A 3 5 3).a = 0 ∧
    (qresolvent p A 3 5 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_6_3 (p A : ℝ) :
    (qresolvent p A 3 6 3).a = 0 ∧
    (qresolvent p A 3 6 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_5_3 (p A : ℝ) :
    (qresolvent p A 4 5 3).a = 0 ∧
    (qresolvent p A 4 5 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_6_3 (p A : ℝ) :
    (qresolvent p A 4 6 3).a = 0 ∧
    (qresolvent p A 4 6 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_5_6_3 (p A : ℝ) :
    (qresolvent p A 5 6 3).a = 0 ∧
    (qresolvent p A 5 6 3).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_1_4 (p A : ℝ) :
    (qresolvent p A 0 1 4).a = (2:ℝ)*A^2 ∧
    (qresolvent p A 0 1 4).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_2_4 (p A : ℝ) :
    (qresolvent p A 0 2 4).a = (8:ℝ) + (20:ℝ)*A + (4:ℝ)*A^2 ∧
    (qresolvent p A 0 2 4).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_3_4 (p A : ℝ) :
    (qresolvent p A 0 3 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 0 3 4).b = (3/4:ℝ) + (5/4:ℝ)*A + (-1/2:ℝ)*p*A + (-1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_4_4 (p A : ℝ) :
    (qresolvent p A 0 4 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 0 4 4).b = (-3/4:ℝ) + (-5/4:ℝ)*A + (1/2:ℝ)*p*A + (1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_5_4 (p A : ℝ) :
    (qresolvent p A 0 5 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 0 5 4).b = (-3/4:ℝ) + (-5/4:ℝ)*A + (1/2:ℝ)*p*A + (1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_0_6_4 (p A : ℝ) :
    (qresolvent p A 0 6 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 0 6 4).b = (3/4:ℝ) + (5/4:ℝ)*A + (-1/2:ℝ)*p*A + (-1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_2_4 (p A : ℝ) :
    (qresolvent p A 1 2 4).a = (8:ℝ) + (20:ℝ)*A + (4:ℝ)*A^2 ∧
    (qresolvent p A 1 2 4).b = 0 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_3_4 (p A : ℝ) :
    (qresolvent p A 1 3 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 1 3 4).b = (3/4:ℝ) + (5/4:ℝ)*A + (-1/2:ℝ)*p*A + (-1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_4_4 (p A : ℝ) :
    (qresolvent p A 1 4 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 1 4 4).b = (-3/4:ℝ) + (-5/4:ℝ)*A + (1/2:ℝ)*p*A + (1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_5_4 (p A : ℝ) :
    (qresolvent p A 1 5 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 1 5 4).b = (-3/4:ℝ) + (-5/4:ℝ)*A + (1/2:ℝ)*p*A + (1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_1_6_4 (p A : ℝ) :
    (qresolvent p A 1 6 4).a = (7/4:ℝ) + (5/4:ℝ)*A + (-5/2:ℝ)*p*A + (3/2:ℝ)*A^2 ∧
    (qresolvent p A 1 6 4).b = (3/4:ℝ) + (5/4:ℝ)*A + (-1/2:ℝ)*p*A + (-1/2:ℝ)*A^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_3_4 (p A : ℝ) :
    (qresolvent p A 2 3 4).a = (281/8:ℝ) + (113/4:ℝ)*p + (9/2:ℝ)*p^2 ∧
    (qresolvent p A 2 3 4).b = (619/40:ℝ) + (51/4:ℝ)*p + (19/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_4_4 (p A : ℝ) :
    (qresolvent p A 2 4 4).a = (281/8:ℝ) + (113/4:ℝ)*p + (9/2:ℝ)*p^2 ∧
    (qresolvent p A 2 4 4).b = (-619/40:ℝ) + (-51/4:ℝ)*p + (-19/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_5_4 (p A : ℝ) :
    (qresolvent p A 2 5 4).a = (281/8:ℝ) + (113/4:ℝ)*p + (9/2:ℝ)*p^2 ∧
    (qresolvent p A 2 5 4).b = (-619/40:ℝ) + (-51/4:ℝ)*p + (-19/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_2_6_4 (p A : ℝ) :
    (qresolvent p A 2 6 4).a = (281/8:ℝ) + (113/4:ℝ)*p + (9/2:ℝ)*p^2 ∧
    (qresolvent p A 2 6 4).b = (619/40:ℝ) + (51/4:ℝ)*p + (19/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_4_4 (p A : ℝ) :
    (qresolvent p A 3 4 4).a = (35/8:ℝ) + (-13/4:ℝ)*p + (3/2:ℝ)*p^2 ∧
    (qresolvent p A 3 4 4).b = (79/40:ℝ) + (-5/4:ℝ)*p + (-1/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_5_4 (p A : ℝ) :
    (qresolvent p A 3 5 4).a = (35/8:ℝ) + (-13/4:ℝ)*p + (3/2:ℝ)*p^2 ∧
    (qresolvent p A 3 5 4).b = (-79/40:ℝ) + (5/4:ℝ)*p + (1/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_3_6_4 (p A : ℝ) :
    (qresolvent p A 3 6 4).a = (1:ℝ) + (8:ℝ)*p^2 ∧
    (qresolvent p A 3 6 4).b = (2/5:ℝ) + (-1:ℝ)*p + (-12/5:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_5_4 (p A : ℝ) :
    (qresolvent p A 4 5 4).a = (1:ℝ) + (8:ℝ)*p^2 ∧
    (qresolvent p A 4 5 4).b = (-2/5:ℝ) + (1:ℝ)*p + (12/5:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_4_6_4 (p A : ℝ) :
    (qresolvent p A 4 6 4).a = (35/8:ℝ) + (-13/4:ℝ)*p + (3/2:ℝ)*p^2 ∧
    (qresolvent p A 4 6 4).b = (-79/40:ℝ) + (5/4:ℝ)*p + (1/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

theorem edge_5_6_4 (p A : ℝ) :
    (qresolvent p A 5 6 4).a = (35/8:ℝ) + (-13/4:ℝ)*p + (3/2:ℝ)*p^2 ∧
    (qresolvent p A 5 6 4).b = (79/40:ℝ) + (-5/4:ℝ)*p + (-1/10:ℝ)*p^2 := by
  constructor <;>
    norm_num [qresolvent,qden0,qedge,qchart,qdot,qadd,qscale,qb,qh,qk,qv,
      qC,qSin,qS2,qs,Surd.scalar,Surd.inversed] <;> ring

end Sphere.Proofs.M613Work.ArithmeticRows
