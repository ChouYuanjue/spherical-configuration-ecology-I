import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereWork.M818.OddAssembly
import SphereWork.M818.M2BlockPos

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere.Proofs.M818Work.OddGeom

theorem verifiedM818 (hM125 : M125) (hM446 : M446) (hM201 : M201) (hM202 : M202) : M818 := by
  refine M818_of_block_ineq hM125 hM446 hM201 hM202 ?_
  intro f q hfin hfam hqlo hqhi
  exact block_ineq_of_finiteSpectrum f q hfin hfam hqlo hqhi

end Sphere.Proofs
