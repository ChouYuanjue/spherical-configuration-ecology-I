import SphereTasks.Part6
import SphereWork.M625.Conclusion

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM625 (hM611 : M611) (hM615 : M615) (hM621 : M621) (hM622 : M622)
    (hM623 : M623) (hM624 : M624) (hM610 : M610) (hM612 : M612) (hM613 : M613) : M625 := by
  obtain ⟨L,c,W,P,h⟩ := M625.choose_model hM611 hM615 hM621 hM622 hM623 hM624 hM610 hM612
  exact M625.finish_model hM611 h hM613

end Sphere.Proofs
