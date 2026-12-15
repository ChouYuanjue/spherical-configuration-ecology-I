import SphereWork.M703.Core

namespace Sphere.Work.M703.S00

def box : Box4 := ⟨⟨0, 1924145349⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩
def tree : BoxTree := (.split 0 (962072674) .bad (.split 1 (962072674) .bad (.split 2 (962072674) .bad (.pass 10 [(4, [(4, 4265759), (6, 4265759)])]))))

lemma ok : checkTree box tree = true := by decide +kernel

end Sphere.Work.M703.S00
