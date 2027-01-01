import OperatorSquare
import ModelRow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false

open Set
open Topology
open scoped ContDiff

namespace Knot036.Chart

theorem add_test {U : Set Plane} {f g : Plane → Fibre}
    (hf : TestIn U f) (hg : TestIn U g) : TestIn U (fun z => f z + g z) := by
  have hs : tsupport (fun z => f z + g z) ⊆ tsupport f ∪ tsupport g := by
    apply closure_minimal _ ((isClosed_tsupport f).union (isClosed_tsupport g))
    intro z hz
    by_contra hn
    have hnf : z ∉ tsupport f := fun hfz => hn (Or.inl hfz)
    have hng : z ∉ tsupport g := fun hgz => hn (Or.inr hgz)
    exact hz (by
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hnf, image_eq_zero_of_notMem_tsupport hng, add_zero])
  have hc := (show IsCompact (tsupport f) from hf.2.1).union
    (show IsCompact (tsupport g) from hg.2.1)
  exact ⟨hf.1.add hg.1, hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (union_subset hf.2.2 hg.2.2)⟩

theorem add_confined {L : Set Plane} {F G : Kernel} (hf : Confined L F) (hg : Confined L G) :
    Confined L (fun t y z => F t y z + G t y z) := by
  refine ⟨hf.compact, hf.jointly.add hg.jointly, ?_, ?_⟩
  · intro t ht y hy z
    change F t y z + G t y z = 0
    rw [hf.left t ht y hy z, hg.left t ht y hy z, add_zero]
  · intro t ht y z hz
    change F t y z + G t y z = 0
    rw [hf.right t ht y z hz, hg.right t ht y z hz, add_zero]

theorem run_test (U : Set Plane) (hu : IsOpen U) (A : FirstMatrix) (B : ZeroMatrix)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (f : Plane → Fibre) (hf : TestIn U f) : TestIn U (operate A B f) :=
  hf.forward A B hu hA hB

theorem back_run (U : Set Plane) (hu : IsOpen U) (A : FirstMatrix) (B : ZeroMatrix)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (F : Kernel) (hF : ∀ t y, TestIn U (F t y)) :
    backField A B F = runField (oppA A) (oppB A B) F := by
  funext t y z
  change reverseOp A B (F t y) z = operate (oppA A) (oppB A B) (F t y) z
  by_cases hz : z ∈ U
  · exact reverse_apply A B U hu hA (F t y) (hF t y).1.contDiffOn z hz
  · have hSource : z ∉ tsupport (F t y) := fun h => hz ((hF t y).2.2 h)
    have hBack : z ∉ tsupport (reverseOp A B (F t y)) :=
      fun h => hSource (reverseOp_support A B (F t y) h)
    have hRun : z ∉ tsupport (operate (oppA A) (oppB A B) (F t y)) :=
      fun h => hSource (operate_support (oppA A) (oppB A B) (F t y) h)
    exact (image_eq_zero_of_notMem_tsupport hBack).trans
      (image_eq_zero_of_notMem_tsupport hRun).symm

#print axioms add_test
#print axioms add_confined
#print axioms run_test
#print axioms back_run

end Knot036.Chart
