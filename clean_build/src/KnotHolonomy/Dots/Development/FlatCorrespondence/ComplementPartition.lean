import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldCover
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Genuine smooth partitions on the actual open complement

The required sigma-compactness is discharged from the inherited locally compact
second-countable geometry. The partition theorem concerns the existing actual
cover and native manifold; no cocycle realization or cohomology conclusion is
assumed in these geometric inputs.
-/
noncomputable section
open scoped Manifold ContDiff
open Set Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The actual open complement has the sigma-compactness required by the native
smooth partition-of-unity theorem. -/
theorem complement_sigmaCompact (K : Representative) : SigmaCompactSpace (Complement K) := by
  let : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  infer_instance

/-- Every supplied actual simply connected open cover admits a genuine native
smooth subordinate partition on the entire actual complement. -/
theorem complement_exists_smoothPartition (K : Representative) {ι : Type*}
    (C : SimplyConnectedOpenCover (Complement K) ι) :
    ∃ φ : SmoothPartitionOfUnity ι (𝓡 3) (Complement K) univ, φ.IsSubordinate C.baseSet := by
  let : SigmaCompactSpace (Complement K) := complement_sigmaCompact K
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ C.baseSet C.isOpen_baseSet
  intro x _
  exact mem_iUnion_of_mem (C.indexAt x) (C.mem_baseSet_at x)

end KnotHolonomy.Dots.Development.FlatCorrespondence
