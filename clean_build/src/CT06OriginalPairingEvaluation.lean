import CT06OriginalNativeDuality
import CT06NativeEvaluation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalPairingEvaluation

open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open CT06NativeCapHomology CT06RelativeCap24Cycle
open CT06OriginalRelativeCochains CT06OriginalNativeDuality CT06NativeEvaluation

variable {K : Representative} (d : ImmersedDisk K)

/-- Every original hQ evaluates the first cap-dual slot on the second original
integral H2 class, with the actual quotient-defined native evaluation. -/
theorem original_hQ_native_evaluation
    (zW : Chain 4 (GlobalBlowup d))
    (hzW : SupportedIn 3 (originalBoundary d)
      ((integralSingularChains (GlobalBlowup d)).d 4 3 zW))
    (Q : IntersectionForm d) (hQ : RealizesIntersection d zW Q)
    (a : Hco ℤ (pair (GlobalBlowup d) (originalBoundary d)))
    (k : integralSingularHomology 2 (GlobalBlowup d)) :
    Q (sourceCapDuality (GlobalBlowup d) (originalBoundary d) zW hzW a) k =
      evaluate (pair (GlobalBlowup d) (originalBoundary d)) a k := by
  obtain ⟨ar, rfl⟩ :=
    moduleHomologyClass_surjective (SCco ℤ (pair (GlobalBlowup d) (originalBoundary d))) a
  obtain ⟨kr, rfl⟩ :=
    moduleHomologyClass_surjective (SCabs ℤ (pair (GlobalBlowup d) (originalBoundary d))) k
  rw [evaluate_ofReps]
  exact original_hQ_native_readback d zW hzW Q hQ ar kr

#print axioms original_hQ_native_evaluation

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalPairingEvaluation
