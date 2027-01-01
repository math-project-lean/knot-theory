import KnotHolonomy.ContractRevision20261030.ActualReferencePairHighTransfer
import KnotHolonomy.ContractRevision20261030.HilbertIndexFromLowerLifts

/-!
SOURCE_ONLY until a matching full kernel-on receipt exists.

Exact index transport to the original order-m source and genuine
order-(m-1) scalar/self-dual target, conditional on the two actual lifts
that still have to be proved. These intermediate obligations are not new
final-contract Inputs. No numerical index calibration is supplied here.
All readouts are the existing same-core maps; their injectivity and density
are reused from complete kernel-on proofs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairHighIndex
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open HilbertIndexFromLowerLifts

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
/-- The original high and low-pair indices agree once the exact two
physical lift obligations are supplied. Their common value stays open. -/
theorem actualReference_fredholm_index_eq_of_pair_lifts
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hpair : (actualReferencePairOutput S D0).IsFredholm)
    (hrange : ∀ y : actualGraphTarget S,
      actualHighToBaseTarget S y ∈ (actualReferencePairOutput S D0).range →
        y ∈ D0.range)
    (hkernel : ∀ z : actualReferencePairSpace S D0,
      actualReferencePairOutput S D0 z = 0 →
        ∃ x : actualGraphSource S, actualReferenceHighToPair S D0 x = z) :
    D0.IsFredholm ∧ D0.index = (actualReferencePairOutput S D0).index := by
  letI : CompleteSpace (actualGraphSource S) :=
    (revisedSourceSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  letI : CompleteSpace (actualGraphTarget S) :=
    (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  let NX : NormedSpace ℝ (actualGraphSource S) := inferInstance
  let IX : InnerProductSpace ℝ (actualGraphSource S) :=
    { (inferInstance : InnerProductSpace ℝ (actualGraphSource S)) with
      toNormedSpace := NX }
  have hgeneric := @hilbert_fredholm_index_eq_of_dense_commuting_lifts
    (actualGraphSource S) (actualGraphTarget S)
    (actualReferencePairSpace S D0) (actualAuxiliaryTarget S)
    inferInstance IX inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
  exact hgeneric D0 (actualReferencePairOutput S D0)
    (actualReferenceHighToPair S D0) (actualHighToBaseTarget S)
    (actualReferenceHighToPair_injective S hS D0)
    (actualHighToBaseTarget_injective S hS)
    (actualHighToBaseTarget_dense S)
    (fun x => (actualReferencePairOutput_high S D0 x).symm)
    hpair hrange hkernel

#print axioms actualReference_fredholm_index_eq_of_pair_lifts
end KnotHolonomy.ContractRevision20261030.ActualReferencePairHighIndex
end
