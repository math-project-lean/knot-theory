import KnotHolonomy.ContractRevision20261030.ActualReferenceCoreTargetReadout
import KnotHolonomy.ContractRevision20261030.ActualReferencePairLogTensor
import KnotHolonomy.ContractRevision20261030.ActualTargetLowerH0PhysicalReadout

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The bounded local readouts on the closed pair agree with the original
smooth m-core physical tensor, the original logarithmic weight term,
and the same genuine scalar/self-dual output. These are only dense-core
identifications; the weak equation on the closed pair is proved later
by continuity. No derivative of an arbitrary pair element is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairCoreReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualReferencePairClosure ActualReferencePairLogTensor
open ActualCanonicalH0PhysicalReadout ActualTargetLowerH0PhysicalReadout
open ActualAuxiliaryTargetH0Linear ActualReferenceCoreTargetReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

variable (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order)

theorem actualReferencePairValue_core_physical :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1)
      (actualReferencePairValue S D0
        (actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)))
      b.val.val :=
  actualPhysicalH0_of_zeroJet_eq S 1 S.order _
    (actualBracketCoreElement S 1 S.order b) b.val.val rfl
    (originalCore_physical_self S 1 S.order b)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

theorem actualReferencePairLogTensor_core_physical :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualReferencePairLogTensorMap S hS hphi D0
        (actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)))
      (nativeLogTensor S.bundle S.weight b.val.val) :=
  actualReferencePairLogTensor_physical S hS hphi D0 _ b.val.val
    (actualReferencePairValue_core_physical S D0 b)

include hS hphi in
theorem actualReferencePairOutput_core_physical
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) :
    let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) b.val.val b.val.property.1 S.weight
    let x := actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
      (nativeTensorTraceLast S.metricData.metric T) ∧
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) := by
  dsimp only
  rw [actualReferencePairOutput_high]
  exact actualTargetReadout_lowerH0_physical S _ _
    (actualReferenceCore_targetReadout S hS hphi D0 hD0 b)

#print axioms actualReferencePairValue_core_physical
#print axioms actualReferencePairLogTensor_core_physical
#print axioms actualReferencePairOutput_core_physical
end KnotHolonomy.ContractRevision20261030.ActualReferencePairCoreReadout
end
