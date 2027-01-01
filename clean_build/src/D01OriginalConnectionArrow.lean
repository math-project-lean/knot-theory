import D01ThetaSourceForm
import P030ActualW04GG37

/-! The actual original connection's covariance is produced by the same
P026 C0 and D31. It is not an additional analytic premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.D01Theta
open NativeFiniteJets D01NativeCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext GG28Construction
open P026Connection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  GG39bOriginalPartition.instT2SpaceActualTwoCapAttachmentCompletion_gG39bOriginalCorePartition x d n S
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction

/-- Same C0, D7, D8, actual D28 and D31 supply the all-slot first derivative
law used by the genuine W04 reference connection and the compact I13 channel.
No hCovC premise is accepted. -/
theorem originalConnection_first_arrow :
    ActualFirstCovariantArrowLaw (P).D28.native
      (Analytic.W04.originalConnection x d n S hS hAb anchor hn Q) := by
  exact original_first_arrow Q.D7.native Q.D8.metric
    (selectedFibre x d n S hS hAb anchor hn Q.D7) (P).D28.native
    (selectedCoefficients x d S hS hAb anchor hn Q.D7) (P).D31

#print axioms originalConnection_first_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.D01Theta
end
