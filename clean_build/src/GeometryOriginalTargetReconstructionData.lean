import GeometryOriginalTargetMatrices
import GeometryNativeProductTransport
import GeometryTargetInverseSelfDual
import NativePacketOriginalTargetStage
import GeometryStageInstances
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 80000
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Set Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance p038TargetReconstructionDataTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p038TargetReconstructionDataMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p038TargetReconstructionDataBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p038TargetReconstructionDataT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native



namespace P038TargetLocalized
open NativeFiniteJets NativeTargetJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "R2" => (P).D29.tensor.ordered 2

local notation "F0" => (fun j => NativeOrdered 4 0 (F j))
local notation "F2" => (fun j => NativeAlternating 4 2 (F j))
local notation "RP" => P038.NativeProductTransport.transport A F0 F2 (R0).toNativeLinearTransport (Ra).toNativeLinearTransport

/-- Literal product of the original scalar-0 and alternating-2 transports. -/
def reconstructionTransport : NativeLinearTransport A (fun j => P038.TargetCoefficientEnergy.Fibre 4 (F j)) := RP

def reconstructionTransportLaws : GG29Construction.TransportLaws A Q.D7.laws
    (fun j => P038.TargetCoefficientEnergy.Fibre 4 (F j))
    (reconstructionTransport x d n S hS hAb pos anchor hn Q hReduction) :=
  P038.NativeProductTransport.laws A Q.D7.laws F0 F2 (R0).toNativeLinearTransport (Ra).toNativeLinearTransport
    ((P).D29.tensor.ordered_laws 0) ((P).D29.tensor.alternating_laws 2)

theorem reconstructionTransport_smooth (a : (A).Arrow) :
    ContDiffOn ℝ ∞ ((reconstructionTransport x d n S hS hAb pos anchor hn Q hReduction).overlap a)
      ((A).arrowDomain a) :=
  P038.NativeProductTransport.overlap_smooth A F0 F2 (R0).toNativeLinearTransport (Ra).toNativeLinearTransport
    (P038NativePacketOriginal.original_ordered_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction 0)
    (P038NativePacketOriginalTarget.original_alternating_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction) a

/-- The physical inverse target frame, with its scalar converted to the
original ordered rank0 coefficient type. -/
def reconstructionInverse (i : (A).Chart) (z : E4) :
    NativeE 12 →L[ℝ] P038.TargetCoefficientEnergy.Fibre 4 (F i) :=
  ((((continuousMultilinearCurryFin0 ℝ E4 (F i)).toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ (NativeAlternating 4 2 (F i)))).symm.toContinuousLinearMap).comp
    (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z)

theorem reconstructionInverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (reconstructionInverse x d n S hS hAb pos anchor hn Q hReduction i) ((A).domain i) :=
  contDiffOn_const.clm_comp (originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i)

theorem reconstructionInverse_selfDual (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) (w : NativeE 12) :
    (H).star i z (reconstructionInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2 =
      (reconstructionInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2 :=
  originalPhysicalTargetInverse_selfDual x d n S hS hAb pos anchor hn Q hReduction i z hz w

/-- Exact inverse on the genuine original scalar/selfdual field. -/
theorem reconstructionInverse_physicalCore (i : (A).Chart) (K : Set E4)
    (s : Stage x d n S hS hAb pos anchor hn Q hReduction i K) (z : E4) (hz : z ∈ (A).domain i) :
    reconstructionInverse x d n S hS hAb pos anchor hn Q hReduction i z
      (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z
        (s.val.1.val i z 0,s.val.2.val.val i z)) =
      P038.TargetChartCore.nativeField R0 Ra R2 H i K s z := by
  let p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i ⟨z,hz⟩ :=
    (s.val.1.val i z 0,⟨s.val.2.val.val i z,s.val.2.property i z hz⟩)
  let e := ((continuousMultilinearCurryFin0 ℝ E4 (F i)).toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ (NativeAlternating 4 2 (F i)))
  change e.symm (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z
    (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z (p.1,p.2.val))) = _
  rw [originalPhysicalTarget_inverse_target x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩ p]
  change e.symm (e (P038.TargetChartCore.nativeField R0 Ra R2 H i K s z)) = _
  exact e.symm_apply_apply _

end P038TargetLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306
