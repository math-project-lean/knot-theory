import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P043RotationIncomingInverseSupport
variable {r : ℕ} (v : P043RotationFullOrderedSection.Data (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "FB" => P043RotationBetaTransport.family (betaEq) (QF)
local notation "wdata" => P043RotationBetaTransport.ordered (betaEq) (QF) v

theorem family_noncap {i j : P026NoncapBundle.Index x d n S}
    (A : Arrow x d n S hn w.B.D.charts.beta (.inr (.inr i)) (.inr (.inr j))) (z : E4) :
    (FB).E A z = A.noncap.transition z := by
  k036_done @P043RotationBetaTransport.noncap.{u} _ _ _ _ _ _ _ (betaEq) (QF)
    (@P043RotationOriginalSource.coefficient_noncap.{u} x d n S hn anchor w hS hAb pos hR)
    i j A z

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)

def retain : OriginalCore S r R := by
  k036_bind (@P043RotationTensorInverseFactory.core.{u} x d n S hn anchor w.B (FB) r)
    from_slots [(wdata), (@family_noncap.{u} x d n S hS hAb anchor hn w pos hR), R]

theorem retain_physical :
    physicalTensor S R (retain x d n S hS hAb anchor hn w pos hR v R) =
      P043RotationTensorWeighted.tensor x d n S hn w.B.D.charts (FB) (wdata)
        (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B) := by
  k036_bind (@P043RotationTensorInverseFactory.core_physical.{u} x d n S hn anchor w.B (FB) r)
    from_slots [(wdata), (@family_noncap.{u} x d n S hS hAb anchor hn w pos hR), R]

theorem data_transport (i : Normalized809Index x d n S) (z : E4) :
    (wdata).value i z = v.value i z := P043RotationBetaTransport.ordered_read (betaEq) (QF) v i z

variable [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
def capLeft (a : incomingCapBall) :=
  P043RotationIncomingCompactInverse.core n x d S hS hAb anchor hn D26
    w.Q.D7.charts.beta (QF) v
    (fun A z => (P).D29.ordinary.caps_prescribed.1 A z) a
    (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B)
    (supportSet x d n S hn anchor w.B)
    (supportSet_compact x d n S hn anchor w.B)
    (supportSet_domain x d n S hn anchor w.B a)
    (cutoff_zero x d n S hn anchor w.B a)
    (P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B (.inr (.inl a)))

def capRight :=
  P043RotationOutgoingInverse.core x d n hn S hS hAb anchor w.B D26 w.Q.D7.charts.beta
    (QF) v (fun A z => (P).D29.ordinary.caps_prescribed.2 A z)

#print axioms family_noncap
#print axioms retain
#print axioms retain_physical
#print axioms data_transport
#print axioms capLeft
#print axioms capRight
end Knot036.SelectedOutput
end
