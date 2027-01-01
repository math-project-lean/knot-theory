import P043RotationIncomingCompactInverse
import P043RotationIncomingInverseSupport
import P043RotationCompactFullData

/-! The actual gC→incoming-cap inverse column. Every support, smoothness
and coefficient datum is supplied from the unchanged same-Q compact
core and the original finite incoming geometry. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001
open P037OriginalFlat P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR


def fullData (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) :
    P043RotationFullOrderedSection.Data
      (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) 1 :=
  P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s

def core (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) (a : incomingCapBall) :=
  P043RotationIncomingCompactInverse.core n x d S hS hAb anchor hn D26
    w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR s)
    (fun A z=>(D).D29.ordinary.caps_prescribed.1 A z) a
    (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B)
    (P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B)
    (P043RotationIncomingInverseSupport.supportSet_compact x d n S hn anchor w.B)
    (P043RotationIncomingInverseSupport.supportSet_domain x d n S hn anchor w.B a)
    (P043RotationIncomingInverseSupport.cutoff_zero x d n S hn anchor w.B a)
    (P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B (.inr (.inl a)))

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
