import P043RotationIncomingTensor
import P043IncomingPhysicalChannel
import P043AlternatingTwoProjection
import P043RotationHodgePostcompose
import P043RotationIncomingSourceMetric
import P043RotationOutgoingCapSource
import P043RotationNativeAlternation
import P043RotationRestrictedSigned
import P053E29OriginalLocalCore
import P043OutgoingPhysicalChannel
import P043RotationOutgoingPhysicalSourceBase
import P037OutgoingPairedMetric

set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! N04 physical cap-target assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/

/-! Preserved helper module: P043RotationOutgoingTensorSource. -/
section P043N04CapTargetAssemblyPart3


/-! Every ordered rank of an actual outgoing signed core is read in the
unchanged original normalized cap coordinates and D29 coefficient family.
This is the common source of rank-zero and genuine rank-two target fields. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates P043RotationNativeLocalField P043RotationOutgoingCapSource

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance outT2 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance outTopo : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "V" => InitialFibre x d S hS hAb anchor
local instance outNormGroup : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outProduct : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "frame" => initialFrame S hS hAb anchor
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS

def ordered {r : ℕ} (s : CapCore x d n S hS hAb anchor hn w r)
    (q : actual962FullPiece x d n) (z : E4) : NativeOrdered 4 r AdjointModel := by
  letI := CS
  exact P043RotationNativeSourceFields.ordered x d S hS hAb anchor (𝓡 4) C cover (param q) s z

theorem ordered_apply {r : ℕ} (s : CapCore x d n S hS hAb anchor hn w r)
    (q : actual962FullPiece x d n) (z : E4) (v : Fin r → E4) :
    letI := CS
    ordered x d n S hS hAb anchor hn w s q z v =
      (frame).symm (localField x d S hS hAb anchor (𝓡 4) C cover s (param q) z v) := by
  letI := CS
  exact P043RotationNativeSourceFields.ordered_apply x d S hS hAb anchor (𝓡 4) C cover (param q) s z v

theorem ordered_smooth {r : ℕ} (s : CapCore x d n S hS hAb anchor hn w r)
    (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ (ordered x d n S hS hAb anchor hn w s q)
      (outgoing809NormalizedChart x d n S hn q).domain := by
  letI := CS
  exact (P043RotationNativeSourceFields.ordered_smooth x d S hS hAb anchor (𝓡 4) C cover
    (param q) s).mono (fun z hz=>
      P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z hz)

theorem ordered_covariant {r : ℕ} (s : CapCore x d n S hS hAb anchor hn w r)
    (hs : CapSigned x d n S hS hAb anchor hn w D26 s)
    (q t : actual962FullPiece x d n)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (Sum.inl q) (Sum.inl t))
    (z : E4) (hz : z∈A.base.source) (v : Fin r → E4) :
    letI := CS
    ordered x d n S hS hAb anchor hn w s t (A.base z) (fun j => fderiv ℝ A.base z (v j)) =
      (QF).E A z (ordered x d n S hS hAb anchor hn w s q z v) := by
  letI := CS
  have hq := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z
    (A.source hz)
  have ht := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS t (A.base z)
    (A.target (A.base.map_source hz))
  have he := P043RotationNativeSourceFields.ordered_covariant x d S hS hAb anchor (𝓡 4) C cover
    (param q) D26 base s hs (param t) A.base (A.outgoing.index z) z hq ht
    (A.smooth.contDiffAt (A.base.open_source.mem_nhds hz))
    (P043RotationOutgoingCapParameter.arrow_germ x d n hn S anchor w.B hS
      w.Q.D7.charts.beta q t A z hz) v
  have hc : (QF).E A z=P026FullModelPieces.capAction (S:=S) anchor (A.outgoing.index z) :=
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.ordinary.caps_prescribed.2 A z
  exact he.trans (congrArg (fun E : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>
    E (ordered x d n S hS hAb anchor hn w s q z v)) hc.symm)

#print axioms ordered_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource
end

end P043N04CapTargetAssemblyPart3

