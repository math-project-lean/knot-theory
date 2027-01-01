import GenuineSignedNativeAxisRemovalPass2
import ActualSignedActiveWindow
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
def Actual798OutgoingSignedField (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ):Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ∃ r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n), IsOpen U ∧
    ∃ E:punctBox (a:=a) (R:=r) ≃ₜ U, ∃H:Outgoing794Posting x d n S p a r U E,
    (∀s:ℝ,0<s → s≤r → Actual794FixedEndpointRemoval x d n S p a s) ∧
    ActiveOriginalSignedSubbox x d a r (fun q=>(E q).val.val.1) β ∧
    Outgoing794Forward x d n S hn p a r U E H g β ∧ Outgoing794Inverse x d n S hn p a r U E H g β
theorem actual798OutgoingSignedField_supplied
    (hn:0<n) (hS:S.GeometryConditions) (pos:PositiveNormalConvention S)
    (p:Completion.Surface d.disk) (a:axisPlane) (ha:a.val∈(S.atlas.charts p).chart.chart.source)
    (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k0)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ) (inside:k0.2.val<β) (deck:originalOutgoingDeckMetricInvariant x d n hn g):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
      ActualSameCapMetricRestrictions x d n S hn g β gX → Actual798OutgoingSignedField x d n S hn p a g β:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  intro gX res
  obtain ⟨r,hr,U,hU,E,H,tail⟩:=outgoing794_same_signed_witness x d n S hn hS pos p a ha ⟨k0,at0.symm⟩ g deck
  exact ⟨r,hr,U,hU,E,H,fun s _ _=>actual794_fixedEndpointRemoval x d n S hS p a s,
    active795_original_smaller_signed_box x d n S p a true ha k0 at0 r hr (fun q=>(E q).val.val.1) (fun q=>(H q).2.2) β inside,tail β gX res⟩
#print axioms actual798OutgoingSignedField_supplied
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
