import P026ActualBundle
import P026SelectedCoefficientLaws
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


open GG28Construction P026Connection ASDCharacteristicNumbers

/-- Generic packaging only; the specialized constructor below supplies all
fields from the actual original transition construction. -/
structure OriginalBundleOutputShape (M : Type*) (B : Type*) (N : M → B) (L : B → Sort*) where
  model : M
  native : B
  native_eq : native = N model
  laws : L native

/-- Complete rank-three original metric-Lie bundle on the fixed D7 atlas.
The fibre family is literally selectedFibre: the same initial V on both caps
and the original native adjoint model on retained/ordinary charts. -/
abbrev GG28Data (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (anchor : Circle) (hn : 0 < n) (D7 : GG07Data x d n S hn) :=
  OriginalBundleOutputShape (ModelBundle x d S anchor hn D7)
    (NativeAdjointData D7.native (selectedFibre x d n S hS hAb anchor hn D7))
    (fun M => M.native hS hAb)
    (fun B => NativeAdjointLaws D7.native D7.laws (selectedFibre x d n S hS hAb anchor hn D7) B)

structure OriginalConnectionOutputShape (C : Type*) (fixed : C) (P : Prop) where
  coefficients : C
  prescribed : coefficients = fixed
  modelLaw : P

/-- The actual original reference coefficients on retained charts, zero on
both caps, and the same original ordinary connection on ordinary charts. -/
abbrev GG30Data (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (anchor : Circle) (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (M : ModelBundle x d S anchor hn D7) :=
  OriginalConnectionOutputShape
    (∀ i : D7.native.Chart, LocalCoefficients (selectedFibre x d n S hS hAb anchor hn D7 i))
    (selectedCoefficients x d S hS hAb anchor hn D7)
    (NativeModelBundle.CoefficientLaw D7.native D7.laws
      (fun i k => originalChartNativeDeck x d n S anchor hn D7.charts.beta (D7.charts.finite.index i) k)
      M (selectedModelCoefficients x d S hS hn D7))

section Actual
variable {x d n S} {hn : 0 < n} [NeZero n]
  (D7 : GG07Data x d n S hn)
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g D7.charts.beta)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

def GG28Data.ofOriginal : GG28Data x d n S hS hAb anchor hn D7 where
  model := P026ActualBundle.model D7 g D5 hS hAb pos anchor hR D20
  native := (P026ActualBundle.model D7 g D5 hS hAb pos anchor hR D20).native hS hAb
  native_eq := rfl
  laws := (P026ActualBundle.model D7 g D5 hS hAb pos anchor hR D20).laws hS hAb

def GG30Data.ofOriginal : GG30Data x d n S hS hAb anchor hn D7
    (P026ActualBundle.model D7 g D5 hS hAb pos anchor hR D20) where
  coefficients := selectedCoefficients x d S hS hAb anchor hn D7
  prescribed := rfl
  modelLaw := P026ActualBundle.modelLaw D7 g D5 hS hAb pos anchor hR D20

end Actual

namespace GG30Data
variable {x d n S} {hS : S.GeometryConditions} {hAb : EndpointIndexContracts.AbelianBoundary S}
  {anchor : Circle} {hn : 0 < n} {D7 : GG07Data x d n S hn}
  {M : ModelBundle x d S anchor hn D7}
  (D : GG30Data x d n S hS hAb anchor hn D7 M)

theorem smooth (i : D7.native.Chart) : ContDiffOn ℝ ∞ (D.coefficients i) (D7.native.domain i) := by
  rw [D.prescribed]
  exact selectedCoefficients_smooth x d S hS hAb anchor hn D7 i

theorem arrow (a : D7.native.Arrow) (z : E4) (hz : z ∈ D7.native.arrowDomain a)
    (v : E4) (T : selectedFibre x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)) :
    D.coefficients (D7.native.targetChart a) (D7.native.arrow a z) (D7.native.derivative a z v)
      ((M.native hS hAb).transition a z T) =
    (M.native hS hAb).transition a z (D.coefficients (D7.native.sourceChart a) z v T) -
      fderiv ℝ (fun y => ((M.native hS hAb).transition a y).toContinuousLinearMap) z v T := by
  rw [D.prescribed]
  exact selected_native_coefficient_change x d S hS hAb anchor hn D7 M D.modelLaw a z hz v T

theorem deck (i : D7.native.Chart) (k : ZMod (D7.native.order i)) (z : E4) (hz : z ∈ D7.native.domain i)
    (v : E4) (T : selectedFibre x d n S hS hAb anchor hn D7 i) :
    D.coefficients i (D7.native.deck i k z) (D7.native.deckDerivative i k z v) ((M.native hS hAb).deck i k T) =
      (M.native hS hAb).deck i k (D.coefficients i z v T) := by
  rw [D.prescribed]
  exact selected_native_coefficient_deck x d S hS hAb anchor hn D7 M D.modelLaw i k z hz v T
end GG30Data

#print axioms GG28Data.ofOriginal
#print axioms GG30Data.ofOriginal
end KnotHolonomy.ContractRevision20261117.SourceForward0306
