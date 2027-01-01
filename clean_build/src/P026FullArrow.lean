import P026SmoothNativeArrow
import P026MixedIncomingConnection
import P026GG28CapGlobalIncomingLaws
import P026GG28CapGlobalOutgoingLaws
import P026NoncapGroupoid
import P026GG28RetainedGroupoid

noncomputable section
set_option autoImplicit false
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


namespace P026FullBundle
open Geometry.GG02.NormalizedFamily809

/-- Every genuine arrow of the unchanged complete normalized family. -/
abbrev Arrow (hn : 0 < n) (β : ℝ) (i j : Normalized809Index x d n S) :=
  SmoothNativeArrow (normalized809Family x d n S hn β i)
    (normalized809Family x d n S hn β j)

namespace Arrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {i j : Normalized809Index x d n S}

def inverse (A : Arrow x d n S hn β i j) : Arrow x d n S hn β j i where
  base := A.base.symm
  smooth := A.smooth_inverse
  smooth_inverse := A.smooth
  source := A.target
  target := A.source
  projection := by
    intro u hu
    have h := A.projection (A.base.symm u) (A.base.map_target hu)
    rw [A.base.right_inv hu] at h
    exact h.symm

def noncap {i j : P026NoncapBundle.Index x d n S}
    (A : Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) :
    P026NoncapBundle.Arrow x d n S hn β i j where
  base := A.base
  smooth := A.smooth
  smooth_inverse := A.smooth_inverse
  source := A.source
  target := A.target
  projection := A.projection

def incoming {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) :
    P026GG28CapGlobalIncoming.FixedArrow x d n S hn a b where
  base := A.base
  smooth := A.smooth
  source := A.source
  target := A.target
  projection := A.projection

def outgoing {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) :
    P026GG28CapGlobalOutgoing.FixedArrow x d n S hn a b where
  base := A.base
  smooth := A.smooth
  source := A.source
  target := A.target
  projection := A.projection

def retainedIncoming {p : Completion.Surface d.disk}
    {a : retained949Domain x d n S p} {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b))) :
    P026MixedIncomingData.FixedArrow x d n S hn β p a b where
  base := A.base
  smooth := A.smooth
  source := A.source
  target := A.target
  projection := A.projection

end Arrow

def selectedArrow (hn : 0 < n) (D : GG07Data x d n S hn) (f : D.native.Arrow)
    (i j : Normalized809Index x d n S)
    (hs : D.charts.finite.index (D.native.sourceChart f) = i)
    (ht : D.charts.finite.index (D.native.targetChart f) = j) :
    Arrow x d n S hn D.charts.beta i j where
  base := f.map
  smooth := f.smooth
  smooth_inverse := f.smooth_inverse
  source := by
    intro u hu
    have h := f.source_subset hu
    change u ∈ (normalized809Family x d n S hn D.charts.beta
      (D.charts.finite.index (D.native.sourceChart f))).domain at h
    simpa only [hs] using h
  target := by
    intro u hu
    have h := f.target_subset hu
    change u ∈ (normalized809Family x d n S hn D.charts.beta
      (D.charts.finite.index (D.native.targetChart f))).domain at h
    simpa only [ht] using h
  projection := by
    intro u hu
    have h := f.projection_eq u hu
    change (normalized809Family x d n S hn D.charts.beta
      (D.charts.finite.index (D.native.targetChart f))).projection (f.map u) =
      (normalized809Family x d n S hn D.charts.beta
      (D.charts.finite.index (D.native.sourceChart f))).projection u at h
    simpa only [hs, ht] using h

end P026FullBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306
