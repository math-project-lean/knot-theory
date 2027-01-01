import Repair809RegisteredLocality
import Chart872UnitCostsV2
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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



open GC03 GC06

def outgoing877CoordinateChart (hn:0<n) (r:capInteriorOpen x d n hn)
    (e:Coord 4 ≃L[ℝ] E4) : OpenPartialHomeomorph (Coord 4) (CapFilledCarrier x d n) :=
  letI:=capFilledChartedSpace x d n hn
  e.toHomeomorph.toOpenPartialHomeomorph.trans
    (outgoing870InverseChartPartial x d n hn r).toOpenPartialHomeomorph

theorem outgoing877_coordinate_smooth (hn:0<n) (r:capInteriorOpen x d n hn)
    (e:Coord 4 ≃L[ℝ] E4) :
    letI:=capFilledChartedSpace x d n hn
    let j:=outgoing877CoordinateChart x d n hn r e
    ContMDiffOn 𝓘(ℝ,Coord 4) (𝓡∂4) 1 j j.source ∧
    ContMDiffOn (𝓡∂4) 𝓘(ℝ,Coord 4) 1 j.symm j.target :=by
  letI:=capFilledChartedSpace x d n hn
  intro j
  let f:=outgoing870InverseChartPartial x d n hn r
  have fw:=f.contMDiffOn_toFun
  have bw:=f.contMDiffOn_invFun
  constructor
  · intro y hy
    have mem : e y∈f.source:=hy.2
    have sm:ContMDiffAt 𝓘(ℝ,E4) (𝓡∂4) 1 f (e y):=
      (fw.contMDiffAt (f.open_source.mem_nhds mem)).of_le (by simp)
    exact (sm.comp y (contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt)).contMDiffWithinAt
  · intro y hy
    have mem : y∈f.target:=hy.1
    have sm:ContMDiffAt (𝓡∂4) 𝓘(ℝ,E4) 1 f.symm y:=
      (bw.contMDiffAt (f.open_target.mem_nhds mem)).of_le (by simp)
    exact ((contMDiffAt_iff_contDiffAt.mpr e.symm.contDiff.contDiffAt).comp y sm).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
