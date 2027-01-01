import RelativeWindowZeroLimit
import OriginalOrdinaryLiftAtPoint
import OriginalOutgoingFilledSeamSmallDiameter
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
theorem suppliedOutgoingSeam_jointLengthZeroAtClosedPoint (hn:0<n) (k:Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (g : ∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
      (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
      (gamma:ℝ) (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V →
      ActualSameCapMetricRestrictions x d n S hn g gamma gX →
      ∀ (beta:ℝ) (y:ClosedBall4), y∈historicalOutgoingClosedWindow x d beta gamma →
        ∀ (u v:ℕ → outgoingComplementOpen x d),
          Tendsto (fun j=>actualOutgoingClosedBallPoint x d (u j)) atTop (𝓝 y) →
          Tendsto (fun j=>actualOutgoingClosedBallPoint x d (v j)) atTop (𝓝 y) →
          let iC:=outgoingComplementInclusion x d S.completion
          Tendsto (fun j=>ambientIntrinsic (𝓡 4) gX.tensor univ (iC (u j)) (iC (v j))) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g sigma nu W V gamma gX phys res beta y hy u v cu cv iC
  obtain ⟨p,rfl⟩:=SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n y
  apply ofReal_eventually_small_tendsto_zero
  intro eps he
  obtain ⟨B,ob,pb,small⟩:=suppliedOutgoingSeam_smallDiameterAtFilledPoint x d n S hn k g sigma nu W V gamma gX phys res beta p hy eps he
  let pi:=capBranchedProjection x d n
  have oim:IsOpen (pi '' B):=originalOutgoingProjection_openMap x d n hn _ ob
  have nb:pi '' B∈𝓝 (pi p):=oim.mem_nhds ⟨p,pb,rfl⟩
  filter_upwards [cu.eventually_mem nb,cv.eventually_mem nb] with j uj vj
  obtain ⟨a,ab,ae⟩:=uj
  obtain ⟨b,bb,be⟩:=vj
  obtain ⟨ar,ear,eu⟩:=originalOrdinaryLiftAtFullProjection x d n a (u j) ae
  obtain ⟨br,ebr,ev⟩:=originalOrdinaryLiftAtFullProjection x d n b (v j) be
  rw [←eu,←ev]
  exact small ar br (ear ▸ ab) (ebr ▸ bb)
#print axioms suppliedOutgoingSeam_jointLengthZeroAtClosedPoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
