import OriginalR013JointPostedWindowMetric
import OriginalBothCollarWindowsPopulated
import Physical707BoundarySmallDiameter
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

theorem originalCutoff_eq_whenGlobalSmall {h m e : ℝ≥0∞}
    (he:h<e) (eq:min h e=min m e) : h=m := by
  rw [min_eq_left he.le] at eq
  rcases le_total m e with hm|hm
  · rwa [min_eq_left hm] at eq
  · rw [min_eq_right hm] at eq
    exact (he.ne eq).elim

theorem actualGx_nearPairDiameter :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (L:Set (ActualTwoCapComplement x d S.completion)) (_ol:IsOpen L)
      (p : ActualTwoCapComplement x d S.completion) (_hp:p∈L)
      (eps:ℝ) (_he:0<eps),
      ∃ B:Set (ActualTwoCapComplement x d S.completion), IsOpen B ∧ p∈B ∧ B⊆L ∧
      ∀ a∈B,∀ b∈B,ambientIntrinsic (𝓡 4) gX.tensor univ a b<ENNReal.ofReal eps := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro gX L ol p hp eps he
  obtain ⟨B,oB,pB,small⟩:=boundaryPhysicalSmallDiameter (𝓡 4) gX.tensor
    (SourceSmoothMetricQuadratic.smoothMetricQuadratic_contMDiff gX).continuous p eps he
  exact ⟨B∩L,oB.inter ol,⟨pB,hp⟩,inter_subset_right,fun a ha b hb=>small a ha.1 b hb.1⟩
#print axioms actualGx_nearPairDiameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
