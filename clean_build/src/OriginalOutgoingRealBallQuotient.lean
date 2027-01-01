import OriginalOutgoingFullMetricQuotient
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

theorem exact013OutgoingRealBallQuotient (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (A : MetricSpace (CapFilledCarrier x d n)) (M : MetricSpace ClosedBall4),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      A.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (CapFilledCarrier x d n)) ∧
      M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4) ∧
      (∀ a b,A.toEMetricSpace.edist a b=ambientIntrinsic (𝓡∂ 4) g univ a b) ∧
      (∀ a b,M.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
        finiteDeckDistance n (capFilledPositiveDeck x d n) A.toEMetricSpace.edist a b) ∧
      (∀ (a : CapFilledCarrier x d n) (r : ℝ),
        capBranchedProjection x d n '' {b | A.dist a b<r}=
          {y | M.dist (capBranchedProjection x d n a) y<r} ∧
        capBranchedProjection x d n '' {b | A.dist a b≤r}=
          {y | M.dist (capBranchedProjection x d n a) y≤r}) ∧
      (∀ (y : ClosedBall4) (ε : ℝ), 0<ε → ∃ z∈(SourceActualCapEvenlyCovered.capPuncturedBallOpen x d : Set ClosedBall4), M.dist y z<ε) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,A,M,phys,topA,topM,hA,pull,balls,denseD,denseA⟩ :=
    exact013OutgoingFullMetricQuotient x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,A,M,phys,topA,topM,hA,pull,?_,?_⟩
  · intro a r
    have op := (balls a (ENNReal.ofReal r)).1
    have cl := (balls a (ENNReal.ofReal r)).2
    have ltA (b) : A.toEMetricSpace.edist a b<ENNReal.ofReal r ↔ A.dist a b<r :=
      @edist_lt_ofReal _ A.toPseudoMetricSpace a b r
    have ltM (y) : M.toEMetricSpace.edist (capBranchedProjection x d n a) y<ENNReal.ofReal r ↔ M.dist (capBranchedProjection x d n a) y<r :=
      @edist_lt_ofReal _ M.toPseudoMetricSpace _ y r
    refine ⟨?_,?_⟩
    · simpa only [ltA,ltM] using op
    · by_cases hr : 0≤r
      · have leA (b) : A.toEMetricSpace.edist a b≤ENNReal.ofReal r ↔ A.dist a b≤r :=
          @edist_le_ofReal _ A.toPseudoMetricSpace a b r hr
        have leM (y) : M.toEMetricSpace.edist (capBranchedProjection x d n a) y≤ENNReal.ofReal r ↔ M.dist (capBranchedProjection x d n a) y≤r :=
          @edist_le_ofReal _ M.toPseudoMetricSpace _ y r hr
        simpa only [leA,leM] using cl
      · have neg : r<0 := lt_of_not_ge hr
        have emptyA : {b | A.dist a b≤r}=(∅ : Set (CapFilledCarrier x d n)) := by
          ext b
          simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
          exact not_le.mpr (lt_of_lt_of_le neg (@dist_nonneg _ A.toPseudoMetricSpace a b))
        have emptyM : {y | M.dist (capBranchedProjection x d n a) y≤r}=(∅ : Set ClosedBall4) := by
          ext y
          simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
          exact not_le.mpr (lt_of_lt_of_le neg (@dist_nonneg _ M.toPseudoMetricSpace _ y))
        rw [emptyA,emptyM,image_empty]
  · intro y ε he
    exact @Dense.exists_dist_lt _ M.toPseudoMetricSpace _ denseD y ε he
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
