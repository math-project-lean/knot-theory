import ExactR013Attachment733FullSupport
import CompletionScalarReadback
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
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

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

theorem regularDense_of_openMass {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (m:Measure Y) [Measure.IsOpenPosMeasure m] (Q:Set Y) (hn:m Qᶜ=0) : Dense Q := by
  apply dense_iff_inter_open.mpr
  intro V vO ne
  by_contra no
  have sub:V⊆Qᶜ:=by
    intro y yV yQ
    exact no ⟨y,yV,yQ⟩
  exact (vO.measure_ne_zero m ne) (measure_mono_null sub hn)

theorem actualFullRegularFilter_neBot (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (w:ActualTwoCapAttachment x d S.completion):
    (comap (Subtype.val:ActualTwoCapComplement x d S.completion→ActualTwoCapAttachment x d S.completion) (𝓝 w)).NeBot := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨_,_,_,_,_,_,_,mu,_,_,_,_,nul,hm,_,_⟩:=exactR013Attachment733_sameWitness_fullSupport x d n S hS hn k
  letI : Measure.IsOpenPosMeasure mu:=hm
  apply mem_closure_iff_comap_neBot.mp
  apply regularDense_of_openMass mu (actualTwoCapComplementOpen x d S.completion : Set _)
  have eq:(actualTwoCapComplementOpen x d S.completion : Set _)ᶜ=actualTwoCapDivisor x d S.completion:=by
    ext y
    change (¬ y∉actualTwoCapDivisor x d S.completion) ↔ y∈actualTwoCapDivisor x d S.completion
    simp
  rw [eq]
  exact nul
#print axioms actualFullRegularFilter_neBot
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
