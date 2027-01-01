import Halfspace733OpenVolume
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

open SourceActualIncomingGlobalMetric001 SourceActualIncomingBallDensity001 SourceActualIncomingBallNative001
open SourceCornerChartMeasure SourceChartMetricDensity
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

theorem incoming733_metric_open_positive (hS : S.GeometryConditions) (hn : 0<n)
    (U : Set incomingCapBall) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < incomingActualMetricVolume x d S hn U := by
  let g := incomingGlobalTensor x d S hn
  let p := incomingBallCenter
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let mu := (volume : Measure E4).restrict (cornerChartTarget (𝓡 4) p)
  let f := cornerChartDensity (𝓡 4) b g p
  have ht := cornerChartTarget_measurable (𝓡 4) p
  have smooth := chartMetricDensity_smooth (𝓡 4) b g
    (incomingGlobalTensor_symmetric x d S hn) (incomingGlobalTensor_positive x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn) p
  have hf : AEMeasurable f mu :=
    (cornerChartDensity_continuousOn (𝓡 4) b g p smooth.continuousOn).aemeasurable ht
  have positive : ∀ᵐ w ∂mu,f w≠0 := by
    filter_upwards [ae_restrict_mem ht] with w hw
    rcases hw with ⟨z,hz,rfl⟩
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (chartMetricDensity_positive (𝓡 4) b g
      (incomingGlobalTensor_symmetric x d S hn) (incomingGlobalTensor_positive x d S hn) p z hz))
  have hi := (cornerChartPoint_aemeasurable (𝓡 4) volume p).mono_ac
    (withDensity_absolutelyContinuous mu f)
  have coord : (Subtype.val : incomingCapBall → E4) '' U ⊆
      (cornerChartPoint (𝓡 4) p) ⁻¹' U ∩ cornerChartTarget (𝓡 4) p := by
    rintro _ ⟨q,hq,rfl⟩
    have hqs : q ∈ (chartAt E4 p).source := by rw [incomingBall_chart_source];trivial
    have hqt : q.val ∈ cornerChartTarget (𝓡 4) p :=
      ⟨chartAt E4 p q,(chartAt E4 p).map_source hqs, incomingBall_chart_apply p q⟩
    refine ⟨?_,hqt⟩
    have eq : cornerChartPoint (𝓡 4) p q.val=q := Subtype.ext (incomingBall_cornerPoint_val p q.val hqt)
    simpa only [Set.mem_preimage,eq] using hq
  have hopen : IsOpen ((Subtype.val : incomingCapBall → E4) '' U) :=
    incomingCapBall.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have hp := hopen.measure_pos volume (hne.image Subtype.val)
  apply bot_lt_iff_ne_bot.mpr
  intro zero
  change (Measure.map (cornerChartPoint (𝓡 4) p) (mu.withDensity f)) U=0 at zero
  rw [Measure.map_apply_of_aemeasurable hi hU.measurableSet] at zero
  have z := (positive725_density_null_iff mu f hf positive _).mp zero
  rw [Measure.restrict_apply' ht] at z
  exact (ne_of_gt hp) (measure_mono_null coord z)
#print axioms incoming733_metric_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
