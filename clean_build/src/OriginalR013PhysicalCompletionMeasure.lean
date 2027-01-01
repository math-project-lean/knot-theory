import OpenCompletionMeasure
import PhysicalCompletedMeasure
import Attachment733RegularSupport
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

local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open UniformSpace
theorem exactR013_sameWitness_physicalMetricCompletionMeasure
    (hS : S.GeometryConditions) (hn : 0 < n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nuOut : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4) (gamma : ℝ)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      (ActualOutgoingPhysicalTuple x d n S hn k g sigma nuOut W V ∧
      0 < gamma ∧ gamma < capAttachmentWidth x d ∧
      gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nuOut (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      mu.restrict (actualMeasureOutgoing x d S.completion) =
        actualOutgoingMeasureOnX x d S.completion nuOut ∧
      mu.restrict (actualMeasureIncoming x d S.completion) =
        actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) =
        actualRetainedOriginalMeasureOnX x d S gamma ) ∧
      mu (actualTwoCapDivisor x d S.completion ∩ actualMeasureOutgoing x d S.completion)=0 ∧
      mu (actualTwoCapDivisor x d S.completion ∩ actualMeasureIncoming x d S.completion)=0 ∧
      mu (actualTwoCapDivisor x d S.completion ∩
        (actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion))=0 ∧
      mu (actualTwoCapDivisor x d S.completion)=0 ∧ Measure.IsOpenPosMeasure mu ∧ Measure.IsOpenPosMeasure sigma ∧ Measure.IsOpenPosMeasure nuOut ∧
      ∃ A:EMetricSpace (ActualTwoCapComplement x d S.completion),
        A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (ActualTwoCapComplement x d S.completion)) ∧
        (∀ a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b) ∧
        PhysicalCompletedMeasure A (attachment731RegularMeasure x d n S mu) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,h,ho,hi,hcaps,hnull,muPos,sPos,nPos⟩:=
    exactR013Attachment733_sameWitness_fullSupport x d n S hS hn k
  obtain ⟨A,atop,ametr⟩:=originalAttachmentPhysicalEMetric x d n S gX
  letI : IsFiniteMeasure mu := h.2.2.2.2.2.2.1
  letI : Measure.IsOpenPosMeasure mu := muPos
  let rho:=attachment731RegularMeasure x d n S mu
  have pr:Measure.IsOpenPosMeasure rho:=attachment733_regular_open_support x d n S mu
  have fr:IsFiniteMeasure rho:=by
    constructor
    rw [show rho univ=mu ((Subtype.val : ActualTwoCapComplement x d S.completion→ ActualTwoCapAttachment x d S.completion) '' univ) from attachment731_regular_image_mass x d n S mu univ]
    exact measure_lt_top _ _
  letI : LocallyCompactSpace (ActualTwoCapComplement x d S.completion) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact ⟨g,sigma,nu,W,V,gamma,gX,mu,h,ho,hi,hcaps,hnull,muPos,sPos,nPos,A,atop,ametr,
    physicalCompletedMeasure_of_compatible _ atop rho fr pr⟩
#print axioms exactR013_sameWitness_physicalMetricCompletionMeasure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
