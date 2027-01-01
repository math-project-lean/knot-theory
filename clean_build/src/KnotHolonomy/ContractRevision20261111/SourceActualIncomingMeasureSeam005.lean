import KnotHolonomy.ContractRevision20261111.SourceActualIncomingSeamPhysicalImage003
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasureMatch001

/-! The actual normalized incoming metric measure is matched to the same
retained original S.measure on the literal two-cap X. This theorem invokes
both existing actual physical readbacks, rather than assuming a seam law.
It is not a whole-X measure or closed-operator theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
open Set Function Filter Topology MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261111.SourceActualIncomingMeasureSeam005
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingPhysicalMeasureMatch001
open SourceActualIncomingSeamPhysicalImage003 SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapPhysicalMeasureReadback003

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

theorem actualIncomingNormalizedMeasure_restrict_samePhysical
    (hS : S.GeometryConditions) (hn : 0 < n)
    (gamma : ℝ) (hgamma : gamma ≤ incomingMetricUniformWidth x d) :
    (actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn)).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
    (actualRetainedOriginalMeasureOnX x d S gamma).restrict
      (actualMeasureIncoming x d S.completion) := by
  apply Measure.ext
  intro A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    actualIncomingMeasureOnX_apply,
    actualRetainedOriginalMeasureOnX_incoming_image x d S gamma A hA]
  change incomingActualPhysicalMeasure x d S hn
      (incomingSeamBallSet x d S.completion gamma A) = _
  exact (incomingActualPhysicalMeasure_originalS_readback x d S hS hn
    (incomingSeamBallSet x d S.completion gamma A)
    (incomingSeamBallSet_measurable x d S.completion gamma A hA)
    (incomingSeamBallSet_subset_outer x d S.completion gamma hgamma A)).trans
      (congrArg S.measure (incomingSeam_physical_image x d S.completion gamma A))

#print axioms actualIncomingNormalizedMeasure_restrict_samePhysical
end KnotHolonomy.ContractRevision20261111.SourceActualIncomingMeasureSeam005
