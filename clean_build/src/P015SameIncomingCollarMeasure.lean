import P015IncomingPhysicalCollarMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41SameIncomingMeasure
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapMeasurePartition
open SourceActualTwoCapComplement
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
open GG01 GG02 GG41 GG41ProductMeasure GG41CollarMeasure GG41IncomingCollarGlobal GG41IncomingPhysicalMeasure
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

/-- The literal incoming-cap inclusion into the original two-cap attachment. -/
def incomingPhysicalInclusion (G : Completion.Geometry d.disk) :
    incomingCapBall → ActualTwoCapAttachment x d G :=
  leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr

theorem incomingPhysicalInclusion_injective (G : Completion.Geometry d.disk) :
    Injective (incomingPhysicalInclusion x d G) :=
  (leftInclusion_injective (actualTwoCapOverlap x d G)).comp Sum.inr_injective

/-- Restricting the same original glued measure to an actual incoming subcollar
is exactly transport of the restriction of its original physical cap measure. -/
theorem originalIncomingRestriction_image
    (G : Completion.Geometry d.disk)
    (μ : Measure (ActualTwoCapAttachment x d G)) (ν : Measure incomingCapBall)
    (hμ : μ.restrict (actualMeasureIncoming x d G) = actualIncomingMeasureOnX x d G ν)
    (V : Set incomingCapBall) (hV : MeasurableSet V) :
    μ.restrict (incomingPhysicalInclusion x d G '' V) =
      actualIncomingMeasureOnX x d G (ν.restrict V) := by
  ext A hA
  rw [Measure.restrict_apply hA,actualIncomingMeasureOnX_apply,Measure.restrict_apply' hV]
  have hsub : A ∩ incomingPhysicalInclusion x d G '' V ⊆ actualMeasureIncoming x d G := by
    rintro z ⟨_,y,hy,rfl⟩
    exact ⟨y,rfl⟩
  rw [← μ.restrict_eq_self hsub,hμ,actualIncomingMeasureOnX_apply]
  change ν (incomingPhysicalInclusion x d G ⁻¹' (A ∩ incomingPhysicalInclusion x d G '' V)) =
    ν ((incomingPhysicalInclusion x d G ⁻¹' A) ∩ V)
  rw [preimage_inter,(incomingPhysicalInclusion_injective x d G).preimage_image]

variable {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
  (hS : S.GeometryConditions) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

/-- The same C0/GG07/GG08 measure on the entire accepted incoming collar is the
transport of the original normalized boundary measure times the original raw time.
No new metric, cap volume, collar width, or witness is chosen. -/
theorem sameIncomingPhysicalMeasure_fullAcceptedCollar :
    B.mu.restrict (incomingPhysicalInclusion x d S.completion ''
      incomingNativeCollarSet x d B.gamma) =
    actualIncomingMeasureOnX x d S.completion
      (Measure.map (incomingAttachmentCapPoint x d)
        ((incomingPhysicalBoundaryMeasure x d S hS hn).prod
          (incomingRawTimeMeasure x d B.gamma))) := by
  have hμ := samePhysicalMeasure_incoming x d S B.gamma B.nu
    (incomingActualPhysicalMeasure x d S hn) B.mu B.measure_eq
  rw [originalIncomingRestriction_image x d S.completion B.mu
    (incomingActualPhysicalMeasure x d S hn) hμ
    (incomingNativeCollarSet x d B.gamma) (incomingNativeCollarSet_measurable x d B.gamma)]
  rw [incomingActualPhysicalMeasure_product_pushforward x d S hS hn B.gamma B.gamma_le_incoming]

/-- The collar above uses the literal GG07/D5 beta from the very same witness. -/
theorem sameIncomingPhysicalMeasure_fullD5Collar :
    B.mu.restrict (incomingPhysicalInclusion x d S.completion ''
      incomingNativeCollarSet x d B.D.charts.beta) =
    actualIncomingMeasureOnX x d S.completion
      (Measure.map (incomingAttachmentCapPoint x d)
        ((incomingPhysicalBoundaryMeasure x d S hS hn).prod
          (incomingRawTimeMeasure x d B.D.charts.beta))) := by
  have hb : B.D.charts.beta = B.gamma := B.same_beta
  rw [hb]
  exact sameIncomingPhysicalMeasure_fullAcceptedCollar x d S hS hn anchor B

#print axioms sameIncomingPhysicalMeasure_fullAcceptedCollar
#print axioms sameIncomingPhysicalMeasure_fullD5Collar

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41SameIncomingMeasure
