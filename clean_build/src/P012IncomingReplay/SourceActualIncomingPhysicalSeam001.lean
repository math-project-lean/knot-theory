import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryGauge001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAdjointParallelGauge

/-!
The incoming parallel gauge is placed at the literal fixed radial-ball
collar and the literal original side=false end. Its fibre map lands in
the SAME original physical adjoint fibre, with exact retained end-frame
readback and inverse. The existing two-cap quotient and divisor are reused.
No outgoing SOURCE cap, replacement base, or assumed flat-cap supplier
occurs. The full incoming filled-cover extension remains a later caller.
DRAFT_UNCOMPILED: parent runs the same-source kernel and owned-axiom audit.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalSeam001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 ASDAdjoint FloerObjects
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceActualCollarIdentification
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualTwoCapGluing001 SourceActualTwoCapDivisor001
open SourceActualIncomingBoundaryGauge001 SourceActualTwoCapAdjointParallelGauge
open SourceActualTwoCapEndFrame

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

abbrev ActualIncomingCollarCover := ActualIncomingBoundaryCover n × capAttachmentTimeOpen x d

def actualIncomingCollarParameter (a : ActualIncomingCollarCover x d n) :
    UnitS3 × capAttachmentTimeOpen x d :=
  ((actualIncomingBoundaryProjection n a.1).val,a.2)

def actualIncomingCollarCapPoint (a : ActualIncomingCollarCover x d n) : incomingCapBall :=
  incomingAttachmentCapPoint x d (actualIncomingCollarParameter x d n a)

theorem actualIncomingCollarCapPoint_value (a : ActualIncomingCollarCover x d n) :
    (actualIncomingCollarCapPoint x d n a).val =
      (1-a.2.val/(2*capAttachmentWidth x d)) •
        (actualIncomingBoundaryProjection n a.1).val.val :=
  incomingCapPoint_value _ _ (actualIncomingCollarParameter x d n a)

theorem actualIncomingCollarCapPoint_not_divisor (a : ActualIncomingCollarCover x d n) :
    actualIncomingCollarCapPoint x d n a ∉ incomingCapDivisor := by
  intro ha
  exact (actualIncomingBoundaryProjection n a.1).property
    ((incomingCapPoint_divisor_iff _ _ (actualIncomingCollarParameter x d n a)).mp ha)

variable (G : Completion.Geometry d.disk)

def actualIncomingCollarOriginalPoint (a : ActualIncomingCollarCover x d n) :
    ASDGeometry.Complement G :=
  ⟨(incomingAttachmentOriginalPoint x d G (actualIncomingCollarParameter x d n a)).val,
    fun ha => actualIncomingCollarCapPoint_not_divisor x d n a
      ((actualIncomingAttachment_divisor_iff x d G
        (actualIncomingCollarParameter x d n a)).mpr ha)⟩

theorem actualIncomingCollarOriginalPoint_value (a : ActualIncomingCollarCover x d n) :
    (actualIncomingCollarOriginalPoint x d n G a).val =
      ASDGeometry.openEndMap (d := d.disk) false
        ((actualIncomingBoundaryProjection n a.1).val,capAttachmentShift x d a.2) := rfl

theorem actualIncomingCollarOriginalPoint_end (a : ActualIncomingCollarCover x d n) :
    (actualIncomingCollarOriginalPoint x d n G a).val ∈ actualEndOpen G false :=
  ⟨((actualIncomingBoundaryProjection n a.1).val,capAttachmentShift x d a.2),rfl⟩

theorem actualIncomingCollarOriginalPoint_time (a : ActualIncomingCollarCover x d n) :
    actualAttachedTime d.disk (actualIncomingCollarOriginalPoint x d n G a).val = 2+a.2.val := by
  rw [actualIncomingCollarOriginalPoint_value,actualAttachedTime_openEnd_all]
  rfl

theorem actualIncomingCollarOriginalPoint_deep (a : ActualIncomingCollarCover x d n) :
    1 < actualAttachedTime d.disk (actualIncomingCollarOriginalPoint x d n G a).val := by
  rw [actualIncomingCollarOriginalPoint_time]
  have h := a.2.property.1
  linarith

theorem actualIncomingCollarOriginalPoint_parameter (endAnchor : physicalEndOpen G false)
    (a : ActualIncomingCollarCover x d n) :
    endParameter G false endAnchor (actualIncomingCollarOriginalPoint x d n G a) =
      ((actualIncomingBoundaryProjection n a.1).val,capAttachmentShift x d a.2) := by
  apply (actualOpenEnd_isOpenEmbedding G false).injective
  exact (endParameter_base G false endAnchor (actualIncomingCollarOriginalPoint x d n G a)
    (actualIncomingCollarOriginalPoint_end x d n G a)).trans
      (actualIncomingCollarOriginalPoint_value x d n G a)

theorem actualIncomingCollarOriginalPoint_boundary (endAnchor : physicalEndOpen G false)
    (a : ActualIncomingCollarCover x d n) :
    endBoundary G false endAnchor (actualIncomingCollarOriginalPoint x d n G a) =
      actualIncomingBoundaryProjection n a.1 := by
  apply Subtype.ext
  change (endParameter G false endAnchor (actualIncomingCollarOriginalPoint x d n G a)).1 = _
  rw [actualIncomingCollarOriginalPoint_parameter]

/-- Literal equality in the already constructed compact two-cap base. -/
theorem actualIncomingCollar_twoCap_identification (a : ActualIncomingCollarCover x d n) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr (actualIncomingCollarCapPoint x d n a)) =
      rightInclusion (actualTwoCapOverlap x d G)
        (incomingAttachmentOriginalPoint x d G (actualIncomingCollarParameter x d n a)) :=
  actualTwoCapAttachment_incoming_identification x d G (actualIncomingCollarParameter x d n a)

theorem actualIncomingCollar_twoCap_not_divisor (a : ActualIncomingCollarCover x d n) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr (actualIncomingCollarCapPoint x d n a)) ∉
      actualTwoCapDivisor x d G := by
  intro ha
  exact actualIncomingCollarCapPoint_not_divisor x d n a
    ((actualTwoCapDivisor_incoming_readback x d G (actualIncomingCollarCapPoint x d n a)).mp ha)

universe u
variable (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (hAb : AbelianBoundary S)

def actualIncomingCollarGauge (a : ActualIncomingCollarCover x d n) : SU2 :=
  actualIncomingBoundaryGauge S hS anchor hR hAb a.1

theorem actualIncomingCollarGauge_continuous :
    Continuous (actualIncomingCollarGauge x d n S hS anchor hR hAb) :=
  (actualIncomingBoundaryGauge_continuous S hS anchor hR hAb).comp continuous_fst

/-- Actual flat incoming coordinates into the SAME retained physical fibre. -/
def actualIncomingPhysicalIsometry (a : ActualIncomingCollarCover x d n) :
    AdjointModel ≃ₗᵢ[ℝ] Fiber S.bundle
      (actualIncomingCollarOriginalPoint x d n S.completion a) :=
  (actualModelGaugeIsometry (actualIncomingCollarGauge x d n S hS anchor hR hAb a)).trans
    (actualEndAdjointFrame S.bundle false
      (actualIncomingCollarOriginalPoint x d n S.completion a)
      (actualIncomingCollarOriginalPoint_end x d n S.completion a)).symm

theorem actualIncomingPhysicalIsometry_readback (a : ActualIncomingCollarCover x d n)
    (A : AdjointModel) :
    actualEndAdjointFrame S.bundle false
      (actualIncomingCollarOriginalPoint x d n S.completion a)
      (actualIncomingCollarOriginalPoint_end x d n S.completion a)
      (actualIncomingPhysicalIsometry x d n S hS anchor hR hAb a A) =
        actualModelGaugeOperator (actualIncomingCollarGauge x d n S hS anchor hR hAb a) A :=
  (actualEndAdjointFrame S.bundle false
    (actualIncomingCollarOriginalPoint x d n S.completion a)
    (actualIncomingCollarOriginalPoint_end x d n S.completion a)).apply_symm_apply _

theorem actualIncomingPhysicalIsometry_norm (a : ActualIncomingCollarCover x d n)
    (A : AdjointModel) :
    ‖actualIncomingPhysicalIsometry x d n S hS anchor hR hAb a A‖ = ‖A‖ :=
  (actualIncomingPhysicalIsometry x d n S hS anchor hR hAb a).norm_map A

theorem actualIncomingPhysicalIsometry_inverse_readback (a : ActualIncomingCollarCover x d n)
    (A : Fiber S.bundle (actualIncomingCollarOriginalPoint x d n S.completion a)) :
    (actualIncomingPhysicalIsometry x d n S hS anchor hR hAb a).symm A =
      actualModelGaugeOperator ((actualIncomingCollarGauge x d n S hS anchor hR hAb a)⁻¹)
        (actualEndAdjointFrame S.bundle false
          (actualIncomingCollarOriginalPoint x d n S.completion a)
          (actualIncomingCollarOriginalPoint_end x d n S.completion a) A) := by
  apply (actualIncomingPhysicalIsometry x d n S hS anchor hR hAb a).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change A = (actualEndAdjointFrame S.bundle false
      (actualIncomingCollarOriginalPoint x d n S.completion a)
      (actualIncomingCollarOriginalPoint_end x d n S.completion a)).symm
    (actualModelGaugeOperator (actualIncomingCollarGauge x d n S hS anchor hR hAb a)
      (actualModelGaugeOperator ((actualIncomingCollarGauge x d n S hS anchor hR hAb a)⁻¹)
        (actualEndAdjointFrame S.bundle false
          (actualIncomingCollarOriginalPoint x d n S.completion a)
          (actualIncomingCollarOriginalPoint_end x d n S.completion a) A)))
  rw [actualModelGaugeOperator_right_inverse,LinearIsometryEquiv.symm_apply_apply]

/-- Exact local original-boundary readback for the actual incoming collar.
This is later composed with the retained regular-cover boundary projection. -/
theorem exists_actualIncomingCollarGauge_local_readback
    (a : ActualIncomingCollarCover x d n) :
    ∃ c : ℝ, ∃ W : Set (ActualIncomingCollarCover x d n), IsOpen W ∧ a ∈ W ∧
      ∀ b ∈ W, actualIncomingCollarGauge x d n S hS anchor hR hAb b =
        SourceActualTwoCapUniversalGauge.actualBoundaryLocalParallelGauge S hS anchor false hAb
          (actualIncomingBoundaryProjection n a.1) c (actualIncomingBoundaryProjection n b.1) := by
  obtain ⟨c,V,hV,haV,hlocal⟩ := exists_actualIncomingBoundaryGauge_local_readback
    S hS anchor hR hAb a.1
  exact ⟨c,Prod.fst ⁻¹' V,hV.preimage continuous_fst,haV,
    fun b hb => hlocal b.1 hb⟩

#print axioms actualIncomingCollarOriginalPoint_boundary
#print axioms actualIncomingCollar_twoCap_identification
#print axioms actualIncomingPhysicalIsometry_readback
#print axioms actualIncomingPhysicalIsometry_inverse_readback
#print axioms exists_actualIncomingCollarGauge_local_readback
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalSeam001
