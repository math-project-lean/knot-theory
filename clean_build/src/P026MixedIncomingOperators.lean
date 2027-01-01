import P026GG28MixedIncomingLie

/-! Canonical regular incoming-cap/original-chart fibre comparison. Both
operators use the actual incoming native gauge, original end frame, and
one unchanged initial fibre; no axis extension is chosen here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 15000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingOperators
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG13 Geometry.GG17 Geometry.GG20 Geometry.GG25Canonical
open Geometry.GG26CanonicalFibre Window812 P012Original GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapComplement
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingAttachment001
open SourceActualIncomingRadialProjection001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open NativeProductEndAdjointFrame PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open P026GG28MixedPhysical

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (p : Completion.Surface d.disk)

local instance : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace

def regularOperator (t : Model 4) (q : incomingComplementOpen) :
    V S hS hAb anchor →L[ℝ] AdjointModel :=
  (actualEndToOriginalModelField S.bundle (S.atlas.charts p) false t).comp
    ((actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q)).comp
      (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap)

def regularInverseOperator (t : Model 4) (q : incomingComplementOpen) :
    AdjointModel →L[ℝ] V S hS hAb anchor :=
  (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q)⁻¹).comp
      (actualOriginalToEndModelField S.bundle (S.atlas.charts p) false t))

def regularIsometry (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  ((initialFrame S hS hAb anchor).symm.trans
    (actualModelGaugeIsometry (actualIncomingNativeCapGauge S hS anchor hR hAb q))).trans
      (nativeUnitaryAdjointIsometry
        (actualOriginalEndRankTwoEquiv S.bundle (S.atlas.charts p) false z hz).symm)

theorem regularIsometry_apply (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v : V S hS hAb anchor) :
    regularIsometry x d S hS hAb anchor hR p z hz q v =
      regularOperator x d S hS hAb anchor hR p z.val q v := by
  symm
  unfold regularOperator
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [actualEndToOriginalModelField_eq S.bundle (S.atlas.charts p) false z hz]
  rfl

theorem regular_left_inverse (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v : V S hS hAb anchor) :
    regularInverseOperator x d S hS hAb anchor hR p z.val q
      (regularOperator x d S hS hAb anchor hR p z.val q v) = v := by
  unfold regularOperator regularInverseOperator
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [actualEndToOriginalModelField_right_inverse S.bundle (S.atlas.charts p) false z hz,
    actualModelGaugeOperator_left_inverse, LinearIsometryEquiv.apply_symm_apply]

theorem regular_right_inverse (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v : AdjointModel) :
    regularOperator x d S hS hAb anchor hR p z.val q
      (regularInverseOperator x d S hS hAb anchor hR p z.val q v) = v := by
  unfold regularOperator regularInverseOperator
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [LinearIsometryEquiv.symm_apply_apply, actualModelGaugeOperator_right_inverse,
    actualEndToOriginalModelField_left_inverse S.bundle (S.atlas.charts p) false z hz]

theorem regularInverseOperator_apply (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v : AdjointModel) :
    regularInverseOperator x d S hS hAb anchor hR p z.val q v =
      (regularIsometry x d S hS hAb anchor hR p z hz q).symm v := by
  apply (regularIsometry x d S hS hAb anchor hR p z hz q).injective
  rw [LinearIsometryEquiv.apply_symm_apply, regularIsometry_apply]
  exact regular_right_inverse x d S hS hAb anchor hR p z hz q v

theorem regularOperator_contDiffAt (T : Model 4 → Model 4)
    (Q : Model 4 → incomingComplementOpen) (y : Model 4)
    (hy : T y ∈ OffAxisSource n (S.atlas.charts p).chart)
    (hend : (coverPoint n (S.atlas.charts p).chart ⟨T y, hy⟩).val ∈ actualEndOpen S.completion false)
    (hT : ContDiffAt ℝ ∞ T y) (hQ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ Q y) :
    ContDiffAt ℝ ∞ (fun t => regularOperator x d S hS hAb anchor hR p (T t) (Q t)) y := by
  have hF := (actualEndToOriginalModelField_contDiffAt S.bundle (S.atlas.charts p)
    false ⟨T y, hy⟩ hend).comp y hT
  have hG := ((actualIncomingNativeCapGauge_operator_smooth S hS anchor hR hAb).contMDiffAt.comp y hQ).contDiffAt
  exact hF.clm_comp (hG.clm_comp contDiffAt_const)

theorem regularInverseOperator_contDiffAt (T : Model 4 → Model 4)
    (Q : Model 4 → incomingComplementOpen) (y : Model 4)
    (hy : T y ∈ OffAxisSource n (S.atlas.charts p).chart)
    (hend : (coverPoint n (S.atlas.charts p).chart ⟨T y, hy⟩).val ∈ actualEndOpen S.completion false)
    (hT : ContDiffAt ℝ ∞ T y) (hQ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ Q y) :
    ContDiffAt ℝ ∞ (fun t => regularInverseOperator x d S hS hAb anchor hR p (T t) (Q t)) y := by
  have hF := (actualOriginalToEndModelField_contDiffAt S.bundle (S.atlas.charts p)
    false ⟨T y, hy⟩ hend).comp y hT
  have hG := ((actualIncomingNativeCapGauge_inverse_operator_smooth S hS anchor hR hAb).contMDiffAt.comp y hQ).contDiffAt
  exact contDiffAt_const.clm_comp (hG.clm_comp hF)

theorem regularOperator_bracket (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v w : V S hS hAb anchor) :
    regularOperator x d S hS hAb anchor hR p z.val q (originalFibreBracket v w) =
      nativeBracket (regularOperator x d S hS hAb anchor hR p z.val q v)
        (regularOperator x d S hS hAb anchor hR p z.val q w) := by
  unfold regularOperator
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [initialFrame_inverse_bracket, ← nativeBracket_original]
  rw [actualModelGaugeOperator_bracket,
    originalEndModelField_bracket S.bundle (S.atlas.charts p) false z hz]

theorem regularIsometry_orientation (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v : Fin 3 → V S hS hAb anchor) :
    nativeOrientation (fun j => regularIsometry x d S hS hAb anchor hR p z hz q (v j)) =
      capOrientation S hS hAb anchor v := by
  rw [nativeOrientation_metric_bracket, capOrientation_original]
  have hbr := regularOperator_bracket x d S hS hAb anchor hR p z hz q (v 0) (v 1)
  simp only [← regularIsometry_apply x d S hS hAb anchor hR p z hz q] at hbr
  rw [← hbr, (regularIsometry x d S hS hAb anchor hR p z hz q).inner_map_map]
  rfl

/-- Literal physical reading through the original end frame. -/
theorem regularOperator_end_read (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (hz : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false)
    (q : incomingComplementOpen) (v : V S hS hAb anchor) :
    regularOperator x d S hS hAb anchor hR p z.val q v =
      (S.atlas.charts p).fiberIsometry z
        ((actualEndAdjointFrame S.bundle false (coverPoint n (S.atlas.charts p).chart z) hz).symm
          (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q)
            ((initialFrame S hS hAb anchor).symm v))) := by
  unfold regularOperator
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  have h := actualEndToOriginalModelField_physical S.bundle (S.atlas.charts p) false z hz
    ((actualEndAdjointFrame S.bundle false (coverPoint n (S.atlas.charts p).chart z) hz).symm
      (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q)
        ((initialFrame S hS hAb anchor).symm v)))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

/-- The same canonical operator agrees with the exact P012 physical frame
on the original incoming overlap, before any full-axis extension. -/
theorem regularOperator_physical_read
    (r : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (he : Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion r =
      coverPoint n (S.atlas.charts p).chart z) (v : V S hS hAb anchor) :
    regularOperator x d S hS hAb anchor hR p z.val (incomingAttachmentComplementPoint x d r) v =
      (S.atlas.charts p).fiberIsometry z
        (he ▸ Geometry.P012IncomingFrame.frame x d S hS anchor hR hAb r
          ((initialFrame S hS hAb anchor).symm v)) := by
  unfold regularOperator
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  exact Geometry.P012IncomingFrame.original_chart_readback x d S hS anchor hR hAb p r z he _

#print axioms regularIsometry_apply
#print axioms regularOperator_contDiffAt
#print axioms regularInverseOperator_contDiffAt
#print axioms regularOperator_physical_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingOperators
