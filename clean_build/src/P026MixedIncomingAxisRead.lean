import P026MixedIncomingOperators
import P026MixedIncomingReference

/-! Canonical regular incoming-cap/original-chart fibre comparison. Both
operators use the actual incoming native gauge, original end frame, and
one unchanged initial fibre; no axis extension is chosen here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 15000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingAxisRead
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


open P026MixedIncomingOperators
open SourceActualIncomingNativeDeckIsotropy001
open Geometry.GG02.Incoming809

theorem capRotation_eq (k : ZMod n) (q r : incomingComplementOpen)
    (h : q.val.val = actual958AmbientCLE n k r.val.val) :
    q = actualIncomingNativeCapRotation (deckCircle n (k.val : ℤ)) r := by
  apply Subtype.ext
  apply Subtype.ext
  rw [actualIncomingNativeCapRotation_value]
  exact h

variable [NeZero n]
variable {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb p a δ L)

omit [NeZero n] in
theorem incomingOperator_originalGauge (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (hr : normalProjection t ≠ 0)
    (v : V S hS hAb anchor) :
    incomingOperator x d S hS hAb anchor hR p D t v =
      regularOperator x d S hS hAb anchor hR p t (D.Q t) v := by
  have hX := D.capNativeOperator_eq x d S hS anchor hR hAb p t ht
  have hx : D.X t =
      (actualEndToOriginalModelField S.bundle (S.atlas.charts p) false t).comp
        (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb (D.Q t))) := by
    simpa [P012IncomingAxisFrame.capNativeOperator, hr] using hX.symm
  unfold incomingOperator regularOperator
  rw [hx]
  rfl

theorem axis_forward_read (_hn : 0 < n) (hPositive : PositiveNormalConvention S)
    (D20 : GG20Data x d S anchor) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (hr : normalProjection t ≠ 0)
    (q : incomingComplementOpen) (k : ZMod n)
    (hv : q.val.val = actual958AmbientCLE n k
      (incoming773LiftPoint x d n (D.nativePoint x d S hS anchor hR hAb p t ht)).val)
    (v : V S hS hAb anchor) :
    regularOperator x d S hS hAb anchor hR p t q
        (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k) v) =
      incomingOperator x d S hS hAb anchor hR p D t v := by
  have hq : q = actualIncomingNativeCapRotation (deckCircle n (k.val : ℤ)) (D.Q t) := by
    apply capRotation_eq
    have hnz := (D.normal_iff x d S hS anchor hR hAb p t ht).mpr hr
    rw [D.nativeLift_readback x d S hS anchor hR hAb p t ht hnz]
    exact hv
  have ha := incoming_reads_actual_GG26_action x d S hS hAb hPositive anchor D20 hR p
    (k.val : ℤ) (D.Q t) v
  have ha' : (initialFrame S hS hAb anchor).symm
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k) v) =
      (S.atlas.charts p).isotropy (k.val : ℤ) ((initialFrame S hS hAb anchor).symm v) := by
    simpa using ha
  rw [incomingOperator_originalGauge x d S hS hAb anchor hR p D t ht hr]
  unfold regularOperator
  simp only [ContinuousLinearMap.comp_apply]
  change actualEndToOriginalModelField S.bundle (S.atlas.charts p) false t
      (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q)
        ((initialFrame S hS hAb anchor).symm
          (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k) v))) =
    actualEndToOriginalModelField S.bundle (S.atlas.charts p) false t
      (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb (D.Q t))
        ((initialFrame S hS hAb anchor).symm v))
  rw [ha', hq, actualIncomingNativeCapGauge_original_isotropy S hS anchor hAb hR hPositive p]

theorem axis_inverse_read (hn : 0 < n) (hPositive : PositiveNormalConvention S)
    (D20 : GG20Data x d S anchor) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (hr : normalProjection t ≠ 0)
    (q : incomingComplementOpen) (k : ZMod n)
    (hv : q.val.val = actual958AmbientCLE n k
      (incoming773LiftPoint x d n (D.nativePoint x d S hS anchor hR hAb p t ht)).val)
    (v : AdjointModel) :
    regularInverseOperator x d S hS hAb anchor hR p t q v =
      Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k)
        (incomingInverseOperator x d S hS hAb anchor hR p D t v) := by
  have hnz := (D.normal_iff x d S hS anchor hR hAb p t ht).mpr hr
  let z := D.offAxisPoint x d S hS anchor hR hAb p t ht hnz
  have hend : (coverPoint n (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion false := by
    rw [← D.physicalPointEq x d S hS anchor hR hAb p t ht hnz]
    exact Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion _
  apply (regularIsometry x d S hS hAb anchor hR p z hend q).injective
  simp only [regularIsometry_apply]
  change regularOperator x d S hS hAb anchor hR p t q
      (regularInverseOperator x d S hS hAb anchor hR p t q v) =
    regularOperator x d S hS hAb anchor hR p t q
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k)
        (incomingInverseOperator x d S hS hAb anchor hR p D t v))
  have hi : regularOperator x d S hS hAb anchor hR p t q
      (regularInverseOperator x d S hS hAb anchor hR p t q v) = v :=
    regular_right_inverse x d S hS hAb anchor hR p z hend q v
  rw [hi,
    axis_forward_read x d S hS hAb anchor hR p D hn hPositive D20 t ht hr q k hv,
    incomingInverseOperator_apply x d S hS hAb anchor hR p D t ht,
    ← incomingIsometry_apply x d S hS hAb anchor hR p D t ht]
  exact ((incomingIsometry x d S hS hAb anchor hR p D t ht).apply_symm_apply v).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingAxisRead
