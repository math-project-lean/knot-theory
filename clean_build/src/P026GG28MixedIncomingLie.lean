import P026GG28MixedPhysicalIncoming

/-! Lie and orientation preservation for the actual incoming full-axis
comparison, forced by its original regular gauge and density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 10000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28MixedPhysical
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG13 Geometry.GG16 Geometry.GG17 Geometry.GG25Canonical
open Geometry.GG26CanonicalFibre Window812 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapEndFrameSmooth SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020
open NativeAdjointModelIdentification NativeProductEndAdjointFrame PositiveWeightSupply NativeWeakCurvatureConstruction
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℂ

theorem hilbertGauge_bracket (g : SU2) (A B : SU2HilbertTrace.HilbertSU2) :
    SU2HilbertTrace.gaugeIsometry g (SU2HilbertTrace.bracketCoordinates A B) =
      SU2HilbertTrace.bracketCoordinates (SU2HilbertTrace.gaugeIsometry g A)
        (SU2HilbertTrace.gaugeIsometry g B) := by
  have hinv : (↑(g⁻¹) : Matrix2) * (g : Matrix2) = 1 := by
    change (↑(g⁻¹ * g) : Matrix2) = ↑(1 : SU2)
    rw [inv_mul_cancel]
  have hmul (M N : Matrix2) :
      ((g : Matrix2) * M * (↑(g⁻¹) : Matrix2)) * ((g : Matrix2) * N * (↑(g⁻¹) : Matrix2)) =
        (g : Matrix2) * (M * N) * (↑(g⁻¹) : Matrix2) := by
    calc
      _ = (g : Matrix2) * M * ((↑(g⁻¹) : Matrix2) * (g : Matrix2)) * N * (↑(g⁻¹) : Matrix2) := by
        simp only [mul_assoc]
      _ = _ := by rw [hinv, mul_one]; simp only [mul_assoc]
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.ext
  change SU2HilbertTrace.toMatrix _ = SU2HilbertTrace.toMatrix _
  simp only [SU2HilbertTrace.gaugeIsometry_apply, SU2HilbertTrace.toMatrix_gaugeLinear,
    SU2HilbertTrace.toMatrix_bracketCoordinates]
  rw [hmul, hmul, mul_sub, sub_mul]

theorem actualModelGaugeOperator_bracket (g : SU2) (A B : AdjointModel) :
    actualModelGaugeOperator g (nativeBracket A B) =
      nativeBracket (actualModelGaugeOperator g A) (actualModelGaugeOperator g B) := by
  have hr (T : AdjointModel) :
      nativeHilbertEquiv (actualModelGaugeOperator g T) =
        SU2HilbertTrace.gaugeIsometry g (nativeHilbertEquiv T) := by
    rw [actualModelGaugeOperator_apply]
    exact nativeHilbertIsometry.apply_symm_apply _
  change actualModelGaugeOperator g (actualModelBracket A B) =
    actualModelBracket (actualModelGaugeOperator g A) (actualModelGaugeOperator g B)
  apply nativeHilbertEquiv.injective
  rw [hr, actualModelBracket_hilbert, actualModelBracket_hilbert, hr, hr]
  exact hilbertGauge_bracket g _ _

universe u
theorem originalEndModelField_bracket
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ} (C : OrbifoldChart E n omega)
    (side : Bool) (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint n C.chart z).val ∈ actualEndOpen G side)
    (A B : AdjointModel) :
    actualEndToOriginalModelField E C side z.val (nativeBracket A B) =
      nativeBracket (actualEndToOriginalModelField E C side z.val A)
        (actualEndToOriginalModelField E C side z.val B) := by
  rw [actualEndToOriginalModelField_eq E C side z hz,
    actualEndToOriginalModelField_eq E C side z hz,
    actualEndToOriginalModelField_eq E C side z hz]
  exact nativeUnitaryAdjointConjugate_commutator _ A B

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (s : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a δ L)

local instance : NormedAddCommGroup (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

theorem incomingNative_bracket (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (A B : AdjointModel) :
    D.X t (nativeBracket A B) = nativeBracket (D.X t A) (D.X t B) := by
  have hc (R : AdjointModel) : ContinuousOn (fun y => D.X y R)
      (Metric.ball (a : Model 4) D.radius) :=
    D.smooth.continuousOn.clm_apply continuousOn_const
  have hb : ContinuousOn (fun y => nativeBracket (D.X y A) (D.X y B))
      (Metric.ball (a : Model 4) D.radius) := by
    have hba : ContinuousOn (fun y => nativeBracket (D.X y A))
        (Metric.ball (a : Model 4) D.radius) :=
      nativeBracket.continuous.comp_continuousOn (hc A)
    exact hba.clm_apply (hc B)
  apply p012Incoming_eqOn_of_regular_dense Metric.isOpen_ball (hc (nativeBracket A B)) hb _ ht
  intro y hy
  have hr := (D.normal_iff x d S hS anchor hR hAb s y hy.1).mpr hy.2
  let z := D.offAxisPoint x d S hS anchor hR hAb s y hy.1 hr
  have he := D.physicalPointEq x d S hS anchor hR hAb s y hy.1 hr
  have hend : (coverPoint n (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion false := by
    rw [← he]
    exact Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion _
  have hX : D.X y = (actualEndToOriginalModelField S.bundle (S.atlas.charts s) false y).comp
      (actualModelGaugeOperator
        (SourceActualIncomingNativeCapGauge001.actualIncomingNativeCapGauge S hS anchor hR hAb (D.Q y))) := by
    have h := D.capNativeOperator_eq x d S hS anchor hR hAb s y hy.1
    have hne : normalProjection y ≠ 0 := hy.2
    simpa [P012IncomingAxisFrame.capNativeOperator, hne] using h.symm
  change D.X y (nativeBracket A B) = nativeBracket (D.X y A) (D.X y B)
  rw [hX]
  simp only [ContinuousLinearMap.comp_apply]
  rw [actualModelGaugeOperator_bracket]
  exact originalEndModelField_bracket S.bundle (S.atlas.charts s) false z hend _ _

theorem incomingIsometry_bracket (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (v w : V S hS hAb anchor) :
    incomingIsometry x d S hS hAb anchor hR s D t ht (originalFibreBracket v w) =
      nativeBracket (incomingIsometry x d S hS hAb anchor hR s D t ht v)
        (incomingIsometry x d S hS hAb anchor hR s D t ht w) := by
  change D.X t ((initialFrame S hS hAb anchor).symm (originalFibreBracket v w)) =
    nativeBracket (D.X t ((initialFrame S hS hAb anchor).symm v))
      (D.X t ((initialFrame S hS hAb anchor).symm w))
  rw [initialFrame_inverse_bracket]
  exact incomingNative_bracket x d S hS hAb anchor hR s D t ht _ _

theorem incomingIsometry_orientation (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (v : Fin 3 → V S hS hAb anchor) :
    nativeOrientation (fun j => incomingIsometry x d S hS hAb anchor hR s D t ht (v j)) =
      capOrientation S hS hAb anchor v := by
  rw [nativeOrientation_metric_bracket, capOrientation_original]
  rw [← incomingIsometry_bracket,
    (incomingIsometry x d S hS hAb anchor hR s D t ht).inner_map_map]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28MixedPhysical
