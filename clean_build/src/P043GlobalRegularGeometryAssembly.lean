import P043OriginalIncomingCylinderRegular
import P043OriginalIncomingTimeParallel
import P043OriginalEndBoundaryReadback
import P043OriginalIncomingTangent
import P053E29OriginalIncomingCylinderAtlas
import P043OriginalOutgoingCylinderRegular
import P043OriginalOutgoingLocalParallel
import P043OriginalOutgoingTangent
import P053E29OriginalOutgoingCylinderAtlas

set_option maxErrors 20

/-! Preserved helper: P043GlobalIncomingRegularGauge. -/
section P043GlobalRegularGeometryAssemblyPart1


/-! The fixed-reference incoming gauge solves the actual end equation
along every regular full cylinder chart. The boundary is read from the
same original physical product point, at its arbitrary positive clock. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularGauge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeProductEndAdjointFrame
open PositiveWeightSupply
open KnotHolonomy.P043OriginalEndBoundaryReadback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "Params" => Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d
variable (D : PartialDiffeomorph J (𝓡 4) (UnitS3×ℝ) (Model 4) ∞)
  (z0 : Model 4) (hp0 : D.symm z0∈active)
local notation "κ" => chart D z0 hp0
local notation "P" => physicalPoint x d n S D z0 hp0
local notation "W" => Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion

def referenceAlong : Model 4→Params := reference x d tau ∘ κ

theorem referenceAlong_smooth : ContMDiffOn (𝓡 4) J ∞
    (referenceAlong x d tau D z0 hp0) (κ).source :=
  (reference_smooth x d tau).comp_contMDiffOn (κ).contMDiffOn_toFun

theorem boundary_eq (aEnd : physicalEndOpen S.completion false) (z : Model 4) :
    endBoundary S.completion false aEnd (W (referenceAlong x d tau D z0 hp0 z))=
      endBoundary S.completion false aEnd (P z) := by
  rw [Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_endBoundary]
  exact (boundary_product S.completion false aEnd
    (P037OriginalProduct.incomingPhysicalParameter n
      (P043OriginalIncomingCylinderTensor.parameter ((κ) z)))).symm

theorem gauge_parallel (aEnd : physicalEndOpen S.completion false)
    (z : Model 4) (hz : z∈(κ).source) (v : Model 4) (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    fderiv ℝ (fun y=>Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb
      (referenceAlong x d tau D z0 hp0 y) A) z v+
      P026Ordinary.actualEndBoundaryCoefficient (G:=S.completion) S.boundary false aEnd (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v)
        (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb
          (referenceAlong x d tau D z0 hp0 z) A)=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hr := (referenceAlong_smooth x d tau D z0 hp0).contMDiffAt
    ((κ).open_source.mem_nhds hz)
  have hP := (physicalPoint_smooth x d n S D z0 hp0).contMDiffAt
    ((κ).open_source.mem_nhds hz)
  have hBP := endBoundary_contMDiffAt S.completion false aEnd (P z)
    (point_mem x d n S ((κ) z))
  have hBW := endBoundary_contMDiffAt S.completion false aEnd
    (W (referenceAlong x d tau D z0 hp0 z))
    (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion _)
  exact P043OriginalIncomingTimeParallel.gauge_parallel x d S hS hAb anchor hR aEnd
    P (referenceAlong x d tau D z0 hp0) z hr (hP.mdifferentiableAt (by simp))
    (hBP.mdifferentiableAt (by simp)) (hBW.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall (fun y=>boundary_eq x d n S tau D z0 hp0 aEnd y)) v A

#print axioms gauge_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularGauge

end
end P043GlobalRegularGeometryAssemblyPart1

/-! Preserved helper: P043GlobalIncomingRegularMetric. -/
section P043GlobalRegularGeometryAssemblyPart2


/-! The true original metric pulled through each positive incoming
cylinder chart on its whole regular deep end. The original clock, branch
projection and every tangent slot are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P037OriginalFlat P037OriginalProduct P037ActualNative P037ProductCalibration P037OrientedCharts
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
universe u
-- P043_REGULAR_PHASE_V003_BEGIN P2_PARAMETERS
-- P043_REGULAR_PHASE_V003_END P2_PARAMETERS
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "C0" => incomingCylinderChartE4
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
-- P043_REGULAR_PHASE_V003_BEGIN P2_CHART_PARAMETERS
-- P043_REGULAR_PHASE_V003_END P2_CHART_PARAMETERS
variable (i : (Geometry.GG41Original.IncomingChartIndex×ℝ)×Bool) (z0 : Model 4) (hp0 : (C i).symm z0∈active)
local notation "κ" => chart (C i) z0 hp0
local notation "P" => physicalPoint x d n S (C i) z0 hp0

theorem clock (z : Model 4) :
    actualAttachedTime d.disk (P z).val=((κ) z).val.2 := by
  change actualAttachedTime d.disk (openEndMap (d:=d.disk) false
    (KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001.incomingNativeSphereMap n ((κ) z).val.1,⟨((κ) z).val.2,((κ) z).property.2⟩))=_
  rw [actualAttachedTime_openEnd_all]

-- P043_REGULAR_PHASE_V003_BEGIN P2_POSITIVE_DERIVATIVE_STATEMENT
-- P043_REGULAR_PHASE_V003_END P2_POSITIVE_DERIVATIVE_STATEMENT
theorem positive_derivative (z : E4) (hz : z∈(C i).target) :
    (mfderiv (𝓡 4) J (C i).symm z : E4→L[ℝ]VT)=
      (mfderiv (𝓡 4) J (C0 i.1).symm ((signEquiv (m:=4) i.2).symm z)).comp
        (signEquiv (m:=4) i.2).symm.toContinuousLinearMap := by
  -- P043_REGULAR_PHASE_V003_BEGIN P2_POSITIVE_DERIVATIVE_BODY
  -- P043_REGULAR_PHASE_V003_END P2_POSITIVE_DERIVATIVE_BODY
  have hr := P037OrientedMetric.refined_target_raw J C0 incomingCylinderData.sign incomingCylinderData.locally_constant i z hz
  have hd := mfderiv_comp z ((C0 i.1).symm.mdifferentiableAt (by simp) hr)
    (signEquiv (m:=4) i.2).symm.mdifferentiableAt
  rw [ContinuousLinearEquiv.mfderiv_eq] at hd
  exact hd

-- P043_REGULAR_PHASE_V003_BEGIN P2_METRIC_STATEMENT
-- P043_REGULAR_PHASE_V003_END P2_METRIC_STATEMENT
theorem metric (z : Model 4) (hz : z∈(κ).source)
    (ht : 1<((κ) z).val.2) (v t : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (g).tensor i z v t=S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) (mfderiv (𝓡 4) (𝓡 4) P z t) := by
  -- P043_REGULAR_PHASE_V003_BEGIN P2_METRIC_BODY
  -- P043_REGULAR_PHASE_V003_END P2_METRIC_BODY
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := (κ) z
  let R := (signEquiv (m:=4) i.2).symm
  have hd : mfderiv (𝓡 4) (𝓡 4) P z=
      (mfderiv J (𝓡 4) (incomingSourcePoint x d n S) (parameter p)).comp
        (mfderiv (𝓡 4) J (C i).symm z) := by
    have h := mfderiv_comp z ((point_smooth x d n S p).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz)
    rw [P043OriginalIncomingTangent.point_derivative x d n S,
      chart_derivative (C i) z0 hp0 z hz] at h
    exact h
  have hb : (C0 i.1).symm (R z)=p.val :=
    (chart_read (C i) z0 hp0 z hz).symm
  rw [P037ProductOriented.incomingCylinderMetric_all_slots,hd,
    positive_derivative i z hz.1]
  exact incomingChartTangent_metric x d n hn S hS (parameter p) ht i.1 (R z) hb (R v) (R t)

-- P043_REGULAR_PHASE_V003_BEGIN P2_AXIOM_AUDIT
-- P043_REGULAR_PHASE_V003_END P2_AXIOM_AUDIT
#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularMetric

end
end P043GlobalRegularGeometryAssemblyPart2

/-! Preserved helper: P043GlobalOutgoingRegularFrame. -/
section P043GlobalRegularGeometryAssemblyPart3

/-! The actual GG24 outgoing physical frame in original global
coordinates is a smooth parallel coefficient isometry on the whole deep
regular end. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingRegularFrame
open Geometry.GG41Product
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre P037OriginalFlat P037ActualNative
open P026Ordinary
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
universe u
-- P043_REGULAR_PHASE_V003_BEGIN P3_PARAMETERS
-- P043_REGULAR_PHASE_V003_END P3_PARAMETERS
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S) (anchor : Circle)
local notation "Y" => OutgoingBoundary x d n
-- P043_REGULAR_PHASE_V003_BEGIN P3_BOUNDARY_CHARTED_INSTANCE
-- P043_REGULAR_PHASE_V003_END P3_BOUNDARY_CHARTED_INSTANCE
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => Geometry.GG41Original.OutgoingNativeProductModel
local notation "V0" => InitialFibre x d S hS hAb anchor
-- P043_REGULAR_PHASE_V003_BEGIN P3_FIBRE_NORMED_INSTANCE
-- P043_REGULAR_PHASE_V003_END P3_FIBRE_NORMED_INSTANCE
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
-- P043_REGULAR_PHASE_V003_BEGIN P3_FIBRE_INNER_INSTANCE
-- P043_REGULAR_PHASE_V003_END P3_FIBRE_INNER_INSTANCE
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
-- P043_REGULAR_PHASE_V003_BEGIN P3_CHART_PARAMETERS
-- P043_REGULAR_PHASE_V003_END P3_CHART_PARAMETERS
variable (D : PartialDiffeomorph
    (𝓘(ℝ,Geometry.GG41Product.BoundaryCoord).prod 𝓘(ℝ,ℝ)) (𝓡 4)
    ((Geometry.GG41Original.OutgoingBoundary x d n)×ℝ) (Model 4) ∞)
  (z0 : Model 4)
  (hp0 : D.symm.toPartialEquiv z0∈P043OriginalOutgoingCylinderTensor.active x d n)
local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n D z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S D z0 hp0
local notation "colour0" => P043OriginalOutgoingCylinderRegular.colour x d n S hS hAb anchor D z0 hp0

def frame (z : Model 4) : V0≃ₗᵢ[ℝ]AdjointModel :=
  (P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor ((κ) z)).trans (actualOriginalFrame S.bundle (P043OriginalOutgoingCylinderTensor.point x d n S ((κ) z))).symm
local notation "L" => frame x d n S hS hAb anchor D z0 hp0
local notation "LF" => (fun z : Model 4=>
  ((L z).toContinuousLinearEquiv.toContinuousLinearMap : V0→L[ℝ]AdjointModel))

theorem frame_symm_read (z : Model 4) :
    (L z).symm.toContinuousLinearEquiv.toContinuousLinearMap=colour0 z := rfl

include D hp0 in
theorem frame_read : LF=P043OriginalOutgoingLocalColour.field x d n S hS hAb anchor κ := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  exact (P043OriginalOutgoingLocalColour.field_read x d n S hS hAb anchor κ z v).symm

include pos D hp0 in
theorem frame_smooth : ContDiffOn ℝ ∞ LF (κ).source := by
  rw [frame_read]
  exact P043OriginalOutgoingLocalColour.field_smooth x d n S hS hAb pos anchor κ
    (κ).source (κ).open_source (κ).contMDiffOn_toFun

include pos D hp0 in
theorem parallel (z : Model 4) (hz : z∈(κ).source) (ht : 1<((κ) z).val.2)
    (v : Model 4) (b : V0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    fderiv ℝ LF z v b+
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) (L z b)=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he := frame_read x d n S hS hAb anchor D z0 hp0
  change fderiv ℝ LF z v b+
    actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) (LF z b)=0
  rw [he]
  exact P043OriginalOutgoingLocalParallel.field_parallel x d n S hS hAb pos anchor κ
    (κ).source (κ).open_source (κ).contMDiffOn_toFun z hz ht v b

-- P043_REGULAR_PHASE_V003_BEGIN P3_AXIOM_AUDIT
-- P043_REGULAR_PHASE_V003_END P3_AXIOM_AUDIT
#print axioms parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingRegularFrame

end
end P043GlobalRegularGeometryAssemblyPart3

/-! Preserved helper: P043GlobalOutgoingRegularMetric. -/
section P043GlobalRegularGeometryAssemblyPart4

/-! The original physical metric in every positive outgoing regular
cylinder chart, retaining the actual whole end parameter and tangent slots. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingRegularMetric
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG41Original
open P037OriginalFlat P037OriginalProduct P037ActualNative P037ProductCalibration P037OrientedCharts
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
universe u
-- P043_REGULAR_PHASE_V003_BEGIN P4_PARAMETERS
-- P043_REGULAR_PHASE_V003_END P4_PARAMETERS
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
-- P043_REGULAR_PHASE_V003_BEGIN P4_BOUNDARY_CHARTED_INSTANCE
-- P043_REGULAR_PHASE_V003_END P4_BOUNDARY_CHARTED_INSTANCE
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => Geometry.GG41Original.OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
private def canonicalOutgoingChart
    (j : (OutgoingChartIndex x d n hn×ℝ)×Bool) :
    PartialDiffeomorph
      (𝓘(ℝ,Geometry.GG41Product.BoundaryCoord).prod 𝓘(ℝ,ℝ)) (𝓡 4)
      ((Geometry.GG41Original.OutgoingBoundary x d n)×ℝ) (Model 4) ∞ :=
  P043OutgoingCylinderAtlas.oldCharts x d n hn j
local notation "C" => canonicalOutgoingChart x d n hn
local notation "C0" => outgoingCylinderChartE4 x d n hn
local notation "cal" => outgoingCylinderData x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
-- P043_REGULAR_PHASE_V003_BEGIN P4_CHART_PARAMETERS
-- P043_REGULAR_PHASE_V003_END P4_CHART_PARAMETERS
variable (i : (OutgoingChartIndex x d n hn×ℝ)×Bool) (z0 : Model 4)
  (hp0 :
    ((canonicalOutgoingChart x d n hn i).toPartialEquiv.invFun z0 :
      (Geometry.GG41Original.OutgoingBoundary x d n)×ℝ)∈
    P043OriginalOutgoingCylinderTensor.active x d n)
local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n (C i) z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0

-- P043_REGULAR_PHASE_V003_BEGIN P4_POSITIVE_DERIVATIVE_STATEMENT
-- P043_REGULAR_PHASE_V003_END P4_POSITIVE_DERIVATIVE_STATEMENT
theorem positive_derivative (z : E4) (hz : z∈(C i).target) :
    (mfderiv (𝓡 4) J (C i).symm z : E4→L[ℝ]VT)=
      (mfderiv (𝓡 4) J (C0 i.1).symm ((signEquiv (m:=4) i.2).symm z)).comp
        (signEquiv (m:=4) i.2).symm.toContinuousLinearMap := by
  -- P043_REGULAR_PHASE_V003_BEGIN P4_POSITIVE_DERIVATIVE_BODY
  -- P043_REGULAR_PHASE_V003_END P4_POSITIVE_DERIVATIVE_BODY
  have hr := P037OrientedMetric.refined_target_raw J C0 (cal).sign (cal).locally_constant i z hz
  have hd := mfderiv_comp z ((C0 i.1).symm.mdifferentiableAt (by simp) hr)
    (signEquiv (m:=4) i.2).symm.mdifferentiableAt
  rw [ContinuousLinearEquiv.mfderiv_eq] at hd
  exact hd

-- P043_REGULAR_PHASE_V003_BEGIN P4_METRIC_STATEMENT
-- P043_REGULAR_PHASE_V003_END P4_METRIC_STATEMENT
include hS hp0 in
theorem metric (z : Model 4) (hz : z∈(κ).source)
    (ht : 1<((κ) z).val.2) (v t : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (g).tensor i z v t=S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) (mfderiv (𝓡 4) (𝓡 4) P z t) := by
  -- P043_REGULAR_PHASE_V003_BEGIN P4_METRIC_BODY
  -- P043_REGULAR_PHASE_V003_END P4_METRIC_BODY
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := (κ) z
  let R := (signEquiv (m:=4) i.2).symm
  have hd : mfderiv (𝓡 4) (𝓡 4) P z=
      (mfderiv J (𝓡 4) (outgoingSourcePoint x d n S) (parameter x d n p)).comp
        (mfderiv (𝓡 4) J (C i).symm z) := by
    have h := mfderiv_comp z ((point_smooth x d n S p).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz)
    rw [P043OriginalOutgoingTangent.point_derivative x d n S hn,
      chart_derivative x d n (C i) z0 hp0 z hz] at h
    exact h
  have hb : (C0 i.1).symm (R z)=p.val :=
    (chart_read x d n (C i) z0 hp0 z hz).symm
  let A : VT→L[ℝ]Model 4 :=
    mfderiv J (𝓡 4) (outgoingSourcePoint x d n S) (parameter x d n p)
  let U : Model 4→L[ℝ]VT := mfderiv (𝓡 4) J (C0 i.1).symm (R z)
  have hpositive : (mfderiv (𝓡 4) J (C i).symm z : Model 4→L[ℝ]VT)=
      U.comp R.toContinuousLinearMap :=
    positive_derivative x d n hn i z hz.1
  have hderiv : mfderiv (𝓡 4) (𝓡 4) P z=
      A.comp (U.comp R.toContinuousLinearMap) :=
    hd.trans (congrArg (fun L : Model 4→L[ℝ]VT => A.comp L) hpositive)
  have hmetric := outgoingChartTangent_metric x d n hn S hS anchor B
    (parameter x d n p) ht i.1 (R z) hb (R v) (R t)
  have hpoint : P z=outgoingSourcePoint x d n S (parameter x d n p) :=
    point_eq_source x d n S p
  have hslots : S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) (mfderiv (𝓡 4) (𝓡 4) P z t)=
      S.metricData.metric.tensor (outgoingSourcePoint x d n S (parameter x d n p))
        (A (U (R v))) (A (U (R t))) :=
    (congrArg (fun L : Model 4→L[ℝ]Model 4 =>
      S.metricData.metric.tensor (P z) (L v) (L t)) hderiv).trans
      (congrArg (fun q => S.metricData.metric.tensor q
        (A (U (R v))) (A (U (R t)))) hpoint)
  exact (P037ProductOriented.outgoingCylinderMetric_all_slots
    x d n hn S anchor B i z v t).trans (hmetric.trans hslots.symm)

-- P043_REGULAR_PHASE_V003_BEGIN P4_AXIOM_AUDIT
-- P043_REGULAR_PHASE_V003_END P4_AXIOM_AUDIT
#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingRegularMetric

end
end P043GlobalRegularGeometryAssemblyPart4
