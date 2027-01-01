import KnotHolonomy.ContractRevision20261109.SourceCapBoundaryMeasure
import KnotHolonomy.ContractRevision20261109.SourceCapBoundaryIdentification

/-! The SAME cap measure and its normalized quotient give zero mass to
both actual physical unit-sphere boundaries, using the proved intrinsic
boundary identification. No original S.measure equality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCapPhysicalBoundaryMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledHausdorff SourceCapFilledCompact
open SourceCornerChartMeasure SourceCapBoundaryMeasure SourceCapBoundaryIdentification
open SourceFiniteCoverQuotientMeasure SourceCapMetricBoundaryCoverage

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capProjectedBoundaryMeasure_zero :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
    letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∀ g : ∀ z : CapFilledCarrier x d n,
        TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
      ∀ σ : Measure (CapFilledCarrier x d n),
        (∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
          cornerChartMeasure (𝓡∂ 4) volume b g p)→
        σ (capProjectedBoundary x d n)=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  dsimp only
  intro g σ hσ
  rw [capProjectedBoundary_eq_intrinsic x d n hn]
  exact capIntrinsicBoundaryMeasure_zero x d n hn g σ hσ

theorem normalizedCapMeasure_boundary_zero :
    letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
    letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
    ∀ σ : Measure (CapFilledCarrier x d n),σ (capProjectedBoundary x d n)=0→
      normalizedCoverMeasure n (capBranchedProjection x d n) σ
        {y : ClosedBall4 | ‖y.val‖=1}=0 := by
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  intro σ hσ
  have hB : MeasurableSet {y : ClosedBall4 | ‖y.val‖=1} :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet
  have hπ := (capBranchedProjection_continuous x d n).measurable
  rw [normalizedCoverMeasure,Measure.smul_apply,Measure.map_apply hπ hB]
  change (n:ℝ≥0∞)⁻¹ * σ (capProjectedBoundary x d n)=0
  rw [hσ,mul_zero]

theorem capNorm_strict_ae_of_boundary_null :
    letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
    ∀ σ : Measure (CapFilledCarrier x d n),σ (capProjectedBoundary x d n)=0→
      ∀ᵐ z∂σ,‖(capBranchedProjection x d n z).val‖<1 := by
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  intro σ hσ
  apply ae_iff.mpr
  apply measure_mono_null (t := capProjectedBoundary x d n) _ hσ
  intro z hz
  change ‖(capBranchedProjection x d n z).val‖=1
  have hle : ‖(capBranchedProjection x d n z).val‖≤1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (capBranchedProjection x d n z).property
  exact le_antisymm hle (le_of_not_gt hz)

#print axioms capProjectedBoundaryMeasure_zero
#print axioms normalizedCapMeasure_boundary_zero
#print axioms capNorm_strict_ae_of_boundary_null
end KnotHolonomy.ContractRevision20261109.SourceCapPhysicalBoundaryMeasure
