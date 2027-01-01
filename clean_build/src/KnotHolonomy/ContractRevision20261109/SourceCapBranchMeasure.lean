import KnotHolonomy.ContractRevision20261109.SourceCornerChartNullMeasure
import KnotHolonomy.ContractRevision20261109.SourceCapBranchCoordinates
import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact
import KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

/-! The genuine branch locus is null for the SAME full-chart cap measure.
The literal normalized quotient consequently assigns zero mass to the
same original cap divisor. No punctured-domain density is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCapBranchMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledHausdorff SourceCapFilledCompact
open SourceCornerChartMeasure SourceCornerChartNullMeasure SourceCapBranchCoordinates
open SourceFiniteCoverQuotientMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capBranchMeasure_zero :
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
        σ (range (capBranchInclusion x d n))=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  letI := capFilled_t2Space x d n
  letI := capFilled_compactSpace x d n hn
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  dsimp only
  intro g σ hσ
  have hA := (capBranchRange_closed x d n).measurableSet
  apply measure_zero_of_all_chart_zero (𝓡∂ 4) σ _ hA
  intro p
  rw [hσ p]
  cases p with
  | inl e =>
    apply cornerChartMeasure_zero_of_null_set (𝓡∂ 4) volume b g
      (capCoverInclusion x d n e) _ hA ∅ (measure_empty)
    intro w hw hbr
    exact False.elim (capCoverChartPoint_not_branch x d n hn e w hw hbr)
  | inr p =>
    apply cornerChartMeasure_zero_of_null_set (𝓡∂ 4) volume b g
      (capBranchInclusion x d n p) _ hA
      {w : E4 | ASDGeometry.normalProjection w=0} actualNormalAxis_measure_zero
    exact capAxisChartPoint_normal_zero x d n hn p

theorem normalizedCapMeasure_divisor_zero :
    letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
    letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
    ∀ σ : Measure (CapFilledCarrier x d n),σ (range (capBranchInclusion x d n))=0→
      normalizedCoverMeasure n (capBranchedProjection x d n) σ
        {y : ClosedBall4 | y.val∈sourceCapDivisor x d}=0 := by
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  intro σ hσ
  have hD : MeasurableSet {y : ClosedBall4 | y.val∈sourceCapDivisor x d} :=
    ((sourceCapDivisor_closed x d).preimage continuous_subtype_val).measurableSet
  have hπ := (capBranchedProjection_continuous x d n).measurable
  have he : capBranchedProjection x d n ⁻¹' {y : ClosedBall4 | y.val∈sourceCapDivisor x d}=
      range (capBranchInclusion x d n) := by
    ext z
    exact capBranchedProjection_divisor_iff x d n z
  rw [normalizedCoverMeasure,Measure.smul_apply,Measure.map_apply hπ hD,he,hσ]
  exact mul_zero _

#print axioms capBranchMeasure_zero
#print axioms normalizedCapMeasure_divisor_zero
end KnotHolonomy.ContractRevision20261109.SourceCapBranchMeasure
