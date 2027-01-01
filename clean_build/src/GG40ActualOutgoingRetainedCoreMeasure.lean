import GG40CP009NOriginalBoundaryGraph
import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeBoundaryEncode
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! R-P037 / GG40 CP012. The literal retained original R013 outgoing native
measure is finite and gives its whole true old boundary face zero mass.
This use of the actual corner-chart restrictions is not an axis-null proof
and does not replace the R013 witness. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false

open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapMetricBoundaryCoverage
open SourceCornerChartMeasure SourceCornerChartNullMeasure SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OriginalCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

private theorem actualOutgoingProjectedCapBoundary_isClosed :
    IsClosed (capProjectedBoundary x d n) := by
  change IsClosed {z : CapFilledCarrier x d n | ‖(capBranchedProjection x d n z).val‖ = 1}
  exact isClosed_eq ((continuous_subtype_val.comp (capBranchedProjection_continuous x d n)).norm)
    continuous_const

private theorem originalHalfspaceZeroFace_volume_zero :
    (volume : Measure E4) {w : E4 | w.ofLp (0 : Fin 4) = 0} = 0 := by
  let L : E4 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 4)).toLinearMap
  have hproper : LinearMap.ker L ≠ ⊤ := by
    intro h
    let e : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    have he : e ∈ (LinearMap.ker L : Submodule ℝ E4) := by
      simpa only [h] using (Submodule.mem_top : e ∈ (⊤ : Submodule ℝ E4))
    have he0 : L e = 0 := LinearMap.mem_ker.mp he
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp (0 : Fin 4) = 0 at he0
    simpa using he0
  have hker : (↑(LinearMap.ker L) : Set E4) = {w : E4 | w.ofLp (0 : Fin 4) = 0} := by
    ext w
    exact LinearMap.mem_ker
  rw [← hker]
  exact Measure.addHaar_submodule (μ := (volume : Measure E4)) _ hproper

include hn in
private theorem actualOutgoingProjectedCapBoundary_chartTarget_normalZero
    (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ w : E4, w ∈ cornerChartTarget (𝓡∂ 4) p →
      cornerChartPoint (𝓡∂ 4) p w ∈ capProjectedBoundary x d n →
      w.ofLp (0 : Fin 4) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro w hw hB
  obtain ⟨z,hz,rfl⟩ := hw
  have hz' : (chartAt (EuclideanHalfSpace 4) p).symm z ∈
      (chartAt (EuclideanHalfSpace 4) p).source :=
    (chartAt (EuclideanHalfSpace 4) p).map_target hz
  have hb : (chartAt (EuclideanHalfSpace 4) p).symm z ∈ GC01.actualBoundary x d n hn := by
    rw [gc01ActualBoundary_eq_originalProjectedBoundary x d n hn]
    simpa only [cornerChartPoint,ModelWithCorners.left_inv] using hB
  have hzero := GC01.actualBoundary_normal_zero_in_chart x d n hn p
    (b := (chartAt (EuclideanHalfSpace 4) p).symm z) hb hz'
  change ((𝓡∂ 4) ((chartAt (EuclideanHalfSpace 4) p)
    ((chartAt (EuclideanHalfSpace 4) p).symm z))).ofLp (0 : Fin 4) = 0 at hzero
  rw [(chartAt (EuclideanHalfSpace 4) p).right_inv hz] at hzero
  exact hzero

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (k : Circle)
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
  (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
  (hphys : ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V)

include hphys in
/-- Finiteness of the literal R013 native measure, not its physical projection. -/
theorem actualOutgoingRetainedCoreNativeMeasure_finite :
    IsFiniteMeasure σ :=
  hphys.2.2.2.2.1

include hphys in
/-- The original normalization on the compact cap is used exactly once. -/
theorem actualOutgoingRetainedCorePhysicalMeasure_eq :
    ν = normalizedCoverMeasure n (capBranchedProjection x d n) σ :=
  hphys.2.2.2.2.2.2.2.1

include hphys in
/-- Nullity of the actual codimension-one whole filled-cap boundary face.
This includes the branch boundary but does not follow from its axis-nullity. -/
theorem actualOutgoingRetainedCoreNativeMeasure_boundary_null :
    σ (capProjectedBoundary x d n) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_t2Space x d n
  letI := capFilled_compactSpace x d n hn
  have hA : MeasurableSet (capProjectedBoundary x d n) :=
    (actualOutgoingProjectedCapBoundary_isClosed x d n).measurableSet
  apply measure_zero_of_all_chart_zero (𝓡∂ 4) σ (capProjectedBoundary x d n) hA
  intro p
  rw [hphys.2.2.2.2.2.2.1 p]
  exact cornerChartMeasure_zero_of_null_set (𝓡∂ 4) volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p (capProjectedBoundary x d n) hA
    {w : E4 | w.ofLp (0 : Fin 4) = 0} originalHalfspaceZeroFace_volume_zero
    (actualOutgoingProjectedCapBoundary_chartTarget_normalZero x d n hn p)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
