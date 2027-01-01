import P040CT08CoefficientBridge

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open Set Function CategoryTheory Manifold DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open SourceEndpointContracts SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031052 GP031054 DG01 DG01.RationalCap P040DG11
attribute [local instance] quotientTopology

/-- The CT01 and PD04 rank-two reference marks are literally the same
original integral triangulated square. -/
theorem native_plane_mark_eq : CT01ActualPlaneCubeMark.literalPlaneTwo = PD04.literalPlaneTwo := rfl

/-- Compare the two local-class presentations while the chart and the
reference class are symbolic, before specializing the inverse normalizer. -/
private theorem native_primitive_point_eq
    {Y E : Type} [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (μ : integralLocalHomology k (0 : E))
    (e : OpenPartialHomeomorph Y E) (p : Y) (hp : p ∈ e.source) :
    CT01LiteralRationalOriginalPointMark.originalPrimitivePointOrientation k μ e p hp =
      chartPointClass k e p hp μ := by
  change (CT01LiteralIntegralRationalAbsolute.integerToRationalRelativeH ({p}ᶜ) k).hom _ = _
  rw [native_relative_coefficient]
  rfl

/-- The original CT08 chart mark and the actual PD05 local class have the
same recentered chart, coefficient map, and literal square. -/
theorem native_chart_mark_eq
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (PD04.V 2) Y] [IsManifold (𝓡 2) ∞ Y] [T2Space Y]
    (p : Y) (R : PD04.V 2 ≃L[ℝ] PD04.V 2) :
    CT01LiteralRationalOriginalPointMark.rationalOriginalPhysicalPointMark p R =
      chartPointClass 2 (CT01ActualSmoothChartOverlap.correctedSurfaceChart p R) p
        ⟨mem_chart_source _ _,trivial⟩ PD04.literalPlaneTwo := by
  simpa only [CT01LiteralRationalOriginalPointMark.rationalOriginalPhysicalPointMark,
    native_plane_mark_eq] using
    native_primitive_point_eq 2 PD04.literalPlaneTwo
      (CT01ActualSmoothChartOverlap.correctedSurfaceChart p R) p
      (show p ∈ (CT01ActualSmoothChartOverlap.correctedSurfaceChart p R).source from
        ⟨mem_chart_source _ _, trivial⟩)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "YS" => OriginalSigma x d raw.completion
local instance : ChartedSpace (PD04.V 2) YS := originalSigmaChartedSpace x d raw.completion
local instance : IsManifold (𝓡 2) ∞ YS :=
  (GP031067.actual_closed_surface_law x d n raw).2.1
local instance : T2Space YS := originalSigmaHausdorff x d raw.completion

/-- The very orientation selected by the original CT08 positive capping
record, whose following class is the CT09 selectedClass. -/
def selectedOrientation : SmoothOrientation (n:=2) YS :=
  Classical.choose (actual_CT08Data_fromRaw x d n raw).positiveCappings

theorem selectedOrientation_ray (p : YS) (v : Fin 2 → PD04.V 2) :
    0 < (selectedOrientation x d n raw).topForm p v ↔
      CT01ActualOriginalSurfaceRay.actualSigmaRay x d raw.completion
        (GP031044Record.actual_same_completion x d n raw) p v :=
  (Classical.choose_spec (actual_CT08Data_fromRaw x d n raw).positiveCappings).1 p v

/-- Exact rational point restriction of the original CT09 selected class,
using the canonical positive chart of that same selected CT08 orientation. -/
theorem selectedClass_canonical_positive (p : YS) :
    (PD06.absoluteRestriction (TopCat.of YS) 2 {p}).hom
      (CT09Packet.selectedClass x d n raw) =
      chartPointClass 2 (PD06.surfacePointChart (selectedOrientation x d n raw) p) p
        (PD06.surfacePointChart_source (selectedOrientation x d n raw) p) PD04.literalPlaneTwo := by
  have hw := Classical.choose_spec
    (Classical.choose_spec (actual_CT08Data_fromRaw x d n raw).positiveCappings).2
  have he := Classical.choose_spec hw
  have h := he.2.1 p (PD06.surfacePointCorrection (selectedOrientation x d n raw) p)
    (PD06.surfacePointCorrection_pos (selectedOrientation x d n raw) p)
  rw [PD06.ct08_absoluteRestriction_eq_point_projection]
  exact h.trans (native_chart_mark_eq p (PD06.surfacePointCorrection (selectedOrientation x d n raw) p))

#print axioms native_plane_mark_eq
#print axioms native_primitive_point_eq
#print axioms native_chart_mark_eq
#print axioms selectedOrientation_ray
#print axioms selectedClass_canonical_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
