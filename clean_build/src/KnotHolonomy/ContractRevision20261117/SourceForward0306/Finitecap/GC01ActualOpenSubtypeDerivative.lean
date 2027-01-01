import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativePhaseLinear
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Open restrictions retain the exact tangent coordinates, also with boundary.
This uses the actual self-chart derivative identity, not Boundaryless. -/
theorem openSubtype_mfderiv_identity {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (U : TopologicalSpace.Opens M) (a : U) :
    mfderiv I I (Subtype.val : U → M) a = ContinuousLinearMap.id ℝ E := by
  have ha : a.val ∈ (chartAt H a.val).source := mem_chart_source _ _
  have hi : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hd := (hi a).mdifferentiableAt (by simp)
  have ho := (mdifferentiableOn_extChartAt (I := I) (x := a.val) a.val ha).mdifferentiableAt
    ((chartAt H a.val).open_source.mem_nhds ha)
  have hc := ho.hasMFDerivAt.comp a hd.hasMFDerivAt
  have he : mfderiv I (modelWithCornersSelf ℝ E) (extChartAt I a) a =
      (mfderiv I (modelWithCornersSelf ℝ E) (extChartAt I a.val) a.val).comp
        (mfderiv I I (Subtype.val : U → M) a) := hc.mfderiv
  rw [mfderiv_extChartAt_self,mfderiv_extChartAt_self] at he
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L => L v) he
  exact hv.symm

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel
open KnotHolonomy.Geometry.SurfaceLocalGeometry

theorem actualCapSurfaceRestriction_mfderiv (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : capSmoothSurfaceOpen x d p) :
    mfderiv boundaryModel boundaryModel
      (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) a =
      ContinuousLinearMap.id ℝ E2 :=
  openSubtype_mfderiv_identity boundaryModel _ a

theorem actualCapNormalRestriction_mfderiv (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (a : capSmoothNormalDisk x d) :
    mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
      (Subtype.val : capSmoothNormalDisk x d → E2) a =
      ContinuousLinearMap.id ℝ E2 :=
  openSubtype_mfderiv_identity (modelWithCornersSelf ℝ E2) _ a

#print axioms openSubtype_mfderiv_identity
#print axioms actualCapSurfaceRestriction_mfderiv
#print axioms actualCapNormalRestriction_mfderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
