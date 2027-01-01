import P044RetainedGeometry

/-!
Recovery and strict-tail control for the original all-slot cover tensor.
This module identifies the extension supplied by an AxisCurvatureRelation
with the independently recovered native tensor.  Its lemmas with an explicit
relation argument are internal consumers; the global relation itself is a
separate PH04 construction obligation.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Recovery
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeReferenceCoverCurvature
open NativeAxisCurvatureUniqueness NativeSurfaceEndRegularity PositiveWeightSupply
open Geometry.GG13StrictTailZero

local instance : NormedAddCommGroup (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

/-- The fixed original cover choice is recovered by the native 1/8 map.
No choice is made from the surface relation being checked. -/
def coverTensor (p : Completion.Surface d) :=
  recoveredCoverTensor (referenceCoverCoefficients S hS p)

theorem coverTensor_continuous (p : Completion.Surface d) :
    ContinuousOn (coverTensor S hS p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart) :=
  (referenceCoverTensor_contDiffOn S hS p).continuousOn

theorem coverTensor_readback
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (v : Fin 2 → Model 4) :
    coverTensor S hS p z.val v = (S.atlas.charts p).fiberIsometry z
      (F (coverPoint n (S.atlas.charts p).chart z)
        (fun i => coverTangent n (S.atlas.charts p).chart z (v i))) :=
  recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts p) S.adjoint
    S.reference S.nativeAdjoint (referenceCoverCoefficients S hS p)
    (referenceCoverCoefficients_condition S hS p) F hF z v

/-- Existence and actual off-axis readback precede this uniqueness step. -/
theorem continuous_extension_is_recovered
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (p : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource S.completion n (S.atlas.charts p).chart))
    (hfF : ∀ (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
      (v : Fin 2 → Model 4), f z.val v = (S.atlas.charts p).fiberIsometry z
        (F (coverPoint n (S.atlas.charts p).chart z)
          (fun i => coverTangent n (S.atlas.charts p).chart z (v i)))) :
    EqOn f (coverTensor S hS p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart) := by
  apply actualContinuousExtension_unique S.completion n (S.atlas.charts p).chart
    f (coverTensor S hS p) hf (coverTensor_continuous S hS p)
  intro z hz
  apply ContinuousMultilinearMap.ext
  intro v
  exact (hfF ⟨z,hz⟩ v).trans (coverTensor_readback S hS F hF p ⟨z,hz⟩ v).symm

theorem coverTensor_strict_tail_zero
    (hAb : AbelianBoundary S) (p : Completion.Surface d)
    (z : Model 4) (hz : z ∈ Geometry.GG13.actualStrictTail S p) :
    coverTensor S hS p z = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  change NativeAdjointCurvatureRecovery.curvatureRecovery
    (coverOperatorCurvature (referenceCoverCoefficients S hS p) z (v 0) (v 1)) = 0
  have hop := original_selected_cover_strictTail_zero_all_slots S hS hAb p z hz (v 0) (v 1)
  change coverOperatorCurvature (referenceCoverCoefficients S hS p) z (v 0) (v 1) = 0 at hop
  rw [hop]
  exact NativeAdjointCurvatureRecovery.curvatureRecovery.map_zero

/-- The exact surface point in a selected atlas chart maps back to the
same physical point under the radius-preserving original uniformizer. -/
theorem surface_coordinates_readback (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.atlas.charts s).chart.chart.target) :
    uniformizingMap S.completion n (S.atlas.charts s).chart
      ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d p)) =
        Completion.surfaceMap d p := by
  let C := (S.atlas.charts s).chart
  let z := C.chart.symm (Completion.surfaceMap d p)
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have ha : z 2 = 0 ∧ z 3 = 0 := (C.surface_iff z hz).mp (by
    rw [C.chart.right_inv hp]
    exact mem_range_self p)
  have hn : normalUniformizingCoordinates n z = z :=
    normalUniformizingCoordinates_eq_self_of_axis n z
      ((normalProjection_eq_zero_iff z).mpr ha)
  change C.chart (normalUniformizingCoordinates n z) = Completion.surfaceMap d p
  rw [hn, C.chart.right_inv hp]

include hS in
/-- Any actual represented axis relation has zero value on each literal
strict physical tail.  PH04 supplies the relation used by the final PH05
consumer; the vanishing proof itself introduces no flatness premise. -/
theorem represented_axis_strict_tail_zero
    (hAb : AbelianBoundary S)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (Omega : SurfaceCurvature S.completion)
    (hOmega : AxisCurvatureRelation S F Omega)
    (p : Completion.Surface d)
    (ht : 1 < actualAttachedTime d (Completion.surfaceMap d p)) :
    Omega p = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  obtain ⟨f,hfc,hfF,hfOmega⟩ := hOmega p
  have heq := continuous_extension_is_recovered S hS F hF p f hfc hfF
  let C := (S.atlas.charts p).chart
  let z := C.chart.symm (Completion.surfaceMap d p)
  have hp := S.atlas.covers_surface p
  have hz : z ∈ uniformizingSource S.completion n C :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion n C p hp
  have ht' : z ∈ Geometry.GG13.actualStrictTail S p := by
    refine ⟨hz, ?_⟩
    change 1 < actualAttachedTime d (uniformizingMap S.completion n
      (S.atlas.charts p).chart
      ((S.atlas.charts p).chart.chart.symm (Completion.surfaceMap d p)))
    rw [surface_coordinates_readback S p p hp]
    exact ht
  have hfzero : f z = 0 := (heq hz).trans (coverTensor_strict_tail_zero S hS hAb p z ht')
  apply ContinuousMultilinearMap.ext
  intro v
  have hread := (hfOmega p hp).2 v
  change modelMatrix (f z _) 0 0 = Omega p v at hread
  rw [hfzero] at hread
  simpa [modelMatrix, AdjointFiber.toEnd, FrobeniusEnd.toEnd] using hread.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Recovery
