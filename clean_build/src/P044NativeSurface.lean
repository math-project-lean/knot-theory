import P044SurfaceCoordinateTransition
import P044NativeScalar

/-! The global original surface Cartan curvature of the SAME theta
connection.  It is constructed before any late original solution: actual
overlap arrows, both derivatives, and Cartan-frame invariance prove every
chart reads the same original surface form. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeAxisCurvatureUniqueness NativeSurfaceEndRegularity
open NativeCoverCoefficientCurvature NativeReferenceCoverCurvature PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P044Recovery P044NativeScalar P044CartanFrame
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-- A continuous multilinear form in the two actual surface tangent
slots. The chart at the point is merely its definition; all other original
charts are proved to give the identical value below. -/
def nativeOriginalSurfaceCurvature : SurfaceCurvature S.completion :=
  fun p => modelMatrixZeroZeroCLM.compContinuousMultilinearMap
    ((coverTensor S hS p (surfaceCoordinate x d n S p p)).compContinuousLinearMap
      (fun _ => surfaceCoordinateDerivative x d n S p p))

theorem nativeOriginalSurfaceCurvature_apply (p : Completion.Surface d.disk)
    (v : Fin 2 → V2) :
    nativeOriginalSurfaceCurvature x d n S hS p v =
      modelMatrix (coverTensor S hS p (surfaceCoordinate x d n S p p)
        (fun i => surfaceCoordinateDerivative x d n S p p (v i))) 0 0 := rfl

/-- Every original surface chart, at every point and in both independent
actual tangent slots, reads the same native Cartan form. -/
theorem all_chart_readback (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) :
    modelMatrix (coverTensor S hS s (surfaceCoordinate x d n S s p)
      (fun i => surfaceCoordinateDerivative x d n S s p (v i))) 0 0 =
        nativeOriginalSurfaceCurvature x d n S hS p v := by
  let z := surfaceCoordinate x d n S s p
  let w := surfaceCoordinate x d n S p p
  have hz : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion n (S.atlas.charts s).chart p hp
  have hw : w ∈ uniformizingSource S.completion n (S.atlas.charts p).chart :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion n (S.atlas.charts p).chart p
      (S.atlas.covers_surface p)
  have hbase : uniformizingMap S.completion n (S.atlas.charts s).chart z =
      uniformizingMap S.completion n (S.atlas.charts p).chart w :=
    (surface_coordinates_readback S s p hp).trans
      (surface_coordinates_readback S p p (S.atlas.covers_surface p)).symm
  obtain ⟨F,hFz,hFw⟩ := S.atlas.overlap s p z w hz hw hbase
  have hD := surfaceCoordinate_transition_derivative x d n S s p p F hp hFz
  have hcurv := P026CurvatureArrow.recovered_curvature_transition S s p F hS z hFz
    (surfaceCoordinateDerivative x d n S s p (v 0))
    (surfaceCoordinateDerivative x d n S s p (v 1))
  change coverTensor S hS p (F.change z)
      ![fderiv ℝ F.change z (surfaceCoordinateDerivative x d n S s p (v 0)),
        fderiv ℝ F.change z (surfaceCoordinateDerivative x d n S s p (v 1))] =
    F.linear z (coverTensor S hS s z
      ![surfaceCoordinateDerivative x d n S s p (v 0),
        surfaceCoordinateDerivative x d n S s p (v 1)]) at hcurv
  have hD0 := congrArg (fun L : V2 →L[ℝ] Model 4 => L (v 0)) hD
  have hD1 := congrArg (fun L : V2 →L[ℝ] Model 4 => L (v 1)) hD
  change fderiv ℝ F.change z (surfaceCoordinateDerivative x d n S s p (v 0)) = _ at hD0
  change fderiv ℝ F.change z (surfaceCoordinateDerivative x d n S s p (v 1)) = _ at hD1
  rw [hFw, hD0, hD1] at hcurv
  have hs : (fun i => surfaceCoordinateDerivative x d n S s p (v i)) =
      ![surfaceCoordinateDerivative x d n S s p (v 0),
        surfaceCoordinateDerivative x d n S s p (v 1)] := by
    ext i; fin_cases i <;> rfl
  have ht : (fun i => surfaceCoordinateDerivative x d n S p p (v i)) =
      ![surfaceCoordinateDerivative x d n S p p (v 0),
        surfaceCoordinateDerivative x d n S p p (v 1)] := by
    ext i; fin_cases i <;> rfl
  rw [nativeOriginalSurfaceCurvature_apply, hs, ht]
  rw [hcurv]
  exact (original_transition_Cartan_axis x d n S hS s p F z hFz
    (surfaceCoordinate_axis x d n S s p hp) _).symm

/-- Strict original tail zero follows from the actual native reference
operator, before any late solution or represented curvature is chosen. -/
theorem native_surface_strict_tail_zero (hAb : AbelianBoundary S)
    (p : Completion.Surface d.disk)
    (ht : 1 < actualAttachedTime d.disk (Completion.surfaceMap d.disk p)) :
    nativeOriginalSurfaceCurvature x d n S hS p = 0 := by
  let z := surfaceCoordinate x d n S p p
  have hz : z ∈ Geometry.GG13.actualStrictTail S p := by
    refine ⟨actualSurfaceCoordinates_mem_uniformizingSource S.completion n
      (S.atlas.charts p).chart p (S.atlas.covers_surface p), ?_⟩
    change 1 < actualAttachedTime d.disk
      (uniformizingMap S.completion n (S.atlas.charts p).chart z)
    dsimp only [z, surfaceCoordinate]
    rw [surface_coordinates_readback S p p (S.atlas.covers_surface p)]
    exact ht
  have hzero := coverTensor_strict_tail_zero S hS hAb p z hz
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeOriginalSurfaceCurvature_apply, hzero]
  change modelMatrixZeroZeroCLM 0 = 0
  exact map_zero _

#print axioms all_chart_readback
#print axioms native_surface_strict_tail_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeSurface
