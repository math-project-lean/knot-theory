import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304ProperSliceStrictRadialCollar
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SurfaceBoundaryDefiningFunction
open KnotHolonomy.Geometry.SurfaceRelativeMorse
open KnotHolonomy.Geometry.SurfaceBoundaryAtlas
open KnotHolonomy.Geometry.SurfaceOuterCollarField
open KnotHolonomy.Geometry.SurfaceNativeDiskRecognition

private theorem preferred_derivatives_at_boundary_maximum
    {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]
    [IsManifold boundaryModel ∞ M]
    (h : M → ℝ) (hh : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ h)
    (p : M) (hp : boundaryModel.IsBoundaryPoint p)
    (hupper : ∀ q, h q ≤ 1) (hvalue : h p = 1) :
    mvfderiv boundaryModel h p (chartTangent p normalVector) ≤ 0 ∧
      mvfderiv boundaryModel h p (chartTangent p tangentVector) = 0 := by
  let x := extChartAt boundaryModel p p
  let g := writtenInExtChartAt boundaryModel 𝓘(ℝ) p h
  have hx : x 0 = 0 := (maximalChart_boundary_iff (chartAt HalfPlane p)
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p)
    (mem_chart_source HalfPlane p)).mp hp
  have hgx : g x = 1 := by
    change h ((extChartAt boundaryModel p).symm (extChartAt boundaryModel p p)) = 1
    rw [preferredChart_inverse_at_base]
    exact hvalue
  have hmax : IsLocalMaxOn g (range boundaryModel) x := by
    filter_upwards [] with y
    rw [hgx]
    exact hupper ((extChartAt boundaryModel p).symm y)
  have hd := ((contMDiffAt_iff.mp (hh p)).2.differentiableWithinAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hn := hmax.hasFDerivWithinAt_nonpos hd
    (mem_posTangentConeAt_halfPlane (v := normalVector) self_mem_nhdsWithin hx (by simp))
  have ht := hmax.hasFDerivWithinAt_eq_zero hd
    (mem_posTangentConeAt_halfPlane (v := tangentVector) self_mem_nhdsWithin hx (by simp))
    (mem_posTangentConeAt_halfPlane (v := -tangentVector) self_mem_nhdsWithin hx (by simp))
  constructor
  · rw [(hh p).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.mvfderiv]
    change fderivWithin ℝ g (range boundaryModel) x
      (tangentSpaceCastModel boundaryModel p (chartTangent p normalVector)) ≤ 0
    rw [chartTangent_coordinates]
    exact hn
  · rw [(hh p).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.mvfderiv]
    change fderivWithin ℝ g (range boundaryModel) x
      (tangentSpaceCastModel boundaryModel p (chartTangent p tangentVector)) = 0
    rw [chartTangent_coordinates]
    exact ht

private theorem normalized_preferred_normal_pos
    {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]
    [IsManifold boundaryModel ∞ M] [T2Space M] [CompactSpace M]
    (f : C^∞⟮boundaryModel, M; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p : M) (hp : boundaryModel.IsBoundaryPoint p) :
    0 < (tangentSpaceCastModel boundaryModel p
      (normalizedInwardField f hBC p)) 0 := by
  have hcoords :
      mvfderiv boundaryModel f p (normalizedInwardField f hBC p) =
        (tangentSpaceCastModel boundaryModel p (normalizedInwardField f hBC p)) 0 *
          mvfderiv boundaryModel f p (chartTangent p normalVector) := by
    conv_lhs => rw [tangent_eq_preferred_coordinates p (normalizedInwardField f hBC p)]
    simp only [map_add, map_smul, smul_eq_mul,
      relative_preferred_tangent_zero f hBC hp, mul_zero, add_zero]
  have hfield := (normalizationNeighborhood_spec f hBC).2.2 p
    ((normalizationNeighborhood_spec f hBC).2.1 hp)
  rw [hcoords] at hfield
  have hn := hBC.2.2 p hp
  by_contra hnot
  have hc : (tangentSpaceCastModel boundaryModel p
      (normalizedInwardField f hBC p)) 0 ≤ 0 := le_of_not_gt hnot
  have hnonneg := mul_nonneg_of_nonpos_of_nonpos hc hn.le
  linarith

theorem proper_slice_normalized_collar_radial_neg
    (S : CompactOrientedSurface.{u}) (K : Representative)
    (v : ProperSliceSurface S K) (z : Circle) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let p := S.boundary.map z
  mvfderiv boundaryModel (fun q : S.core.carrier => ‖v.embedding q‖ ^ 2) p
    (normalizedInwardField f bc p) < 0 := by
  let p := S.boundary.map z
  let h : S.core.carrier → ℝ := fun q => ‖v.embedding q‖ ^ 2
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  have hp : p ∈ boundaryModel.boundary S.core.carrier := by
    rw [← S.boundary.wholeBoundary]
    exact ⟨z, rfl⟩
  have hh : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ h := by
    simpa only [Function.comp_def] using
      (contDiff_norm_sq ℝ).comp_contMDiff v.embedding.contMDiff
  have hupper : ∀ q, h q ≤ 1 := by
    intro q
    change ‖v.embedding q‖ ^ 2 ≤ 1
    obtain hq | hq := boundaryModel.isInteriorPoint_or_isBoundaryPoint q
    · have hlt := v.interior_mem q hq
      nlinarith [norm_nonneg (v.embedding q)]
    · rw [v.boundary_mem q hq]
      norm_num
  have hvalue : h p = 1 := by
    change ‖v.embedding p‖ ^ 2 = 1
    rw [v.boundary_mem p hp]
    norm_num
  obtain ⟨hn, ht⟩ := preferred_derivatives_at_boundary_maximum h hh p hp hupper hvalue
  have hne : mvfderiv boundaryModel h p (chartTangent p normalVector) ≠ 0 := by
    intro ha
    have hzero : mvfderiv boundaryModel h p = 0 := by
      ext w
      conv_lhs => rw [tangent_eq_preferred_coordinates p w]
      simp only [map_add, map_smul, ha, ht, smul_zero, add_zero, _root_.zero_apply]
    exact (v.neat p hp) ((mvfderiv_eq_zero_iff h p).mp hzero)
  have hneg : mvfderiv boundaryModel h p (chartTangent p normalVector) < 0 := by
    by_contra hnot
    exact hne (le_antisymm hn (not_lt.mp hnot))
  have hw := normalized_preferred_normal_pos f bc p hp
  calc
    mvfderiv boundaryModel h p (normalizedInwardField f bc p) =
        (tangentSpaceCastModel boundaryModel p (normalizedInwardField f bc p)) 0 *
          mvfderiv boundaryModel h p (chartTangent p normalVector) := by
      conv_lhs => rw [tangent_eq_preferred_coordinates p (normalizedInwardField f bc p)]
      simp only [map_add, map_smul, smul_eq_mul, ht, mul_zero, add_zero]
    _ < 0 := mul_neg_of_pos_of_neg hw hneg

end KnotHolonomy.ProofExecution20261021.Task0304ProperSliceStrictRadialCollar
