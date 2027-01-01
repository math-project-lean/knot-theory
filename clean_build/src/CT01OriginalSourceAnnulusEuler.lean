import CT01OriginalActualIntegralAngularSplit
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceAnnulusEuler
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects Completion EndpointIndexContracts
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceInteriorAnnulus
open NativeActualOriginalSourceEuler
variable {K : Representative} (d : ImmersedDisk K)

/-- A true interior point of the literal compact annular source; not an
attached-clock point or a point chosen on the caps. -/
theorem original_source_actual_interior_exists :
    ∃ p : PuncturedSource d, (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p := by
  let m : unitInterval := ⟨1/2,by norm_num⟩
  let p := (actualSourceAnnulusHomeomorph d).symm (1,m)
  refine ⟨p,((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 ?_⟩
  intro h
  change actualSourceAnnulusParametrization d (1,m) ∈
    (modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d) at h
  rcases (originalAnnulusParametrization_boundary_iff d 1 m).mp h with hm|hm
  · have e := congrArg Subtype.val hm
    change (1/2:ℝ) = 0 at e
    norm_num at e
  · have e := congrArg Subtype.val hm
    change (1/2:ℝ) = 1 at e
    norm_num at e

/-- The frozen SOURCE band Euler term is zero on the literal original
annulus, with exact integral ranks 1−1+0. No ambient or filled Euler. -/
theorem original_literal_source_band_euler :
    TopologyData.surfaceEuler (d:=d) = 0 ∧
    TopologyData.surfaceEuler (d:=d) =
      (Module.finrank ℤ (integralSingularHomology 0 (PuncturedSource d)) : ℤ) -
        (Module.finrank ℤ (integralSingularHomology 1 (PuncturedSource d)) : ℤ) +
        (Module.finrank ℤ (integralSingularHomology 2 (PuncturedSource d)) : ℤ) := by
  refine ⟨original_contract_surfaceEuler_zero d,?_⟩
  rw [original_contract_surfaceEuler_zero d,originalSourceH0_rank d,originalSourceH1_rank d,originalSourceH2_rank d]
  norm_num

#print axioms original_source_actual_interior_exists
#print axioms original_literal_source_band_euler
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceAnnulusEuler
