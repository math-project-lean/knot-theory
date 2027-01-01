import KnotHolonomy.ContractRevision20261020.PositiveWeightAxisBumps

/-! Exact norm-preserving lifts and compact preimages for the original
four-dimensional normal cover. The selector is used only pointwise; no
smoothness across its angular cut is asserted. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open NormalCone CompatibleCover PositiveWeightSupply

theorem actualNormalCoordinate_decomposition (z : Model 4) :
    ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection z) = z := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
      ASDGeometry.normalProjection, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem actualNormalCoordinate_norm_sq (z : Model 4) :
    ‖z‖^2 = ‖ASDGeometry.tangentialProjection z‖^2 + ‖ASDGeometry.normalProjection z‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, ASDGeometry.tangentialProjection,
    ASDGeometry.normalProjection, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ] <;> ring

theorem actualNormalUniformizingCoordinates_norm (nu : ℕ) (z : Model 4) :
    ‖ASDGeometry.normalUniformizingCoordinates nu z‖ = ‖z‖ := by
  have hs := actualNormalCoordinate_norm_sq (ASDGeometry.normalUniformizingCoordinates nu z)
  rw [actualTangentialProjection_uniformizing, actualNormalProjection_uniformizing,
    coverMap_norm, ← actualNormalCoordinate_norm_sq] at hs
  nlinarith [norm_nonneg z, norm_nonneg (ASDGeometry.normalUniformizingCoordinates nu z)]

def actualNormalCoverSection (nu : ℕ) (z : Model 4) : Model 4 :=
  ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion
    (coverSection nu (ASDGeometry.normalProjection z))

theorem actualNormalCoverSection_normalProjection (nu : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (actualNormalCoverSection nu z) =
      coverSection nu (ASDGeometry.normalProjection z) := by
  simp only [actualNormalCoverSection, map_add, actualNormalProjection_tangentialProjection,
    actualNormalProjection_normalInclusion, zero_add]

theorem actualNormalCoverSection_tangentialProjection (nu : ℕ) (z : Model 4) :
    ASDGeometry.tangentialProjection (actualNormalCoverSection nu z) =
      ASDGeometry.tangentialProjection z := by
  simp only [actualNormalCoverSection, map_add, actualTangentialProjection_idempotent,
    actualTangentialProjection_normalInclusion, add_zero]

theorem actualNormalCoverSection_covers (nu : ℕ) (hnu : 0 < nu) (z : Model 4) :
    ASDGeometry.normalUniformizingCoordinates nu (actualNormalCoverSection nu z) = z := by
  rw [ASDGeometry.normalUniformizingCoordinates, actualNormalCoverSection_normalProjection,
    actualNormalCoverSection_tangentialProjection,
    coverSection_covers (Nat.ne_of_gt hnu), actualNormalCoordinate_decomposition]

theorem actualNormalCoverSection_norm (nu : ℕ) (z : Model 4) :
    ‖actualNormalCoverSection nu z‖ = ‖z‖ := by
  have hs := actualNormalCoordinate_norm_sq (actualNormalCoverSection nu z)
  rw [actualNormalCoverSection_tangentialProjection, actualNormalCoverSection_normalProjection,
    coverSection_norm, ← actualNormalCoordinate_norm_sq] at hs
  nlinarith [norm_nonneg z, norm_nonneg (actualNormalCoverSection nu z)]

/-- Compact physical coordinate sets have compact full cover preimages,
including the covering axis. This uses the actual map's continuity and
exact norm preservation, not a fictitious smooth map at the axis. -/
theorem actualNormalUniformizingCoordinates_preimage_isCompact (nu : ℕ)
    (C : Set (Model 4)) (hC : IsCompact C) :
    IsCompact (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' C) := by
  obtain ⟨R,hR⟩ := hC.exists_bound_of_continuousOn continuous_norm.continuousOn
  apply (isCompact_closedBall (0 : Model 4) R).of_isClosed_subset
    (hC.isClosed.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu))
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := hR (ASDGeometry.normalUniformizingCoordinates nu z) hz
  simpa only [Real.norm_eq_abs, abs_norm, actualNormalUniformizingCoordinates_norm] using h

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- Every SAME physical normal-chart point has an actual cover point of
the SAME radius. The whole tensor can be transported with this one lift. -/
theorem actualNormalChartPoint_has_coverPoint (nu : ℕ) (hnu : 0 < nu)
    (C : ASDGeometry.AdaptedNormalChart G) (y : Model 4)
    (hy : y ∈ C.chart.source) (hn : ¬ (y 2 = 0 ∧ y 3 = 0)) :
    ∃ z : ASDAdjoint.OffAxisSource (G := G) nu C,
      ASDAdjoint.coverPoint nu C z = ASDGeometry.normalChartPoint G C y hy hn ∧
      ‖z.val‖ = ‖y‖ := by
  let z := actualNormalCoverSection nu y
  have hc : ASDGeometry.normalUniformizingCoordinates nu z = y :=
    actualNormalCoverSection_covers nu hnu y
  have hsource : z ∈ ASDGeometry.uniformizingSource G nu C := by
    change ASDGeometry.normalUniformizingCoordinates nu z ∈ C.chart.source
    rwa [hc]
  have hoff : ASDGeometry.uniformizingMap G nu C z ∉ range (Completion.surfaceMap d) := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates nu z) ∉ _
    rw [hc]
    exact (ASDGeometry.normalChartPoint G C y hy hn).property
  refine ⟨⟨z,hsource,hoff⟩,?_,actualNormalCoverSection_norm nu y⟩
  apply Subtype.ext
  change C.chart (ASDGeometry.normalUniformizingCoordinates nu z) = C.chart y
  rw [hc]

#print axioms actualNormalUniformizingCoordinates_preimage_isCompact
#print axioms actualNormalChartPoint_has_coverPoint

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
