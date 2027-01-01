import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Manifold
open scoped ENNReal Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensityActual

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- On one actual off-axis sheet the pushforward of the true full-cover Gram density is
the restriction of the original normal-coordinate expression of S.measure.
No finite-cover normalization is part of this one-sheet equality. -/
theorem originalNormalCoordinateMeasure_oneSheet (hS : S.GeometryConditions)
    (p : Completion.Surface d) (l : OpenPartialHomeomorph (Model 4) (Model 4))
    (he : Set.EqOn l (ASDGeometry.normalUniformizingCoordinates nu) l.source)
    (hAway : ∀ z ∈ l.source, ASDGeometry.normalProjection z ≠ 0)
    (hTarget : l.target ⊆ (S.metricData.normalCharts p).chart.source) :
    Measure.map l (((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (originalFullCoverGramDensity S p z))).restrict l.source) =
        (originalNormalCoordinateMeasure S p).restrict l.target := by
  let U := ASDGeometry.normalUniformizingCoordinates nu
  let rho := originalFullCoverGramDensity S p
  let sigma := originalConeDensityExtension nu (S.metricData.surfaceMetrics p)
  have hderiv (z : Model 4) (hz : z ∈ l.source) :
      HasFDerivWithinAt l (fderiv ℝ U z) l.source z := by
    have h : DifferentiableAt ℝ U z :=
      (ASDGeometry.normalUniformizingCoordinates_contDiffAt nu (hAway z hz)).differentiableAt (by simp)
    exact h.hasFDerivAt.hasFDerivWithinAt.congr (fun _ hw => he hw) (he hz)
  have hjac (z : Model 4) (hz : z ∈ l.source) :
      rho z = |(fderiv ℝ U z).det| * sigma (l z) := by
    rw [he hz]
    exact originalFullCoverGramDensity_densityJacobian S hS p z (hAway z hz)
  have hmap := coordinateDensity_map_of_jacobian l.source l.open_source.measurableSet l
    (fun z => fderiv ℝ U z) hderiv l.injOn rho sigma
    (originalFullCoverGramDensity_continuous S hS p).aemeasurable.restrict
    (originalConeDensityExtension_continuous nu _).aemeasurable.restrict hjac
  rw [l.image_source_eq_target] at hmap
  rw [originalNormalCoordinateMeasure_eq_metricDensity S hS p,
    Measure.restrict_restrict_of_subset hTarget]
  exact hmap

end KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensityActual

#check KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity.originalFullCoverGramDensity
#check KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity.originalFullCoverGramDensity_continuous
#check KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity.originalFullCoverGramDensity_densityJacobian
#check KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensityActual.originalNormalCoordinateMeasure_oneSheet
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity.originalFullCoverGramDensity
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity.originalFullCoverGramDensity_continuous
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity.originalFullCoverGramDensity_densityJacobian
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensityActual.originalNormalCoordinateMeasure_oneSheet
