import KnotHolonomy.Dots.Development.ReferenceConnection.NearCurvature
import KnotHolonomy.Dots.Development.ReferenceConnection.ChartCurvature
import KnotHolonomy.Dots.Development.ReferenceConnection.AnnularGeometry

/-!
# Compact annular support of the actual reference curvature

This is a specialization of the single chart-independent curvature tensor,
not a second curvature definition. The curvature vanishes near the knot by a
proved local logarithmic potential and off the cutoff tube by its zero germ.
Its closed base support is compact in the actual open complement. No norm,
metric, volume measure, or energy-integrability conclusion is inferred.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- The actual reference specialization of the one derived global curvature tensor. -/
abbrev referenceCurvature (K : Representative) (omega : ℝ) :=
  complementCurvature K (referenceConnection K omega)

/-- Any genuine chart computes this same reference tensor. -/
theorem referenceCurvature_in_chart (K : Representative) (omega : ℝ)
    (a p : Complement K) (ha : p ∈ (extChartAt (𝓡 3) a).source)
    (u w : TangentSpace (𝓡 3) p) :
    referenceCurvature K omega p u w =
      matrixFormCurvature (complementChartForm K (referenceConnection K omega) a)
        (extChartAt (𝓡 3) a p) (chartVelocity K a p u) (chartVelocity K a p w) :=
  complementCurvature_in_chart K _ (referenceConnection_contMDiff K omega) a p ha u w

/-- Actual zero curvature off the smaller closed cutoff region. -/
theorem referenceCurvature_zero_outside (K : Representative) (omega : ℝ)
    {p : Complement K} (hp : p ∉ cutoffRegion K) : referenceCurvature K omega p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  exact referenceCenteredChart_curvature_zero_outside K omega p hp _ _

/-- Actual zero curvature in the strict inner normal region, by the local exact germ. -/
theorem referenceCurvature_zero_near (K : Representative) (omega : ℝ)
    {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) : referenceCurvature K omega p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  apply referenceChart_curvature_zero_near K omega p (mem_extChartAt_target p) _ _ _ _
  · simpa only [extChartAt_to_inv] using hp
  · simpa only [extChartAt_to_inv] using hr

/-- Base support is a set in the actual manifold; no tangent fibers are silently identified. -/
def referenceCurvatureSupport (K : Representative) (omega : ℝ) : Set (Complement K) :=
  {p | referenceCurvature K omega p ≠ 0}

/-- Every nonzero curvature fiber belongs to the actual positive-radius closed annulus. -/
theorem referenceCurvatureSupport_subset_annulus (K : Representative) (omega : ℝ) :
    referenceCurvatureSupport K omega ⊆ referenceAnnulus K := by
  intro p hp
  have hc : p ∈ cutoffRegion K := by
    by_contra hc
    exact hp (referenceCurvature_zero_outside K omega hc)
  have ht := cutoffRegion_subset_puncturedTube K hc
  have hinner : innerRadius K ≤ ‖(tubeInverse K p).2‖ := by
    by_contra h
    exact hp (referenceCurvature_zero_near K omega ht (lt_of_not_ge h))
  obtain ⟨q, hq, he⟩ := hc
  have hqi : tubeInverse K p = q := by
    change (tubularHomeomorph K).symm (p : S3) = q
    rw [← he]
    exact (tubularHomeomorph K).left_inv (lt_of_le_of_lt hq (outerRadius_lt_tubeRadius K))
  apply (mem_referenceAnnulus_iff K p).mpr
  exact ⟨q, by simpa only [hqi] using hinner, hq, he⟩

/-- The closed base support, not the one-form support, lies in that compact annulus. -/
theorem referenceCurvature_closedSupport_subset_annulus (K : Representative) (omega : ℝ) :
    closure (referenceCurvatureSupport K omega) ⊆ referenceAnnulus K :=
  closure_minimal (referenceCurvatureSupport_subset_annulus K omega) (referenceAnnulus_isClosed K)

/-- Genuine compactness of the curvature's closed base support in the open complement. -/
theorem referenceCurvature_closedSupport_isCompact (K : Representative) (omega : ℝ) :
    IsCompact (closure (referenceCurvatureSupport K omega)) :=
  (referenceAnnulus_isCompact K).of_isClosed_subset isClosed_closure
    (referenceCurvature_closedSupport_subset_annulus K omega)

end KnotHolonomy.Dots.Development.ReferenceConnection
