import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementCharts
import KnotHolonomy.Dots.Development.ManifoldConnections.TangentForms

/-!
# Actual tangent forms and chart compatibility on the fixed open complement

The input is a literal form on the existing tangent bundle of `Complement K`.
Its coordinate realization is proved to transform by actual pullback on actual
chart overlaps. Consequently the already existing coordinate curvature has
the correct overlap law. No new manifold instance or global curvature object
is introduced, and no bundle triviality is presumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

/-- The coordinate form of an actual tangent form in an actual complement chart. -/
def complementChartForm (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K) :
    ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2 :=
  coordinatePullback (𝓡 3) B (extChartAt (𝓡 3) a).symm

/-- The true inverse charts satisfy the correct germ identity on their actual overlap. -/
theorem complementChartInverse_transition_eventuallyEq (K : Representative) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source) :
    (extChartAt (𝓡 3) b).symm ∘ complementTransition K a b =ᶠ[𝓝 x]
      (extChartAt (𝓡 3) a).symm := by
  filter_upwards [complementTransition_source_mem_nhds K a b hx] with y hy
  exact (extChartAt (𝓡 3) b).left_inv
    ((complementTransition_source K a b y).mp hy).2

/-- Actual tangent forms have the literal pullback transformation law on genuine overlaps. -/
theorem complementChartForm_overlap (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source) :
    complementChartForm K B a x =
      pullbackForm (complementTransition K a b) (complementChartForm K B b) x := by
  have hs := (complementTransition_source K a b x).mp hx
  have ht : complementTransition K a b x ∈ (extChartAt (𝓡 3) b).target :=
    (extChartAt (𝓡 3) b).map_source hs.2
  have hInv := (complementChartInverse_contMDiffAt K b ht).mdifferentiableAt (by simp)
  have hφ := (complementTransition_contDiffAt K a b hx).differentiableAt (by simp)
  calc
    _ = coordinatePullback (𝓡 3) B
        ((extChartAt (𝓡 3) b).symm ∘ complementTransition K a b) x :=
      (coordinatePullback_congr_of_eventuallyEq (𝓡 3) B
        (complementChartInverse_transition_eventuallyEq K a b hx)).symm
    _ = _ := coordinatePullback_comp (𝓡 3) B _ _ x hInv hφ

/-- The overlap law holds as a germ, so arbitrary values outside the chart domain
cannot contaminate derivative or curvature comparisons. -/
theorem complementChartForm_overlap_eventuallyEq (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source) :
    complementChartForm K B a =ᶠ[𝓝 x]
      pullbackForm (complementTransition K a b) (complementChartForm K B b) := by
  filter_upwards [complementTransition_source_mem_nhds K a b hx] with y hy
  exact complementChartForm_overlap K B a b hy

/-- The existing actual coordinate curvature satisfies the correct chart overlap
law for a genuine tangent form on the actual complement. Regularity is local. -/
theorem matrixFormCurvature_complementChartForm_overlap (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source)
    (hB : DifferentiableAt ℝ (complementChartForm K B b) (complementTransition K a b x))
    (u w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K B a) x u w =
      matrixFormCurvature (complementChartForm K B b) (complementTransition K a b x)
        (fderiv ℝ (complementTransition K a b) x u)
        (fderiv ℝ (complementTransition K a b) x w) := by
  rw [matrixFormCurvature_congr_of_eventuallyEq
    (complementChartForm_overlap_eventuallyEq K B a b hx) u w]
  exact matrixFormCurvature_complementTransition K a b _ hx hB u w

/-- Actual su(2) tangent-form range survives realization in every actual chart. -/
theorem complementChartForm_mem_su2 (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K)
    (hB : ∀ p u, B p u ∈ su2) (x u : ComplementCoordinates) :
    complementChartForm K B a x u ∈ su2 :=
  coordinatePullback_mem_su2 (𝓡 3) B _ x u (hB _)

end KnotHolonomy.Dots.Development.ManifoldConnections
