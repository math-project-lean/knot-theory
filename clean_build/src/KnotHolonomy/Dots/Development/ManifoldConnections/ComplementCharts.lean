import KnotHolonomy.Dots.Development.ManifoldConnections.Pullback
import KnotHolonomy.Family.KnotComplement
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Actual chart transitions on the fixed open knot complement

The existing `Complement K` retains its inherited open-submanifold atlas.
All coordinate changes below are literal extended-chart transitions on that
manifold, with their actual overlap domains. Coordinate vectors use the actual
EuclideanSpace ℝ (Fin 3) norm, not the unrelated local-CS spatial sup norm.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold ChartedSpace

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

/-- The actual model coordinate space of the fixed sphere/complement atlas. -/
abbrev ComplementCoordinates := EuclideanSpace ℝ (Fin 3)

/-- The genuine coordinate transition from the chart at a to the chart at b. -/
def complementTransition (K : Representative) (a b : Complement K) :
    PartialEquiv ComplementCoordinates ComplementCoordinates :=
  (extChartAt (𝓡 3) a).symm.trans (extChartAt (𝓡 3) b)

@[simp] theorem complementTransition_apply (K : Representative) (a b : Complement K)
    (x : ComplementCoordinates) :
    complementTransition K a b x = extChartAt (𝓡 3) b ((extChartAt (𝓡 3) a).symm x) := rfl

/-- Membership names the actual overlap, not an assumed common global chart. -/
theorem complementTransition_source (K : Representative) (a b : Complement K)
    (x : ComplementCoordinates) :
    x ∈ (complementTransition K a b).source ↔
      x ∈ (extChartAt (𝓡 3) a).target ∧
        (extChartAt (𝓡 3) a).symm x ∈ (extChartAt (𝓡 3) b).source := Iff.rfl

/-- The actual overlap source is a neighborhood of every one of its points. -/
theorem complementTransition_source_mem_nhds (K : Representative) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source) :
    (complementTransition K a b).source ∈ 𝓝 x := by
  have h := (𝓡 3).extendCoordChange_source_mem_nhdsWithin
    (e := chartAt ComplementCoordinates a) (e' := chartAt ComplementCoordinates b) hx
  change (complementTransition K a b).source ∈ 𝓝[range (𝓡 3)] x at h
  simpa only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using h

/-- The domain on which the actual transition is used is genuinely open. -/
theorem complementTransition_source_isOpen (K : Representative) (a b : Complement K) :
    IsOpen (complementTransition K a b).source :=
  isOpen_iff_mem_nhds.mpr (fun _ hx => complementTransition_source_mem_nhds K a b hx)

/-- Genuine point-local smoothness, inherited from the existing complement atlas. -/
theorem complementTransition_contDiffAt (K : Representative) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source) :
    ContDiffAt ℝ ∞ (complementTransition K a b) x := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓡 3) (n := ∞) b a hx
  change ContDiffWithinAt ℝ ∞ (complementTransition K a b) (range (𝓡 3)) x at h
  simpa only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using h

/-- The actual inverse chart is smooth at every point of its genuine target. -/
theorem complementChartInverse_contMDiffAt (K : Representative) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target) :
    ContMDiffAt 𝓘(ℝ, ComplementCoordinates) (𝓡 3) ∞ (extChartAt (𝓡 3) a).symm x :=
  (contMDiffWithinAt_extChartAt_symm_target a hx).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hx)

/-- Exact naturality of the existing coordinate curvature under a genuine
chart transition of the actual open complement. -/
theorem matrixFormCurvature_complementTransition (K : Representative) (a b : Complement K)
    (A : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source)
    (hA : DifferentiableAt ℝ A (complementTransition K a b x))
    (u w : ComplementCoordinates) :
    matrixFormCurvature (pullbackForm (complementTransition K a b) A) x u w =
      matrixFormCurvature A (complementTransition K a b x)
        (fderiv ℝ (complementTransition K a b) x u)
        (fderiv ℝ (complementTransition K a b) x w) :=
  matrixFormCurvature_pullback _ A x u w hA
    ((complementTransition_contDiffAt K a b hx).of_le (by simp))

end KnotHolonomy.Dots.Development.ManifoldConnections
