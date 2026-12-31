import KnotHolonomy.Dots.Development.ManifoldConnections.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinate realization of genuine tangent-dependent matrix forms

A tangent form here is literally a dependent family of continuous-linear maps
on the existing tangent spaces. There is no replacement manifold, connection
certificate, or curvature definition. Coordinate realization uses the actual
manifold derivative and an explicit canonical vector-space tangent conversion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The literal tangent-form type on an existing manifold. -/
abbrev TangentMatrixForm := (p : M) → TangentSpace I p →L[ℝ] Matrix2

/-- Realize an actual tangent form along a coordinate parametrization.
The source vector is converted to the genuine tangent space explicitly. -/
def coordinatePullback (B : TangentMatrixForm I (M := M)) (f : E → M) (p : E) :
    E →L[ℝ] Matrix2 :=
  (B (f p)).comp ((mfderiv 𝓘(ℝ, E) I f p).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap)

@[simp] theorem coordinatePullback_apply (B : TangentMatrixForm I (M := M))
    (f : E → M) (p u : E) :
    coordinatePullback I B f p u = B (f p)
      (mfderiv 𝓘(ℝ, E) I f p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)) := rfl

/-- Actual manifold chain rule gives the ordinary coordinate pullback law. -/
theorem coordinatePullback_comp (B : TangentMatrixForm I (M := M))
    (f : F → M) (φ : E → F) (p : E)
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    coordinatePullback I B (f ∘ φ) p = pullbackForm φ (coordinatePullback I B f) p := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [coordinatePullback_apply, pullbackForm_apply, Function.comp_apply]
  rw [mfderiv_comp p hf hφ.mdifferentiableAt, mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The coordinate form depends only on the actual germ of the parametrization.
The manifold derivative congruence uses Mathlib's explicit tangent-space cast. -/
theorem coordinatePullback_congr_of_eventuallyEq (B : TangentMatrixForm I (M := M))
    {f h : E → M} {p : E} (he : f =ᶠ[𝓝 p] h) :
    coordinatePullback I B f p = coordinatePullback I B h p := by
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I)
  have hv : f p = h p := he.eq_of_nhds
  have hc (v : TangentSpace I (h p)) :
      B (f p) (tangentSpaceCast I (h p) (f p) v) = B (h p) v := by
    rw [hv]
    rfl
  apply ContinuousLinearMap.ext
  intro u
  simp only [coordinatePullback_apply]
  rw [hd]
  exact hc _

/-- Genuine su(2) range of a tangent form is preserved in its coordinate realization. -/
theorem coordinatePullback_mem_su2 (B : TangentMatrixForm I (M := M)) (f : E → M)
    (p u : E) (hB : ∀ v : TangentSpace I (f p), B (f p) v ∈ su2) :
    coordinatePullback I B f p u ∈ su2 :=
  hB _

end KnotHolonomy.Dots.Development.ManifoldConnections
