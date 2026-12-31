import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarPhaseDerivative
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarLongitudeVariation

/-! Point-local expansion of the proved phase-difference connection change.
Only points at which the original baseline is actually normalized are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

@[simp] theorem collarPhaseDifferenceCovector_initial (R : ℝ) {S : Type*}
    (t0 : S) (θ α : S → ℝ) (x : collarSourceOpen R) :
    collarPhaseDifferenceCovector R t0 θ α t0 x = 0 := by
  simp [collarPhaseDifferenceCovector]

/-- The longitudinal baseline is retained verbatim. The hypothesis is at
the actual point only, so a smaller known normalized collar is sufficient. -/
theorem collarPhaseDifferenceCovector_normalForm (R : ℝ) {S : Type*}
    (t0 : S) (θ α : S → ℝ)
    (β0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (ω0 : ℝ)
    (A0 : TangentMatrixForm sourceModel (M := collarSourceOpen R))
    (t : S) (x : collarSourceOpen R) (v : TangentSpace sourceModel x)
    (hA0 : A0 x v =
      (-ω0 * sourceAngularForm x.val
        (mfderiv sourceModel sourceModel (fun y : collarSourceOpen R => y.val) x v) +
        β0 (collarClock R x) (mfderiv sourceModel (𝓡 1) (collarClock R) x v)) • H) :
    A0 x v - collarPhaseDifferenceCovector R t0 θ α t x v • H =
      (-(ω0 + (θ t - θ t0) / (2 * Real.pi)) * sourceAngularForm x.val
        (mfderiv sourceModel sourceModel (fun y : collarSourceOpen R => y.val) x v) +
        collarUpdatedLongitude t0 α β0 t (collarClock R x)
          (mfderiv sourceModel (𝓡 1) (collarClock R) x v)) • H := by
  rw [hA0, ← sub_smul]
  congr 1
  simp only [collarPhaseDifferenceCovector, collarUpdatedLongitude_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

end KnotHolonomy.Dots.Development.FlatCorrespondence
