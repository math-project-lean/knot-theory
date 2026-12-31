import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarRelativeGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarPhaseDerivative
import KnotHolonomy.Dots.Development.FlatCorrespondence.GaugePullbackNaturality

/-! The descended full-SU2 comparison gauge satisfies the actual native
connection identity, proved through the genuine surjective cover derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {S : Type*} [TopologicalSpace S] (t0 : S) (θ α : S → ℝ)
  (U : CollarLogCoordinates × S → SU2)

omit [TopologicalSpace S] in
/-- The genuine parallel-frame equations give the native gauge identity on
the full log-polar cover with the explicit spatial phase derivative. -/
theorem collarRelativeCoverGauge_transform
    (A : S → TangentMatrixForm 𝓘(ℝ, CollarLogCoordinates) (M := CollarLogCoordinates))
    (hD : ∀ t w, MDifferentiableAt 𝓘(ℝ, CollarLogCoordinates) 𝓘(ℝ, Matrix2)
      (fun v => (U (v, t) : Matrix2)) w)
    (hP : ∀ t w v, mvfderiv 𝓘(ℝ, CollarLogCoordinates) (fun y => (U (y, t) : Matrix2)) w v =
      -(A t w v * (U (w, t) : Matrix2)))
    (hH : ∀ w, (U (w, t0) : Matrix2) * H = H * (U (w, t0) : Matrix2))
    (t : S) (w : CollarLogCoordinates) (v : TangentSpace 𝓘(ℝ, CollarLogCoordinates) w) :
    manifoldGaugeTransform 𝓘(ℝ, CollarLogCoordinates) (A t)
      (fun y => collarRelativeCoverGauge t0 θ α U (y, t)) w v =
      A t0 w v - mvfderiv 𝓘(ℝ, CollarLogCoordinates)
        (fun y => collarPhaseDifference t0 θ α (y, t)) w v • H := by
  exact phaseComparisonGauge_transform (A t0) (A t)
    (fun y => U (y, t0)) (fun y => U (y, t))
    (fun y => collarPhaseDifference t0 θ α (y, t)) (hD t0 w) (hD t w)
    (((collarPhaseDifference_slice_contDiff t0 θ α t).contMDiff w).mdifferentiableAt (by simp))
    (hH w) (hP t0 w) (hP t w) v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H') [ChartedSpace H' S]

/-- The native source identity uses the actual tangent pullbacks and derived
smooth gauge. The source family need not already have a prescribed normal form. -/
theorem collarRelativeGauge_transform (R : ℝ) (hR : 0 < R)
    (A : S → TangentMatrixForm sourceModel (M := collarSourceOpen R))
    (hL : ∀ w t, U (w + (2 * Real.pi, (0, 0)), t) = U (w, t) * Family.SU2Characters.meridian (α t))
    (hM : ∀ w t, U (w + (0, (0, 2 * Real.pi)), t) = U (w, t) * Family.SU2Characters.meridian (θ t))
    (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α)
    (hU : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (U z : Matrix2)))
    (hP : ∀ t w v, mvfderiv 𝓘(ℝ, CollarLogCoordinates) (fun y => (U (y, t) : Matrix2)) w v =
      -(manifoldPullback 𝓘(ℝ, CollarLogCoordinates) sourceModel (A t)
        (collarOpenCover R hR) w v * (U (w, t) : Matrix2)))
    (hH : ∀ w, (U (w, t0) : Matrix2) * H = H * (U (w, t0) : Matrix2))
    (t : S) (x : collarSourceOpen R) (v : TangentSpace sourceModel x) :
    manifoldGaugeTransform sourceModel (A t)
      (fun y => collarRelativeGauge t0 θ α U R (y, t)) x v =
      A t0 x v - collarPhaseDifferenceCovector R t0 θ α t x v • H := by
  have hG := collarRelativeGauge_contMDiff t0 θ α U hL hM J R hR hθ hα hU
  have hD : ∀ t w, MDifferentiableAt 𝓘(ℝ, CollarLogCoordinates) 𝓘(ℝ, Matrix2)
      (fun y => (U (y, t) : Matrix2)) w := by
    intro t w
    exact ((hU.comp (contMDiff_id.prodMk contMDiff_const)) w).mdifferentiableAt (by simp)
  have he : (fun y => collarRelativeGauge t0 θ α U R (y, t)) ∘ collarOpenCover R hR =
      (fun w => collarRelativeCoverGauge t0 θ α U (w, t)) :=
    funext (fun w => collarRelativeGauge_cover t0 θ α U hL hM R hR w t)
  obtain ⟨w, rfl⟩ := collarOpenCover_surjective R hR x
  obtain ⟨u, rfl⟩ := collarOpenCover_mfderiv_surjective R hR w v
  have hu : (NormedSpace.fromTangentSpace w).symm (NormedSpace.fromTangentSpace w u) = u :=
    ContinuousLinearEquiv.symm_apply_apply _ u
  rw [← hu]
  change manifoldPullback 𝓘(ℝ, CollarLogCoordinates) sourceModel
    (manifoldGaugeTransform sourceModel (A t) (fun y => collarRelativeGauge t0 θ α U R (y, t)))
      (collarOpenCover R hR) w ((NormedSpace.fromTangentSpace w).symm (NormedSpace.fromTangentSpace w u)) = _
  have hg : MDifferentiableAt sourceModel 𝓘(ℝ, Matrix2)
      (fun y => (collarRelativeGauge t0 θ α U R (y, t) : Matrix2)) (collarOpenCover R hR w) :=
    ((hG.comp (f := fun y : collarSourceOpen R => (y, t))
      (contMDiff_id.prodMk contMDiff_const)) _).mdifferentiableAt (by simp)
  rw [manifoldGaugeTransform_pullback 𝓘(ℝ, CollarLogCoordinates) sourceModel (A t)
    (fun y => collarRelativeGauge t0 θ α U R (y, t)) (collarOpenCover R hR) hg
    (((collarOpenCover_contMDiff R hR) w).mdifferentiableAt (by simp)), he]
  rw [collarRelativeCoverGauge_transform t0 θ α U _ hD hP hH]
  rw [collarPhaseDifferenceCovector_cover]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
