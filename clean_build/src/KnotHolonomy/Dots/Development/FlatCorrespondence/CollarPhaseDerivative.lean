import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarPhaseDifference
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAngularPullback
import KnotHolonomy.Dots.Development.FlatCorrespondence.CircleAngularCovector

/-! Exact spatial phase derivatives and the actual circle covector retained
in the longitudinal remainder of a baseline-preserving collar normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Manifold
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- At every fixed parameter the explicit phase is a genuine smooth linear
function of the spatial coordinates, without any parameter regularity input. -/
theorem collarPhaseDifference_slice_contDiff {S : Type*} (t0 : S) (θ α : S → ℝ) (t : S) :
    ContDiff ℝ ∞ (fun w => collarPhaseDifference t0 θ α (w, t)) := by
  dsimp only [collarPhaseDifference]
  fun_prop

/-- The explicit phase is spatially linear; its ordinary derivative keeps
both real phase differences and the exact factor two pi. -/
theorem collarPhaseDifference_fderiv {S : Type*} (t0 : S) (θ α : S → ℝ)
    (t : S) (w u : CollarLogCoordinates) :
    fderiv ℝ (fun v => collarPhaseDifference t0 θ α (v, t)) w u =
      (α t - α t0) / (2 * Real.pi) * u.1 + (θ t - θ t0) / (2 * Real.pi) * u.2.2 := by
  let L : CollarLogCoordinates →L[ℝ] ℝ :=
    ((α t - α t0) / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      ((θ t - θ t0) / (2 * Real.pi)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  change fderiv ℝ L w u = _
  rw [L.fderiv]
  rfl

/-- The same formula uses the actual native tangent conversion. -/
theorem collarPhaseDifference_mvfderiv {S : Type*} (t0 : S) (θ α : S → ℝ)
    (t : S) (w u : CollarLogCoordinates) :
    mvfderiv 𝓘(ℝ, CollarLogCoordinates) (fun v => collarPhaseDifference t0 θ α (v, t)) w
      ((NormedSpace.fromTangentSpace w).symm u) =
      (α t - α t0) / (2 * Real.pi) * u.1 + (θ t - θ t0) / (2 * Real.pi) * u.2.2 := by
  rw [mvfderiv_eq_fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using collarPhaseDifference_fderiv t0 θ α t w u

/-- The positive original clock-circle covector pulls back to the first
log-polar coordinate through the genuine native covering derivative. -/
theorem collarClock_angular_cover (R : ℝ) (hR : 0 < R) (w u : CollarLogCoordinates) :
    circleNativeAngularForm (collarClock R (collarOpenCover R hR w))
      (mfderiv sourceModel (𝓡 1) (collarClock R) (collarOpenCover R hR w)
        (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w
          ((NormedSpace.fromTangentSpace w).symm u))) = u.1 := by
  have hd := mfderiv_comp w
    ((collarClock_contMDiff R _).mdifferentiableAt (by simp))
    ((collarOpenCover_contMDiff R hR w).mdifferentiableAt (by simp))
  have he : collarClock R ∘ collarOpenCover R hR =
      (fun v : CollarLogCoordinates => Circle.exp (v.1)) := rfl
  rw [he] at hd
  change circleNativeAngularForm (Circle.exp w.1)
    (((mfderiv sourceModel (𝓡 1) (collarClock R) (collarOpenCover R hR w)).comp
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w))
        ((NormedSpace.fromTangentSpace w).symm u)) = _
  rw [← hd]
  have hx := circleNativeAngularForm_linear_exp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) w
    ((NormedSpace.fromTangentSpace w).symm u)
  change circleNativeAngularForm (Circle.exp w.1)
    (mfderiv 𝓘(ℝ, CollarLogCoordinates) (𝓡 1) (fun v : CollarLogCoordinates => Circle.exp v.1) w
      ((NormedSpace.fromTangentSpace w).symm u)) =
      (NormedSpace.fromTangentSpace w ((NormedSpace.fromTangentSpace w).symm u)).1 at hx
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using! hx

/-- The existing actual normal angular form through the genuine open-source
inclusion pulls back to the positive normal-angle coordinate. -/
theorem collarSourceAngular_cover (R : ℝ) (hR : 0 < R) (w u : CollarLogCoordinates) :
    sourceAngularForm (collarOpenCover R hR w).val
      (mfderiv sourceModel sourceModel (fun x : collarSourceOpen R => x.val) (collarOpenCover R hR w)
        (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w
          ((NormedSpace.fromTangentSpace w).symm u))) = u.2.2 := by
  have hV : ContMDiff sourceModel sourceModel ∞ (fun x : collarSourceOpen R => x.val) :=
    contMDiff_subtype_val
  have hd := mfderiv_comp w ((hV _).mdifferentiableAt (by simp))
    ((collarOpenCover_contMDiff R hR w).mdifferentiableAt (by simp))
  have he : (fun x : collarSourceOpen R => x.val) ∘ collarOpenCover R hR = collarInnerPolar R := rfl
  rw [he] at hd
  change sourceAngularForm (collarInnerPolar R w)
    (((mfderiv sourceModel sourceModel (fun x : collarSourceOpen R => x.val) (collarOpenCover R hR w)).comp
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w))
        ((NormedSpace.fromTangentSpace w).symm u)) = _
  rw [← hd]
  exact sourceAngularForm_collarInnerPolar R w u

/-- The genuine scalar one-form downstairs corresponding to the derivative
of the real phase difference upstairs. -/
def collarPhaseDifferenceCovector (R : ℝ) {S : Type*} (t0 : S) (θ α : S → ℝ)
    (t : S) (x : collarSourceOpen R) : TangentSpace sourceModel x →L[ℝ] ℝ :=
  ((α t - α t0) / (2 * Real.pi)) •
    (circleNativeAngularForm (collarClock R x)).comp (mfderiv sourceModel (𝓡 1) (collarClock R) x) +
  ((θ t - θ t0) / (2 * Real.pi)) •
    (sourceAngularForm x.val).comp (mfderiv sourceModel sourceModel (fun y : collarSourceOpen R => y.val) x)

/-- Exact equality to the native derivative of the real phase difference
through the actual covering tangent map. -/
theorem collarPhaseDifferenceCovector_cover (R : ℝ) (hR : 0 < R) {S : Type*}
    (t0 : S) (θ α : S → ℝ) (t : S) (w u : CollarLogCoordinates) :
    collarPhaseDifferenceCovector R t0 θ α t (collarOpenCover R hR w)
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w
        ((NormedSpace.fromTangentSpace w).symm u)) =
      mvfderiv 𝓘(ℝ, CollarLogCoordinates) (fun v => collarPhaseDifference t0 θ α (v, t)) w
        ((NormedSpace.fromTangentSpace w).symm u) := by
  simp only [collarPhaseDifferenceCovector, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    collarClock_angular_cover, collarSourceAngular_cover, collarPhaseDifference_mvfderiv, smul_eq_mul]

end KnotHolonomy.Dots.Development.FlatCorrespondence
