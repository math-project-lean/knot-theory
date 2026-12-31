import KnotHolonomy.Dots.Development.SphereIntegration.TubeRoundMetric
import KnotHolonomy.Family.KnotTubularNeighborhood
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A genuine angular source trivialization of the actual tube derivative.
Longitudinal normalization divides by the proved nonzero actual knot speed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- The explicitly Euclidean product source for one longitudinal and two
normal coefficients. The existing manifold model norms are unchanged. -/
abbrev TubeEuclideanModel := WithLp 2 (ℝ × E2)

/-- Angular differentiation of the actual tube while holding the normal
coordinate fixed; the nonconstant actual normal frame is differentiated too. -/
def tubeAngularTangent (K : Representative) (x : Source) : E4 :=
  deriv (fun t : ℝ => ambientTube K (x.1 * Circle.exp t, x.2)) 0

theorem tubeAngularTangent_contMDiff (K : Representative) :
    ContMDiff sourceModel 𝓘(ℝ, E4) ∞ (tubeAngularTangent K) := by
  let F : Source → ℝ → E4 := fun x t => ambientTube K (x.1 * Circle.exp t, x.2)
  have hF : ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E4) ∞ (uncurry F) :=
    (ambientTube_contMDiff K).comp
      (((contMDiff_fst.comp contMDiff_fst).mul (contMDiff_circleExp.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_fst))
  intro x
  have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E4))
    (J := sourceModel) (m := ∞) (n := ∞) F (fun _ => (0 : ℝ))
    (hF (x, 0)) contMDiffAt_const (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, inCoordinates_tangent_bundle_core_model_space] at hd
  have he : (fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (F x) 0) =
      (fun x => fderiv ℝ (F x) 0) := by
    funext x
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he] at hd
  convert hd.clm_apply (contMDiffAt_const (c := (1 : ℝ))) using 1
  rfl

theorem tubeAngularTangent_eq_mvfderiv (K : Representative) (x : Source) :
    tubeAngularTangent K x =
      mvfderiv (𝓡 1) (fun s : Circle => ambientTube K (s, x.2)) x.1
        (DiagramReparametrization.angularDirection x.1) :=
  DiagramReparametrization.deriv_comp_angularCurve
    ((ambientTube_contMDiff K).comp (contMDiff_id.prodMk contMDiff_const)) x.1

@[simp] theorem tubeAngularTangent_zero (K : Representative) (s : Circle) :
    tubeAngularTangent K (s, 0) = angularTangent K s := by
  simp only [tubeAngularTangent, ambientTube_zero, KnotHolonomy.Family.KnotNormalFrame.angularTangent]

/-- The full actual derivative in a genuine angular source frame. -/
theorem ambientTube_mvfderiv_angular (K : Representative) (x : Source) (a : ℝ) (w : E2) :
    mvfderiv sourceModel (ambientTube K) x
      (a • DiagramReparametrization.angularDirection x.1, w) =
      a • tubeAngularTangent K x + tubeFiberDerivative K x.1 x.2 w := by
  change mfderiv sourceModel 𝓘(ℝ, E4) (ambientTube K) x _ = _
  rw [mfderiv_prod_eq_add_apply ((ambientTube_contMDiff K x).mdifferentiableAt (by simp)), map_smul]
  change a • mvfderiv (𝓡 1) (fun s : Circle => ambientTube K (s, x.2)) x.1
      (DiagramReparametrization.angularDirection x.1) +
    mvfderiv 𝓘(ℝ, E2) (fun v : E2 => ambientTube K (x.1, v)) x.2 w = _
  rw [← tubeAngularTangent_eq_mvfderiv K x, mvfderiv_eq_fderiv, ambientTube_fderiv_fiber]
  rfl

/-- Actual longitudinal speed; it is positive but is not assumed constant. -/
def tubeLongitudinalSpeed (K : Representative) (s : Circle) : ℝ := ‖angularTangent K s‖

theorem tubeLongitudinalSpeed_pos (K : Representative) (s : Circle) :
    0 < tubeLongitudinalSpeed K s := norm_pos_iff.mpr (angularTangent_ne_zero K s)

theorem tubeLongitudinalSpeed_continuous (K : Representative) :
    Continuous (tubeLongitudinalSpeed K) := (angularTangent_contMDiff K).continuous.norm

/-- The actual tube derivative with the longitudinal source coefficient
normalized by the actual zero-section knot speed. -/
def normalizedTubeDerivative (K : Representative) (x : Source) : TubeEuclideanModel →L[ℝ] E4 :=
  (WithLp.fstL 2 ℝ ℝ E2).smulRight
      ((tubeLongitudinalSpeed K x.1)⁻¹ • tubeAngularTangent K x) +
    (tubeFiberDerivative K x.1 x.2).comp (WithLp.sndL 2 ℝ ℝ E2)

@[simp] theorem normalizedTubeDerivative_apply (K : Representative) (x : Source)
    (u : TubeEuclideanModel) :
    normalizedTubeDerivative K x u =
      (u.fst / tubeLongitudinalSpeed K x.1) • tubeAngularTangent K x +
        tubeFiberDerivative K x.1 x.2 u.snd := by
  simp only [normalizedTubeDerivative, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, smul_smul, div_eq_mul_inv]

theorem normalizedTubeDerivative_eq_mvfderiv (K : Representative) (x : Source)
    (u : TubeEuclideanModel) :
    normalizedTubeDerivative K x u =
      mvfderiv sourceModel (ambientTube K) x
        ((u.fst / tubeLongitudinalSpeed K x.1) • DiagramReparametrization.angularDirection x.1,
          u.snd) := by
  rw [normalizedTubeDerivative_apply, ambientTube_mvfderiv_angular]

/-- The normalized actual zero-section derivative is isometric for the
explicit Euclidean source, as a consequence of the true speed formula. -/
theorem normalizedTubeDerivative_zero_norm (K : Representative) (s : Circle)
    (u : TubeEuclideanModel) : ‖normalizedTubeDerivative K (s, 0) u‖ = ‖u‖ := by
  have hs := (tubeLongitudinalSpeed_pos K s).ne'
  have h := ambientTube_zero_inner K s (u.fst / tubeLongitudinalSpeed K s)
    (u.fst / tubeLongitudinalSpeed K s) u.snd u.snd
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [normalizedTubeDerivative_eq_mvfderiv]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change tubeLongitudinalSpeed K s ^ 2 * (u.fst / tubeLongitudinalSpeed K s) *
    (u.fst / tubeLongitudinalSpeed K s) + ‖u.snd‖ ^ 2 = u.fst ^ 2 + ‖u.snd‖ ^ 2
  field_simp

end KnotHolonomy.Dots.Development.SphereIntegration
