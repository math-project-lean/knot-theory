import KnotHolonomy.Dots.Development.SphereIntegration.TubeCartesianParameter
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.RadialCoordinates
import KnotHolonomy.Family.KnotTubularNeighborhood

/-! The literal radius-first cone over the actual angular-Cartesian tube.
This is the four-dimensional map used for native sphere-measure change of variables. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood

/-- The literal final two Cartesian coordinates, converted explicitly to Euclidean E2. -/
def tubeNormalCoordinates : R4 →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj i.succ.succ))

@[simp] theorem tubeNormalCoordinates_apply (y : R4) (i : Fin 2) :
    tubeNormalCoordinates y i = y i.succ.succ := rfl

/-- The angular real coordinate and the actual Euclidean normal coordinate. -/
def tubeSourceCoordinates : R4 →L[ℝ] ℝ × E2 :=
  (ContinuousLinearMap.proj 1).prod tubeNormalCoordinates

@[simp] theorem tubeSourceCoordinates_apply (y : R4) :
    tubeSourceCoordinates y = (y 1, tubeNormalCoordinates y) := rfl

/-- Actual radial cone over the unchanged normalized tube map. -/
def tubeCone (K : Representative) (y : R4) : E4 :=
  radialPart y • tubeRealParameter K (tubeSourceCoordinates y)

def tubeConeDerivative (K : Representative) (y : R4) : R4 →L[ℝ] E4 :=
  radialPart y • ((fderiv ℝ (tubeRealParameter K) (tubeSourceCoordinates y)).comp tubeSourceCoordinates) +
    radialPart.smulRight (tubeRealParameter K (tubeSourceCoordinates y))

theorem tubeCone_hasFDerivAt (K : Representative) (y : R4) :
    HasFDerivAt (tubeCone K) (tubeConeDerivative K y) y :=
  radialPart.hasFDerivAt.smul
    (((tubeRealParameter_contDiff K).differentiable (by simp) (tubeSourceCoordinates y)).hasFDerivAt.comp y
      tubeSourceCoordinates.hasFDerivAt)

theorem tubeCone_contDiff (K : Representative) : ContDiff ℝ ∞ (tubeCone K) :=
  radialPart.contDiff.smul ((tubeRealParameter_contDiff K).comp tubeSourceCoordinates.contDiff)

theorem tubeConeDerivative_apply (K : Representative) (y u : R4) :
    tubeConeDerivative K y u =
      y 0 • (u 1 • tubeAngularTangent K (Circle.exp (y 1), tubeNormalCoordinates y) +
        tubeFiberDerivative K (Circle.exp (y 1)) (tubeNormalCoordinates y) (tubeNormalCoordinates u)) +
      u 0 • ambientTube K (Circle.exp (y 1), tubeNormalCoordinates y) := by
  simp only [tubeConeDerivative, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, radialPart_apply, tubeSourceCoordinates_apply,
    tubeRealParameter_fderiv_apply, tubeRealParameter]

theorem tubeCone_norm (K : Representative) (y : R4) : ‖tubeCone K y‖ = |y 0| := by
  rw [tubeCone, norm_smul]
  change ‖y 0‖ * ‖ambientTube K (Circle.exp (y 1), tubeNormalCoordinates y)‖ = _
  rw [ambientTube_norm, mul_one, Real.norm_eq_abs]

theorem radialDirection_tubeCone (K : Representative) (y : R4) (hy : 0 < y 0) :
    radialDirection (tubeCone K y) = tubeMap K (Circle.exp (y 1), tubeNormalCoordinates y) := by
  change radialDirection (y 0 • (tubeMap K (Circle.exp (y 1), tubeNormalCoordinates y) : E4)) = _
  exact radialDirection_pos_smul (y 0) hy _

/-- Radius in (0,1), one complete injective angular fundamental interval, and
an actual normal disk. The interval is half-open deliberately. -/
def tubeConeSlab (R : ℝ) : Set R4 :=
  {y | y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖tubeNormalCoordinates y‖ < R}

theorem tubeConeSlab_measurableSet (R : ℝ) : MeasurableSet (tubeConeSlab R) := by
  unfold tubeConeSlab
  exact ((ContinuousLinearMap.proj 0 : R4 →L[ℝ] ℝ).continuous.measurable measurableSet_Ioo).inter
    (((ContinuousLinearMap.proj 1 : R4 →L[ℝ] ℝ).continuous.measurable measurableSet_Ioc).inter
      (isOpen_lt tubeNormalCoordinates.continuous.norm continuous_const).measurableSet)

/-- Actual injectivity uses positive radial normalization, the proved tube
inverse, and the genuine injective full-period Circle exponential interval. -/
theorem tubeCone_injOn_slab (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K) :
    InjOn (tubeCone K) (tubeConeSlab R) := by
  intro x hx y hy he
  change x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖tubeNormalCoordinates x‖ < R at hx
  change y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖tubeNormalCoordinates y‖ < R at hy
  have hr : x 0 = y 0 := by
    have h := congrArg norm he
    simpa only [tubeCone_norm, abs_of_pos hx.1.1, abs_of_pos hy.1.1] using h
  have ht := congrArg radialDirection he
  rw [radialDirection_tubeCone K x hx.1.1, radialDirection_tubeCone K y hy.1.1] at ht
  have hxmem : (Circle.exp (x 1), tubeNormalCoordinates x) ∈ (tubeDomainOpen K : Set Source) :=
    lt_of_lt_of_le hx.2.2 hR
  have hymem : (Circle.exp (y 1), tubeNormalCoordinates y) ∈ (tubeDomainOpen K : Set Source) :=
    lt_of_lt_of_le hy.2.2 hR
  have hs : (Circle.exp (x 1), tubeNormalCoordinates x) =
      (Circle.exp (y 1), tubeNormalCoordinates y) := tubeMap_injOn K hxmem hymem ht
  have ha : x 1 = y 1 :=
    Circle.exp_injOn_Ioc (by linarith : Real.pi - -Real.pi ≤ 2 * Real.pi)
      hx.2.1 hy.2.1 (congrArg Prod.fst hs)
  have hn := congrArg Prod.snd hs
  ext i
  fin_cases i
  · exact hr
  · exact ha
  · exact congrArg (fun v : E2 => v 0) hn
  · exact congrArg (fun v : E2 => v 1) hn

end KnotHolonomy.Dots.Development.SphereIntegration
