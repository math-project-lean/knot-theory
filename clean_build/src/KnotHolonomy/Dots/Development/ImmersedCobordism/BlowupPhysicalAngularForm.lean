import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereFormIntegral
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalJacobian
import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalGaugeTransition

/-! # Actual angular covector on the nonzero physical fibers

The definition is on the unchanged tangent spaces and uses the physical sum
of the two complex norm squares. Its value at zero is not asserted smooth.
-/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupPhysicalRadiusSq (x : LocalBlowup) : ℝ :=
  Complex.normSq (localBlowdown x).1 + Complex.normSq (localBlowdown x).2

theorem blowupPhysicalRadiusSq_eq (x : LocalBlowup) :
    blowupPhysicalRadiusSq x = ‖realBlowdown x‖ ^ 2 :=
  (realBlowdown_norm_sq x).symm

def physicalAngularNumerator : (ℂ × ℂ) →L[ℝ] ((ℂ × ℂ) →L[ℝ] ℝ) :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
  (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) -
  (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem physicalAngularNumerator_apply (z h : ℂ × ℂ) :
    physicalAngularNumerator z h = (physicalHermitian z h).im := by
  change z.1.re * h.1.im - z.1.im * h.1.re + z.2.re * h.2.im - z.2.im * h.2.re = _
  simp [physicalHermitian, Complex.mul_im]
  ring

def physicalAngularCovector (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (1 / (2 * Real.pi * (Complex.normSq z.1 + Complex.normSq z.2))) • physicalAngularNumerator z

theorem physicalAngularCovector_apply (z h : ℂ × ℂ) :
    physicalAngularCovector z h =
      (physicalHermitian z h).im / (2 * Real.pi * (Complex.normSq z.1 + Complex.normSq z.2)) := by
  simp only [physicalAngularCovector, smul_apply, smul_eq_mul,
    physicalAngularNumerator_apply, div_eq_mul_inv, one_mul]
  ring

theorem physicalAngularCovector_smoothAt (z : ℂ × ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ physicalAngularCovector z := by
  have hd : Complex.normSq z.1 + Complex.normSq z.2 ≠ 0 := by
    intro hh
    have h0 := Complex.normSq_nonneg z.1
    have h1 := Complex.normSq_nonneg z.2
    apply hz
    exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith)) (Complex.normSq_eq_zero.mp (by linarith))
  exact (contDiffAt_const.div (contDiffAt_const.mul
    ((complex_normSq_smooth.comp contDiff_fst).contDiffAt.add
      (complex_normSq_smooth.comp contDiff_snd).contDiffAt))
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hd)).smul
          physicalAngularNumerator.contDiff.contDiffAt

def localBlowupAngularForm (x : LocalBlowup) : TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] ℝ :=
  (physicalAngularCovector (localBlowdown x)).comp (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown x)

def localBlowupChartTangent (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) (φ v) :=
  (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.toContinuousLinearMap

theorem localBlowdown_chart_derivative (φ : (ℂ × ℂ) → LocalBlowup) (v h : ℂ × ℂ)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown (φ v) (localBlowupChartTangent φ v h) =
      fderiv ℝ (localBlowdown ∘ φ) v h := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h))
    (mvfderiv_comp v ((localBlowdown_smooth (φ v)).mdifferentiableAt (by simp)) hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (localBlowdown ∘ φ) v) (e.toContinuousLinearMap (e.symm h)) =
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown (φ v))
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) (e.symm h)) at hc
  rw [hid] at hc
  exact hc.symm

def localBlowupAngularChart (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (localBlowupAngularForm (φ v)).comp (localBlowupChartTangent φ v)

theorem localBlowupAngularChart_north_actual (v h : ℂ × ℂ) :
    localBlowupAngularChart northBlowupFrom v h =
      physicalAngularCovector (northCanonicalBlowdown v)
        ((northCanonicalDifferential v).restrictScalars ℝ h) := by
  change physicalAngularCovector (localBlowdown (northBlowupFrom v))
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown (northBlowupFrom v)
      (localBlowupChartTangent northBlowupFrom v h)) = _
  rw [localBlowdown_chart_derivative _ _ _ ((northBlowupFrom_smooth v).mdifferentiableAt (by simp)),
    northCanonicalBlowdown_actual]
  have he : localBlowdown ∘ northBlowupFrom = northCanonicalBlowdown := funext northCanonicalBlowdown_actual
  rw [he, ((northCanonicalBlowdown_hasFDerivAt v).restrictScalars ℝ).fderiv]

theorem localBlowupAngularChart_south_actual (v h : ℂ × ℂ) :
    localBlowupAngularChart southBlowupFrom v h =
      physicalAngularCovector (southCanonicalBlowdown v)
        ((southCanonicalDifferential v).restrictScalars ℝ h) := by
  change physicalAngularCovector (localBlowdown (southBlowupFrom v))
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown (southBlowupFrom v)
      (localBlowupChartTangent southBlowupFrom v h)) = _
  rw [localBlowdown_chart_derivative _ _ _ ((southBlowupFrom_smooth v).mdifferentiableAt (by simp)),
    southCanonicalBlowdown_actual]
  have he : localBlowdown ∘ southBlowupFrom = southCanonicalBlowdown := funext southCanonicalBlowdown_actual
  rw [he, ((southCanonicalBlowdown_hasFDerivAt v).restrictScalars ℝ).fderiv]

end KnotHolonomy.Dots.Development.ImmersedCobordism
