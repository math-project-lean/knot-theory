import KnotHolonomy.Dots.Development.SingularAnalysis.AngularBochner

/-!
# Actual meridian-circle realization by the frozen Parseval isometry

The coefficient spaces are transported into the actual Haar L² circle,
without changing norms. Genuine C¹ functions are mapped into the graph and
the graph operator agrees with their literal negative covariant derivative.
The statements do not assert a complete distributional Sobolev characterization.
-/
noncomputable section
open MeasureTheory
open KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Analysis.TwistedCircleDomain
open KnotHolonomy.Analysis.SU2BoundaryAngular

namespace KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Inverse Fourier transform into the actual period-2π Haar L² circle. -/
def circleRealization : FourierL2 ≃ₗᵢ[ℂ] CircleL2 (2 * Real.pi) := fourierBasis.repr.symm

def circleRealizationCLM : FourierL2 →L[ℂ] CircleL2 (2 * Real.pi) :=
  circleRealization.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem norm_circleRealization (u : FourierL2) : ‖circleRealization u‖ = ‖u‖ :=
  circleRealization.norm_map u

@[simp] theorem norm_circleRealizationCLM (u : FourierL2) : ‖circleRealizationCLM u‖ = ‖u‖ :=
  circleRealization.norm_map u

/-- A genuine C¹ periodic lift determines a point of the frozen complete Fourier graph. -/
def circleC1Graph (f df : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s : AddCircle (2 * Real.pi)))
      (df (t : AddCircle (2 * Real.pi))) t) : FourierH1 :=
  ⟨(fourierBasis.repr (toCircleL2 (2 * Real.pi) f),
    fourierBasis.repr (toCircleL2 (2 * Real.pi) df)), by
      apply (mem_commonGraph_iff _).mpr
      intro n
      have h := fourierCoeff_normalizedTwistedDerivative (2 * Real.pi) 0 f df hderiv n
      simpa [fourierBasis_repr, fourierCoeff_toCircleL2, normalizedTwistedDerivative_two_pi] using h⟩

@[simp] theorem circleC1Graph_value (f df : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s : AddCircle (2 * Real.pi)))
      (df (t : AddCircle (2 * Real.pi))) t) :
    circleRealization (valueProjection (circleC1Graph f df hderiv)) =
      toCircleL2 (2 * Real.pi) f := fourierBasis.repr.symm_apply_apply _

@[simp] theorem circleC1Graph_derivative (f df : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s : AddCircle (2 * Real.pi)))
      (df (t : AddCircle (2 * Real.pi))) t) :
    circleRealization (derivativeProjection (circleC1Graph f df hderiv)) =
      toCircleL2 (2 * Real.pi) df := fourierBasis.repr.symm_apply_apply _

/-- The realized multiplier is exactly `df - 2iω f` on actual C¹ functions. -/
theorem circleC1Graph_boundary (ω : ℝ) (f df : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s : AddCircle (2 * Real.pi)))
      (df (t : AddCircle (2 * Real.pi))) t) :
    circleRealization (boundaryOperator ω (circleC1Graph f df hderiv)) =
      toCircleL2 (2 * Real.pi) (negativeScalarDerivative (2 * Real.pi) (2 * ω) f df) := by
  apply fourierBasis.repr.injective
  change fourierBasis.repr (fourierBasis.repr.symm _) = _
  rw [fourierBasis.repr.apply_symm_apply]
  apply lp.ext
  funext n
  rw [boundaryOperator_frequency]
  change twistedSymbol (-2 * ω) n * fourierBasis.repr (toCircleL2 (2 * Real.pi) f) n = _
  simp only [fourierBasis_repr, fourierCoeff_toCircleL2]
  have h := fourierCoeff_normalizedTwistedDerivative (2 * Real.pi) (-2 * ω) f df hderiv n
  rw [normalizedTwistedDerivative_two_pi] at h
  have heq : df + (Complex.I * ((-2 * ω : ℝ) : ℂ)) • f =
      negativeScalarDerivative (2 * Real.pi) (2 * ω) f df := by
    apply ContinuousMap.ext
    intro t
    change df t + Complex.I * ((-2 * ω : ℝ) : ℂ) * f t =
      df t - Complex.I * ((2 * ω : ℝ) : ℂ) * f t
    push_cast
    ring
  rw [heq] at h
  exact h.symm

/-- Explicit bridge to the existing su(2) off-diagonal matrix derivative norm.
The diagonal summand is not included in this estimate. -/
theorem circleC1Graph_boundary_matrix_norm (ω v : ℝ)
    (f df : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s : AddCircle (2 * Real.pi)))
      (df (t : AddCircle (2 * Real.pi))) t) :
    ‖boundaryOperator ω (circleC1Graph f df hderiv)‖ =
      KnotHolonomy.Analysis.SU2AngularConnection.upperRightL2Norm (2 * Real.pi)
        (boundaryMeridianCircleDerivative (2 * Real.pi) ω v
          (KnotHolonomy.Analysis.SU2AngularConnection.offdiagCircle (2 * Real.pi) f)
          (KnotHolonomy.Analysis.SU2AngularConnection.offdiagCircle (2 * Real.pi) df)) := by
  rw [← norm_circleRealization, circleC1Graph_boundary,
    boundaryMeridianCircleDerivative_offdiagCircle,
    KnotHolonomy.Analysis.SU2AngularConnection.upperRightL2Norm_offdiagCircle]

variable {B : Type*} [MeasurableSpace B] (μ : Measure B)

/-- The iterated actual circle L² realization; no product-measure identification is hidden. -/
def angularCircleRealization : AngularL2 μ →L[ℂ] Lp (CircleL2 (2 * Real.pi)) 2 μ :=
  circleRealizationCLM.compLpL 2 μ

/-- Parseval is preserved after integration against any base weights. -/
theorem norm_angularCircleRealization (u : AngularL2 μ) :
    ‖angularCircleRealization μ u‖ = ‖u‖ := by
  have hpoint : ∀ᵐ p ∂μ, ‖angularCircleRealization μ u p‖ = ‖u p‖ := by
    filter_upwards [circleRealizationCLM.coeFn_compLpL u] with p hp
    change angularCircleRealization μ u p = _ at hp
    rw [hp, norm_circleRealizationCLM]
  apply le_antisymm
  · exact Lp.norm_le_norm_of_ae_le (hpoint.mono fun _ h => h.le)
  · exact Lp.norm_le_norm_of_ae_le (hpoint.mono fun _ h => h.ge)

/-- The same uniform bound expressed using actual iterated meridian-circle L² output. -/
theorem angular_circle_coercive {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (u : AngularH1 μ) :
    boundaryGap a b * ‖u‖ ≤
      ‖angularCircleRealization μ (angularOperator μ ω u)‖ := by
  rw [norm_angularCircleRealization]
  exact angular_graph_coercive μ ha hb hω u

end KnotHolonomy.Dots.Development.SingularAnalysis
