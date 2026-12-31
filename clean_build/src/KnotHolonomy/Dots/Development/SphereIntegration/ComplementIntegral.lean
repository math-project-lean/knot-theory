import KnotHolonomy.Dots.Development.SphereIntegration.ComplementMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.CompactExtension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact coordinate integration and integrability for the native measure on
the actual open complement, using the genuine zero extension. These are
positive-measure statements; oriented differential forms retain their separate
proved derivative-frame sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact integrability equivalence on the literal open coordinate domain. -/
theorem complementMeasure_integrable_iff_on_coordinates (K : Representative) (z₀ : Circle)
    (f : Complement K → V) :
    Integrable f (complementMeasure K) ↔
      IntegrableOn (fun x : R3 => chartDensity x • complementCoordinateExtension K z₀ f x)
        (complementCoordinateOpen K z₀) := by
  have he : complementCoordinateExtension K z₀ f ∘ complementCoordinates K z₀ = f :=
    funext (complementCoordinateExtension_apply K z₀ f)
  have h := (complementCoordinates_measurableEmbedding K z₀).integrable_map_iff
    (μ := complementMeasure K) (g := complementCoordinateExtension K z₀ f)
  rw [he, complementMeasure_map_coordinates, restrict_withDensity
    (complementCoordinateOpen K z₀).isOpen.measurableSet] at h
  rw [integrable_withDensity_iff_integrable_smul'
    chartDensity_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [IntegrableOn, ENNReal.toReal_ofReal (le_of_lt (chartDensity_pos _))] using h.symm

/-- The zero extension allows the same equivalence to be stated on all actual
Pi-coordinate R3, with no boundary integrability assumption. -/
theorem complementMeasure_integrable_iff_coordinates (K : Representative) (z₀ : Circle)
    (f : Complement K → V) :
    Integrable f (complementMeasure K) ↔
      Integrable (fun x : R3 => chartDensity x • complementCoordinateExtension K z₀ f x) := by
  rw [complementMeasure_integrable_iff_on_coordinates K z₀ f]
  apply integrableOn_iff_integrable_of_support_subset
  intro x hx
  by_contra hn
  apply hx
  dsimp only
  rw [complementCoordinateExtension_zero K z₀ f hn, smul_zero]

/-- Actual Bochner change of coordinates for the canonical complement measure.
As usual, the integral uses zero for nonintegrable functions; the exact
integrability equivalences above state when it is a genuine finite integral. -/
theorem complementMeasure_integral_coordinates [CompleteSpace V] (K : Representative) (z₀ : Circle)
    (f : Complement K → V) :
    (∫ p, f p ∂complementMeasure K) =
      ∫ x : R3, chartDensity x • complementCoordinateExtension K z₀ f x := by
  have he : complementCoordinateExtension K z₀ f ∘ complementCoordinates K z₀ = f :=
    funext (complementCoordinateExtension_apply K z₀ f)
  have h := (complementCoordinates_measurableEmbedding K z₀).integral_map
    (μ := complementMeasure K) (complementCoordinateExtension K z₀ f)
  change (∫ x, complementCoordinateExtension K z₀ f x
    ∂Measure.map (complementCoordinates K z₀) (complementMeasure K)) =
      ∫ p, (complementCoordinateExtension K z₀ f ∘ complementCoordinates K z₀) p
        ∂complementMeasure K at h
  rw [he, complementMeasure_map_coordinates,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      chartDensity_continuous.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
      (complementCoordinateOpen K z₀).isOpen.measurableSet] at h
  simp only [ENNReal.toReal_ofReal (le_of_lt (chartDensity_pos _))] at h
  rw [← h]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [complementCoordinateExtension_zero K z₀ f hx, smul_zero]

omit [NormedSpace ℝ V] in
/-- Genuine continuous compactly supported coefficient functions are integrable
in the actual complement measure. No assertion about a metric energy density
is made by this generic coefficient-function lemma. -/
theorem complementMeasure_integrable_of_continuous_compactSupport (K : Representative)
    {f : Complement K → V} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable f (complementMeasure K) :=
  hf.integrable_of_hasCompactSupport hs

/-- A non-totalized application interface: in a complete target, the given
actual integrability proves coordinate integrability together with the exact
change-of-variables equality. -/
theorem complementMeasure_integral_coordinates_of_integrable [CompleteSpace V]
    (K : Representative) (z₀ : Circle) (f : Complement K → V)
    (hf : Integrable f (complementMeasure K)) :
    Integrable (fun x : R3 => chartDensity x • complementCoordinateExtension K z₀ f x) ∧
      (∫ p, f p ∂complementMeasure K) =
        ∫ x : R3, chartDensity x • complementCoordinateExtension K z₀ f x :=
  ⟨(complementMeasure_integrable_iff_coordinates K z₀ f).mp hf,
    complementMeasure_integral_coordinates K z₀ f⟩

end KnotHolonomy.Dots.Development.SphereIntegration
