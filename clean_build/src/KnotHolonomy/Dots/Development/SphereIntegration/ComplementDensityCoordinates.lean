import KnotHolonomy.Dots.Development.SphereIntegration.ComplementIntegral

/-! Exact nonnegative coordinate transport for measurable native densities.
All extensions are the existing genuine coordinate zero extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Metric Module Manifold
open scoped Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

theorem complementCoordinateExtension_measurable (K : Representative) (z₀ : Circle)
    (f : Complement K → ENNReal) (hf : Measurable f) :
    Measurable (complementCoordinateExtension K z₀ f) := by
  exact (MeasurableEmbedding.subtype_coe (complementCoordinateOpen K z₀).isOpen.measurableSet).measurable_extend
    (hf.comp (complementCoordinateDiffeomorph K z₀).symm.toHomeomorph.continuous.measurable) measurable_const

theorem complementCoordinateExtension_subtype (K : Representative) (z₀ : Circle)
    (f : Complement K → ENNReal) (x : complementCoordinateOpen K z₀) :
    complementCoordinateExtension K z₀ f x = f ((complementCoordinateDiffeomorph K z₀).symm x) :=
  Subtype.val_injective.extend_apply _ _ x

theorem complementCoordinates_parametrization (K : Representative) (z₀ : Circle)
    (x : complementCoordinateOpen K z₀) :
    complementCoordinates K z₀ ((complementCoordinateDiffeomorph K z₀).symm x) = x :=
  congrArg Subtype.val ((complementCoordinateDiffeomorph K z₀).apply_symm_apply x)

/-- Exact native nonnegative integral in the full real coordinate space. -/
theorem complementMeasure_lintegral_coordinates (K : Representative) (z₀ : Circle)
    (f : Complement K → ENNReal) (hf : Measurable f) :
    (∫⁻ p, f p ∂complementMeasure K) =
      ∫⁻ x : R3, ENNReal.ofReal (chartDensity x) * complementCoordinateExtension K z₀ f x := by
  have he := complementCoordinateExtension_measurable K z₀ f hf
  have h := (complementCoordinates_measurableEmbedding K z₀).lintegral_map
    (μ := complementMeasure K) (complementCoordinateExtension K z₀ f)
  simp only [complementCoordinateExtension_apply] at h
  rw [complementMeasure_map_coordinates, restrict_withDensity
    (complementCoordinateOpen K z₀).isOpen.measurableSet,
    lintegral_withDensity_eq_lintegral_mul _ chartDensity_continuous.measurable.ennreal_ofReal he] at h
  have hs : Function.support (fun x : R3 =>
      ENNReal.ofReal (chartDensity x) * complementCoordinateExtension K z₀ f x) ⊆
      (complementCoordinateOpen K z₀ : Set R3) := by
    intro x hx
    by_contra hn
    apply hx
    dsimp only
    rw [complementCoordinateExtension_zero K z₀ f hn, mul_zero]
  have hi := setLIntegral_eq_of_support_subset (μ := (volume : Measure R3)) hs
  exact h.symm.trans hi

/-- The genuine zero extension commutes with multiplication by a coordinate function. -/
theorem complementCoordinateExtension_mul_comp (K : Representative) (z₀ : Circle)
    (f : Complement K → ENNReal) (g : R3 → ENNReal) (x : R3) :
    complementCoordinateExtension K z₀ (fun p => f p * g (complementCoordinates K z₀ p)) x =
      complementCoordinateExtension K z₀ f x * g x := by
  by_cases hx : x ∈ complementCoordinateOpen K z₀
  · let q : complementCoordinateOpen K z₀ := ⟨x, hx⟩
    change complementCoordinateExtension K z₀ _ q = complementCoordinateExtension K z₀ f q * g q
    rw [complementCoordinateExtension_subtype, complementCoordinateExtension_subtype,
      complementCoordinates_parametrization]
  · rw [complementCoordinateExtension_zero K z₀ _ hx,
      complementCoordinateExtension_zero K z₀ f hx, zero_mul]

/-- Actual density pushforward, derived from the native round chart measure. -/
theorem complementMeasure_map_withDensity_coordinates (K : Representative) (z₀ : Circle)
    (f : Complement K → ENNReal) (hf : Measurable f) :
    Measure.map (complementCoordinates K z₀) ((complementMeasure K).withDensity f) =
      (volume : Measure R3).withDensity (fun x =>
        ENNReal.ofReal (chartDensity x) * complementCoordinateExtension K z₀ f x) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hcomp : Measurable (fun p => g (complementCoordinates K z₀ p)) :=
    hg.comp (complementCoordinates_measurableEmbedding K z₀).measurable
  have hprod : Measurable (fun p => f p * g (complementCoordinates K z₀ p)) := hf.mul hcomp
  rw [lintegral_map hg (complementCoordinates_measurableEmbedding K z₀).measurable,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun p => g (complementCoordinates K z₀ p)) hf hcomp]
  change (∫⁻ p, f p * g (complementCoordinates K z₀ p) ∂complementMeasure K) = _
  have hD : Measurable (fun x : R3 => ENNReal.ofReal (chartDensity x) *
      complementCoordinateExtension K z₀ f x) :=
    chartDensity_continuous.measurable.ennreal_ofReal.mul
      (complementCoordinateExtension_measurable K z₀ f hf)
  rw [complementMeasure_lintegral_coordinates K z₀ _ hprod,
    lintegral_withDensity_eq_lintegral_mul _ hD hg]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (chartDensity x) *
    complementCoordinateExtension K z₀ (fun p => f p * g (complementCoordinates K z₀ p)) x =
    (ENNReal.ofReal (chartDensity x) * complementCoordinateExtension K z₀ f x) * g x
  rw [complementCoordinateExtension_mul_comp]
  exact (mul_assoc _ _ _).symm

end KnotHolonomy.Dots.Development.SphereIntegration
