import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCoordinateL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine integrable Bochner and physical L2 pairing transport from the
unchanged native patched-cone measure to Lebesgue coordinates with its actual
sqrt(det g) density. Integrability is proved, not inferred from totalized values. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration

/-- The actual coordinate density as a real function, with its genuine zero
extension off the chart. -/
def nativeCoordinateDensityReal (K : Representative) (nu : ℝ) (z₀ : Circle)
    (x : R3) : ℝ := (patchedConeCoordinateVolumeDensity K nu z₀ x).toReal

theorem nativeCoordinateVolumeDensity_lt_top (K : Representative) (nu : ℝ)
    (z₀ : Circle) (x : R3) : patchedConeCoordinateVolumeDensity K nu z₀ x < ⊤ := by
  classical
  unfold patchedConeCoordinateVolumeDensity
  split_ifs <;> simp

theorem nativeCoordinateDensityReal_apply (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (p : Complement K) :
    nativeCoordinateDensityReal K nu z₀ (complementCoordinates K z₀ p) =
      nativeConeCoordinateDensity K nu z₀ p := by
  rw [nativeCoordinateDensityReal, nativeCoordinateDensity_apply,
    ENNReal.toReal_ofReal (nativeConeCoordinateDensity_pos K hnu z₀ p).le]

section Bochner
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact integrability equivalence for the genuine native-to-coordinate zero
extension, with the actual density factor. -/
theorem nativeCoordinateBochner_integrable_iff (K : Representative) (nu : ℝ)
    (z₀ : Circle) (f : Complement K → V) :
    Integrable f (patchedConeMeasure K nu) ↔
      Integrable (fun x : R3 => nativeCoordinateDensityReal K nu z₀ x •
        complementCoordinateExtension K z₀ f x) volume := by
  have hm := (nativeCoordinates_measurePreserving K nu z₀).integrable_comp_emb
    (complementCoordinates_measurableEmbedding K z₀)
    (g := complementCoordinateExtension K z₀ f)
  simp only [Function.comp_def, complementCoordinateExtension_apply] at hm
  rw [nativeCoordinateMeasure,
    integrable_withDensity_iff_integrable_smul'
      (patchedConeCoordinateVolumeDensity_measurable K nu z₀)
      (Eventually.of_forall (nativeCoordinateVolumeDensity_lt_top K nu z₀))] at hm
  exact hm

/-- Actual integrability and exact equality of both Bochner expressions. -/
theorem nativeCoordinateBochner_of_integrable [CompleteSpace V]
    (K : Representative) (nu : ℝ) (z₀ : Circle) (f : Complement K → V)
    (hf : Integrable f (patchedConeMeasure K nu)) :
    Integrable (fun x : R3 => nativeCoordinateDensityReal K nu z₀ x •
      complementCoordinateExtension K z₀ f x) volume ∧
    (∫ p, f p ∂patchedConeMeasure K nu) = ∫ x : R3,
      nativeCoordinateDensityReal K nu z₀ x • complementCoordinateExtension K z₀ f x := by
  refine ⟨(nativeCoordinateBochner_integrable_iff K nu z₀ f).mp hf, ?_⟩
  have h := (nativeCoordinates_measurePreserving K nu z₀).integral_comp
    (complementCoordinates_measurableEmbedding K z₀) (complementCoordinateExtension K z₀ f)
  simp only [complementCoordinateExtension_apply] at h
  rw [nativeCoordinateMeasure, integral_withDensity_eq_integral_toReal_smul
    (patchedConeCoordinateVolumeDensity_measurable K nu z₀)
    (Eventually.of_forall (nativeCoordinateVolumeDensity_lt_top K nu z₀))] at h
  exact h

/-- The same exact integrable change of variables in the genuine Euclidean
Spatial carrier, through the proved Lebesgue-preserving linear equivalence. -/
theorem nativeSpatialBochner_of_integrable [CompleteSpace V]
    (K : Representative) (nu : ℝ) (z₀ : Circle) (f : Complement K → V)
    (hf : Integrable f (patchedConeMeasure K nu)) :
    Integrable (fun x : Spatial => nativeCoordinateDensityReal K nu z₀
      (nativeSpatialToCoordinate x) • complementCoordinateExtension K z₀ f
        (nativeSpatialToCoordinate x)) volume ∧
    (∫ p, f p ∂patchedConeMeasure K nu) = ∫ x : Spatial,
      nativeCoordinateDensityReal K nu z₀ (nativeSpatialToCoordinate x) •
        complementCoordinateExtension K z₀ f (nativeSpatialToCoordinate x) := by
  obtain ⟨hi, he⟩ := nativeCoordinateBochner_of_integrable K nu z₀ f hf
  refine ⟨nativeSpatialToCoordinate_measurePreserving.integrable_comp_of_integrable hi, ?_⟩
  exact he.trans (nativeSpatialToCoordinate_measurePreserving.integral_comp
    nativeSpatialToCoordinate.toHomeomorph.isClosedEmbedding.measurableEmbedding _).symm

end Bochner

/-- Genuine zero extension respects the actual physical fiber pairing. -/
theorem nativeCoordinateExtension_inner (K : Representative) (z₀ : Circle)
    (f g : Complement K → RealForm) (x : R3) :
    complementCoordinateExtension K z₀ (fun p => ⟪f p,g p⟫_ℝ) x =
      ⟪complementCoordinateExtension K z₀ f x,
        complementCoordinateExtension K z₀ g x⟫_ℝ := by
  by_cases hx : x ∈ complementCoordinateOpen K z₀
  · let p := (complementCoordinateDiffeomorph K z₀).symm ⟨x,hx⟩
    have hp : complementCoordinates K z₀ p = x :=
      complementCoordinates_parametrization K z₀ ⟨x,hx⟩
    rw [← hp]
    simp only [complementCoordinateExtension_apply]
  · simp only [complementCoordinateExtension_zero K z₀ _ hx, inner_zero_left]

/-- Literal original H inner product in actual density-weighted coordinates,
including the genuine integrability of the displayed scalar expression. -/
theorem nativeCoordinateL2_pairing (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u v : H K nu) :
    Integrable (fun x : R3 => nativeCoordinateDensityReal K nu z₀ x *
      ⟪complementCoordinateExtension K z₀ u x, complementCoordinateExtension K z₀ v x⟫_ℝ) volume ∧
    ⟪u,v⟫_ℝ = ∫ x : R3, nativeCoordinateDensityReal K nu z₀ x *
      ⟪complementCoordinateExtension K z₀ u x, complementCoordinateExtension K z₀ v x⟫_ℝ := by
  have h := nativeCoordinateBochner_of_integrable K nu z₀ (fun p => ⟪u p,v p⟫_ℝ)
    (L2.integrable_inner (𝕜 := ℝ) u v)
  simpa only [L2.inner_def, nativeCoordinateExtension_inner, smul_eq_mul] using h

/-- Exact physical pairing in the Euclidean Spatial variable, retaining the
derived native density and the unchanged original H norm. -/
theorem nativeSpatialL2_pairing (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u v : H K nu) :
    Integrable (fun x : Spatial => nativeCoordinateDensityReal K nu z₀ (nativeSpatialToCoordinate x) *
      ⟪complementCoordinateExtension K z₀ u (nativeSpatialToCoordinate x),
        complementCoordinateExtension K z₀ v (nativeSpatialToCoordinate x)⟫_ℝ) volume ∧
    ⟪u,v⟫_ℝ = ∫ x : Spatial, nativeCoordinateDensityReal K nu z₀ (nativeSpatialToCoordinate x) *
      ⟪complementCoordinateExtension K z₀ u (nativeSpatialToCoordinate x),
        complementCoordinateExtension K z₀ v (nativeSpatialToCoordinate x)⟫_ℝ := by
  have h := nativeSpatialBochner_of_integrable K nu z₀ (fun p => ⟪u p,v p⟫_ℝ)
    (L2.integrable_inner (𝕜 := ℝ) u v)
  simpa only [L2.inner_def, nativeCoordinateExtension_inner, smul_eq_mul] using h

end KnotHolonomy.Dots.Development.FixedConeBridge
