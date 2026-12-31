import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Actual compact scalar tests reconstructed through the genuine native cone
coframe. These tests will separate the unchanged physical fixed-H carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry SU2HilbertTrace SU2OneForm

/-- Real compact-test coefficients turned into actual native smooth 0+1 forms. -/
def scalarTestField (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (g : Complement K → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (v : RealForm) : SmoothExtended K :=
  (⟨fun p => g p • v 0, (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (hg.smul contMDiff_const)⟩,
    ⟨fun p => ∑ i : Fin 3, (patchedConeCoframe K nu z₀ p i).smulRight (g p • v i.succ), by
      apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
      change ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
        (fun u : TangentBundle (𝓡 3) (Complement K) =>
          (∑ i : Fin 3, (patchedConeCoframe K nu z₀ u.proj i).smulRight (g u.proj • v i.succ)) u.2)
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      apply contMDiff_finsetSum
      intro i _
      exact (patchedConeCoframe_contMDiff K hnu z₀ i).smul
        ((hg.comp (contMDiff_proj (TangentSpace (𝓡 3)))).smul contMDiff_const)⟩)

/-- Exact inverse-fiber identification, without changing any norm or tangent carrier. -/
theorem scalarTestField_reconstruct (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (g : Complement K → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (v : RealForm) (p : Complement K) :
    smoothNativeField K (scalarTestField K hnu z₀ g hg v) p = fiberReconstruct K nu z₀ p (g p • v) := rfl

theorem scalarTestField_coordinates (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (g : Complement K → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (v : RealForm) :
    fieldCoordinates K nu z₀ (smoothNativeField K (scalarTestField K hnu z₀ g hg v)) = fun p => g p • v := by
  funext p
  rw [fieldCoordinates, scalarTestField_reconstruct, fiberCoordinates_reconstruct K hnu]

/-- Compact test support is retained in the exact physical coefficient representation. -/
theorem scalarTestField_compact (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (g : Complement K → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hs : HasCompactSupport g) (v : RealForm) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (scalarTestField K hnu z₀ g hg v))) := by
  rw [scalarTestField_coordinates K hnu]
  apply hs.mono
  intro p hp
  by_contra hn
  exact hp (by simp [notMem_support.mp hn])

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
