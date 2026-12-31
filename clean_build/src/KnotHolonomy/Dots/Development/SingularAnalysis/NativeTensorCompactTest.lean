import KnotHolonomy.Dots.Development.SingularAnalysis.NativeTensorDescentRegularity
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoefficientSmoothField

/-! Constructed original native compact tests for full tensor/color equivariant
regular-source tests, with literal pullback and genuine support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm

/-- Every genuine smooth compact full-equivariant source test supported inside
a smaller tube descends to a genuine original native compact zero/one-form pair. -/
theorem exists_native_tensor_compact_test (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm) (hF : NativeTensorDeckEquivariant K n ell F)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    ∃ v : SmoothExtended K,
      HasCompactSupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)) ∧
      tsupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)) ⊆ complementTubeBall K R ∧
      ∀ x : nativeTubeSourceOpen K, ‖x.1.2‖ ≤ innerRadius K →
        regularCoverCoefficients K n ell (smoothNativeField K v) x = F x := by
  have hsi : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < innerRadius K} :=
    fun x hx => (hs hx).trans_le hR
  let d := nativeTensorDescent K n ell z₀ F
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ d :=
    nativeTensorDescent_contMDiff K hn ell z₀ F hF hsm hc hsi
  let v := nativeCoefficientSmoothField K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ d hd
  have hv : fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v) = d :=
    nativeCoefficientSmoothField_coordinates K (by exact_mod_cast hn) z₀ d hd
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv]
    exact nativeTensorDescent_hasCompactSupport K hn ell z₀ F hc
  · rw [hv]
    apply (nativeTensorDescent_tsupport K hn ell z₀ F hc).trans
    rintro p ⟨x,hx,rfl⟩
    exact nativeTubeCoveredParam_mem_ball K n
      (hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le) x (hs hx)
  · intro x hx
    rw [← regularCoverFiberMap_field K hn ell z₀ (smoothNativeField K v) x,hv]
    exact nativeTensorDescent_lifts K hn ell z₀ F hF x hx

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
