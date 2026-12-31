import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCompactTests

/-! Literal native reconstruction of a smooth physical coefficient field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry SU2HilbertTrace SU2OneForm

/-- General smooth coefficients are reconstructed through the actual native
cone coframe, using exactly the existing smooth zero/one-form carrier. -/
def nativeCoefficientSmoothField (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (f : Complement K → RealForm) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ f) : SmoothExtended K := by
  have hcomponent (j : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun p => f p j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hf
  exact (⟨fun p => f p 0, (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr (hcomponent 0)⟩,
    ⟨fun p => ∑ i : Fin 3, (patchedConeCoframe K nu z₀ p i).smulRight (f p i.succ), by
      apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
      change ContMDiff (𝓡 3).tangent 𝓘(ℝ,HilbertSU2) ∞
        (fun u : TangentBundle (𝓡 3) (Complement K) =>
          (∑ i : Fin 3, (patchedConeCoframe K nu z₀ u.proj i).smulRight (f u.proj i.succ)) u.2)
      simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
      apply contMDiff_finsetSum
      intro i _
      exact (patchedConeCoframe_contMDiff K hnu z₀ i).smul
        ((hcomponent i.succ).comp (contMDiff_proj (TangentSpace (𝓡 3))))⟩)

theorem nativeCoefficientSmoothField_reconstruct (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (f : Complement K → RealForm) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ f)
    (p : Complement K) : smoothNativeField K (nativeCoefficientSmoothField K hnu z₀ f hf) p =
      fiberReconstruct K nu z₀ p (f p) := rfl

/-- Exact physical coordinate inversion on every actual native point. -/
theorem nativeCoefficientSmoothField_coordinates (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (f : Complement K → RealForm) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ f) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeCoefficientSmoothField K hnu z₀ f hf)) = f := by
  funext p
  rw [fieldCoordinates,nativeCoefficientSmoothField_reconstruct,fiberCoordinates_reconstruct K hnu]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
