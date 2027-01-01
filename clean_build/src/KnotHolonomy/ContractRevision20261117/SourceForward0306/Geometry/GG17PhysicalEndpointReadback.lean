import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG17
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z ∈ actualStrictTail S p)

def originalNormalizedStart
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hy : y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y) :=
  ((S.atlas.charts p).fiberIsometry y).symm
    (GG17FrameInput.actualFrame S hS hAb p z hz y.val hy a)

def originalNormalizedReadback
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hy : y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y)) : AdjointModel :=
  (GG17FrameInput.actualFrame S hS hAb p z hz y.val hy).symm
    ((S.atlas.charts p).fiberIsometry y v)

/-- Actual original start/end fibres and the native curve transport give the
inverse-generator coefficient, including the literal unscaled H and lower056
root formulas. This is an endpoint dictionary; the separate covariant-along
identification with a physical connection is NOT inferred from endpoint
algebra and is not an input named HolonomyOutput. -/
theorem exists_original_curve_endpoint_dictionary (haxis : normalProjection z = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ actualFlatMetricRadius S hS hAb p z hz ∧
      ∃ hsub : fixedNativeBox z δ ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz),
      ∃ hmap : MapsTo (deckCoordinates nu 1) (fixedNativeBox z δ)
        (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)),
      ∀ (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
        (hy : y.val ∈ fixedNativeBox z δ) (γ : ℝ → Model 4)
        (hstart : γ 0 = y.val) (hend : γ 1 = deckCoordinates nu 1 y.val),
      let P := fun a => originalNormalizedReadback S hS hAb p z hz y (hsub hy)
        (actualOriginalCurveEndpoint S p hS hAb z hz γ y hstart (hsub hy)
          (originalNormalizedStart S hS hAb p z hz y (hsub hy) a))
      (∀ a : AdjointModel, P a = ((S.atlas.charts p).isotropy 1).symm a) ∧
      (∀ c : ℂ, P (originalNativeLowerRoot c) =
        originalNativeLowerRoot ((lowerGeneratorCharacter omega)⁻¹*c)) ∧
      P originalNativeH = originalNativeH := by
  obtain ⟨δ,hδ,hδr,hsub,hmap,he⟩ := exists_actual_endpoint_coefficient S p hS hAb z hz haxis
  refine ⟨δ,hδ,hδr,hsub,hmap,?_⟩
  intro y hy γ hstart hend
  dsimp only
  have hcoeff (a : AdjointModel) :
      originalNormalizedReadback S hS hAb p z hz y (hsub hy)
        (actualOriginalCurveEndpoint S p hS hAb z hz γ y hstart (hsub hy)
          (originalNormalizedStart S hS hAb p z hz y (hsub hy) a)) =
      ((S.atlas.charts p).isotropy 1).symm a := by
    rw [actualOriginalCurveEndpoint_eq_dictionary S p hS hAb z hz γ y hstart hend
      (hsub hy) (hmap hy)]
    unfold originalNormalizedReadback actualOriginalEndpointDictionary originalNormalizedStart
    rw [originalEndpointReturn_readback]
    simp only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]
    exact he y.val hy a
  refine ⟨hcoeff,?_,?_⟩
  · intro c
    rw [hcoeff,actual_inverse_generator_originalLowerRoot S.bundle (S.atlas.charts p)]
  · rw [hcoeff,actual_inverse_generator_fixes_originalH S.bundle (S.atlas.charts p)]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint.exists_original_curve_endpoint_dictionary
