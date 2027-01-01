import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17RootAction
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
open Geometry.GG17ConnectionDeck Geometry.GG17DeckFrame Geometry.GG17ParallelCurve
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)

/-- Return the actual end-fibre value at the deck-translated lift to the SAME
original start fibre using the original equal-basepoint proof. -/
def originalEndpointReturn (k : ℤ)
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (a : AdjointModel) : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y) :=
  (actualDeckPoint_base S p k y) ▸
    ((S.atlas.charts p).fiberIsometry (actualDeckPoint S p k y)).symm a

/-- The original fibre inverse/cast dictionary gives inverse isotropy, not
isotropy. This uses deck_fibers on the actual SAME start/end fibres. -/
theorem originalEndpointReturn_readback (k : ℤ)
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (a : AdjointModel) :
    (S.atlas.charts p).fiberIsometry y (originalEndpointReturn S p k y a) =
      ((S.atlas.charts p).isotropy k).symm a := by
  let w := actualDeckPoint S p k y
  have hb := actualDeckPoint_base S p k y
  have hf := (S.atlas.charts p).deck_fibers k y w rfl hb
    (originalEndpointReturn S p k y a)
  have cancelCast {q r : Complement S.completion} (h : q = r) (v : Fiber S.bundle q) :
      h.symm ▸ (h ▸ v) = v := by cases h; rfl
  unfold originalEndpointReturn at hf
  rw [cancelCast hb,LinearIsometryEquiv.apply_symm_apply] at hf
  have hi := congrArg ((S.atlas.charts p).isotropy k).symm hf
  simpa only [originalEndpointReturn,LinearIsometryEquiv.symm_apply_apply] using hi.symm

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (z : Model 4) (hz : z ∈ actualStrictTail S p)

/-- Coefficient endpoint dictionary obtained from the actually produced e
frame. No physical covariant-along-curve identity or holonomy output is an
input or asserted merely by this definition. -/
def actualOriginalEndpointDictionary
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hy : y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (hyD : deckCoordinates nu 1 y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y)) :
    Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y) :=
  originalEndpointReturn S p 1 y
    (GG17FrameInput.actualFrame S hS hAb p z hz (deckCoordinates nu 1 y.val) hyD
      ((GG17FrameInput.actualFrame S hS hAb p z hz y.val hy).symm
        ((S.atlas.charts p).fiberIsometry y v)))

/-- This starts in the original actual fibre, uses the actual native curve
transport at times 0 and 1, then returns to the original same fibre. Its name
records the endpoint dictionary boundary, not unproved physical holonomy. -/
def actualOriginalCurveEndpoint (γ : ℝ → Model 4)
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hstart : γ 0 = y.val)
    (hy : y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y)) :
    Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y) :=
  originalEndpointReturn S p 1 y
    (actualCurveTransport S hS hAb p z hz γ 0 (by rw [hstart]; exact hy)
      ((S.atlas.charts p).fiberIsometry y v) 1)

theorem actualOriginalCurveEndpoint_eq_dictionary (γ : ℝ → Model 4)
    (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hstart : γ 0 = y.val) (hend : γ 1 = deckCoordinates nu 1 y.val)
    (hy : y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (hyD : deckCoordinates nu 1 y.val ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y)) :
    actualOriginalCurveEndpoint S p hS hAb z hz γ y hstart hy v =
      actualOriginalEndpointDictionary S p hS hAb z hz y hy hyD v := by
  unfold actualOriginalCurveEndpoint actualCurveTransport actualOriginalEndpointDictionary
  simp only [hstart,hend]
  rfl

/-- Actual normalization at the original start point yields inverse original
isotropy. All neighborhood and frame-intertwining inputs are produced, not
assumed. The original positive path/domain supplier can consume this box. -/
theorem exists_actual_endpoint_coefficient (haxis : normalProjection z = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ actualFlatMetricRadius S hS hAb p z hz ∧
      ∃ hsub : fixedNativeBox z δ ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz),
      ∃ hmap : MapsTo (deckCoordinates nu 1) (fixedNativeBox z δ)
        (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)),
      ∀ y (hy : y ∈ fixedNativeBox z δ) (a : AdjointModel),
        (GG17FrameInput.actualFrame S hS hAb p z hz y (hsub hy)).symm
          (((S.atlas.charts p).isotropy 1).symm
            (GG17FrameInput.actualFrame S hS hAb p z hz (deckCoordinates nu 1 y) (hmap hy) a)) =
        ((S.atlas.charts p).isotropy 1).symm a := by
  obtain ⟨δ,hδ,hδr,hsub,hmap,he⟩ := exists_actual_deck_frame_equivariance S hS p hAb z hz 1 haxis
  refine ⟨δ,hδ,hδr,hsub,hmap,?_⟩
  intro y hy a
  have h := congrArg (fun b => (GG17FrameInput.actualFrame S hS hAb p z hz y (hsub hy)).symm
    (((S.atlas.charts p).isotropy 1).symm b))
      (he y hy (((S.atlas.charts p).isotropy 1).symm a))
  change (GG17FrameInput.actualFrame S hS hAb p z hz y (hsub hy)).symm
    (((S.atlas.charts p).isotropy 1).symm
      (GG17FrameInput.actualFrame S hS hAb p z hz (deckCoordinates nu 1 y) (hmap hy)
        ((S.atlas.charts p).isotropy 1 (((S.atlas.charts p).isotropy 1).symm a)))) =
    (GG17FrameInput.actualFrame S hS hAb p z hz y (hsub hy)).symm
      (((S.atlas.charts p).isotropy 1).symm
        ((S.atlas.charts p).isotropy 1
          (GG17FrameInput.actualFrame S hS hAb p z hz y (hsub hy)
            (((S.atlas.charts p).isotropy 1).symm a)))) at h
  simpa only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint.originalEndpointReturn_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint.actualOriginalCurveEndpoint_eq_dictionary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpoint.exists_actual_endpoint_coefficient
