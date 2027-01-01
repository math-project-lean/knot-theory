import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame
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

/-- Production readback for the actual GG17 e-frame: both dependent domain
proofs are produced with the smaller box, and rho is the original isotropy.
This is not a test-only invocation or a replacement generic frame. -/
theorem exists_actualFrame_deck_intertwining (k : ℤ) (haxis : normalProjection z = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ GG17FrameInput.radius S hS hAb p z hz ∧
      ∃ hsub : fixedNativeBox z δ ⊆ fixedNativeBox z (GG17FrameInput.radius S hS hAb p z hz),
      ∃ hmap : MapsTo (deckCoordinates nu k) (fixedNativeBox z δ)
        (fixedNativeBox z (GG17FrameInput.radius S hS hAb p z hz)),
      ∀ x (hx : x ∈ fixedNativeBox z δ),
        (GG17FrameInput.actualFrame S hS hAb p z hz (deckCoordinates nu k x) (hmap hx)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap =
        ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (GG17FrameInput.actualFrame S hS hAb p z hz x (hsub hx)).toContinuousLinearEquiv.toContinuousLinearMap := by
  obtain ⟨δ,hδ,hδr,hsub,hmap,he⟩ := exists_actual_deck_frame_equivariance S hS p hAb z hz k haxis
  refine ⟨δ,hδ,hδr,hsub,hmap,?_⟩
  intro x hx
  apply ContinuousLinearMap.ext
  intro a
  exact he x hx a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame.exists_actualFrame_deck_intertwining
