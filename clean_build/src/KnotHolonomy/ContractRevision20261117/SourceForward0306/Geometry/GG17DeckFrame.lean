import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionCovariance
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG17
open Geometry.GG17ConnectionDeck
local instance gg17DeckFrameGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gg17DeckFrameSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance gg17DeckFrameContinuousAdd : ContinuousAdd ActualModelEnd := by
  letI : IsTopologicalAddGroup ActualModelEnd := ContinuousLinearMap.isTopologicalAddGroup
  exact IsTopologicalAddGroup.toContinuousAdd
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d)

def isotropyConjugation (k : ℤ) : ActualModelEnd →L[ℝ] ActualModelEnd :=
  (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel
    ((S.atlas.charts p).isotropy k).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
  ((ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip
    ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap)

theorem isotropyConjugation_apply (k : ℤ) (F : ActualModelEnd) (a : AdjointModel) :
    isotropyConjugation S p k F a = ((S.atlas.charts p).isotropy k).symm
      (F ((S.atlas.charts p).isotropy k a)) := rfl

def deckPulledFrame (k : ℤ) (z : Model 4) (x : Model 4) : ActualModelEnd :=
  isotropyConjugation S p k (actualLocalColourField S hS p z (deckCoordinates nu k x))

theorem actual_B_deck_inverse (k : ℤ) (x : Model 4)
    (hx : x ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v : Model 4) (a : AdjointModel) :
    ((S.atlas.charts p).isotropy k).symm
      (actualReferenceCoverCoefficients S hS p (deckCoordinates nu k x) (deckCoordinateCLM nu k v) a) =
    actualReferenceCoverCoefficients S hS p x v (((S.atlas.charts p).isotropy k).symm a) := by
  have h := congrArg ((S.atlas.charts p).isotropy k).symm
    (actualReferenceCoverCoefficients_deck S hS p k x hx v (((S.atlas.charts p).isotropy k).symm a))
  simpa only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply] using h

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (z : Model 4)
  (hz : z ∈ actualStrictTail S p)

theorem deckPulledFrame_smooth (k : ℤ) (δ : ℝ)
    (hmap : MapsTo (deckCoordinates nu k) (fixedNativeBox z δ)
      (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))) :
    ContDiffOn ℝ ∞ (deckPulledFrame S hS p k z) (fixedNativeBox z δ) := by
  exact (isotropyConjugation S p k).contDiff.comp_contDiffOn
    ((GG16Data.ofActual S hS hAb p z hz).field_smooth.comp
      (deckCoordinateCLM nu k).contDiff.contDiffOn hmap)

theorem deckPulledFrame_parallel (k : ℤ) (δ : ℝ)
    (hsub : fixedNativeBox z δ ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (hmap : MapsTo (deckCoordinates nu k) (fixedNativeBox z δ)
      (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)))
    (x : Model 4) (hx : x ∈ fixedNativeBox z δ) (v : Model 4) :
    covariantDerivative (actualReferenceCoverCoefficients S hS p) (deckPulledFrame S hS p k z) v x = 0 := by
  have hDx := hmap hx
  have hDx14 := actualFlatMetricBox_in_metric S hS hAb p z hz hDx
  have hxd := ((actualLocalColourField_smooth S hS p z hz.1).contDiffAt
    ((GG14Data.ofActual S hS p z hz.1).native_open.mem_nhds hDx14)).differentiableAt (by simp)
  have hd := (isotropyConjugation S p k).hasFDerivAt.comp x
    (hxd.hasFDerivAt.comp x (deckCoordinate_hasFDerivAt nu k x))
  have hp := actualFlatMetricField_parallel S hS hAb p z hz (deckCoordinates nu k x) hDx
    (deckCoordinateCLM nu k v)
  have hsource := (GG14Data.ofActual S hS p z hz.1).native_source
    (actualFlatMetricBox_in_metric S hS hAb p z hz (hsub hx))
  unfold covariantDerivative
  change fderiv ℝ (deckPulledFrame S hS p k z) x v +
    (actualReferenceCoverCoefficients S hS p x v).comp (deckPulledFrame S hS p k z x) = 0
  change HasFDerivAt (deckPulledFrame S hS p k z) _ x at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro a
  have he := congrArg (fun L : ActualModelEnd => ((S.atlas.charts p).isotropy k).symm
    (L ((S.atlas.charts p).isotropy k a))) hp
  simp only [ContinuousLinearMap.zero_apply,map_zero] at he
  change ((S.atlas.charts p).isotropy k).symm
    (fderiv ℝ (actualLocalColourField S hS p z) (deckCoordinates nu k x) (deckCoordinateCLM nu k v)
      ((S.atlas.charts p).isotropy k a) +
    actualReferenceCoverCoefficients S hS p (deckCoordinates nu k x) (deckCoordinateCLM nu k v)
      (actualLocalColourField S hS p z (deckCoordinates nu k x) ((S.atlas.charts p).isotropy k a))) = 0 at he
  rw [map_add,actual_B_deck_inverse S hS p k x hsource] at he
  exact he

include hz in
theorem deckPulledFrame_initial (k : ℤ) (haxis : normalProjection z = 0) :
    deckPulledFrame S hS p k z z = ContinuousLinearMap.id ℝ AdjointModel := by
  unfold deckPulledFrame
  rw [deck_axis_fixed nu k z haxis]
  have h := (GG14Data.ofActual S hS p z hz.1).initial_value (ContinuousLinearMap.id ℝ AdjointModel)
  change actualLocalColourField S hS p z z = ContinuousLinearMap.id ℝ AdjointModel at h
  rw [h]
  apply ContinuousLinearMap.ext
  intro a
  exact ((S.atlas.charts p).isotropy k).symm_apply_apply a

/-- The actual constructed flat frame is equivariant on an internally produced
positive smaller native box about an actual axis point. No deck covariance or
parallel-frame conclusion is an additional SOURCE input. -/
theorem exists_actual_deck_frame_equivariance (k : ℤ) (haxis : normalProjection z = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ actualFlatMetricRadius S hS hAb p z hz ∧
      fixedNativeBox z δ ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) ∧
      MapsTo (deckCoordinates nu k) (fixedNativeBox z δ)
        (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) ∧
      ∀ x ∈ fixedNativeBox z δ, ∀ a : AdjointModel,
        actualLocalColourField S hS p z (deckCoordinates nu k x) ((S.atlas.charts p).isotropy k a) =
        (S.atlas.charts p).isotropy k (actualLocalColourField S hS p z x a) := by
  obtain ⟨δ,hδ,hδr,hsub,hmap⟩ := exists_deck_frame_box nu k z haxis
    (actualFlatMetricRadius S hS hAb p z hz) (actualFlatMetricRadius_pos S hS hAb p z hz)
  refine ⟨δ,hδ,hδr,hsub,hmap,?_⟩
  have hδ14 : δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius :=
    hδr.trans (min_le_right _ _)
  have hF := (GG16Data.ofActual S hS hAb p z hz).field_smooth.mono hsub
  have hF0 := (GG14Data.ofActual S hS p z hz.1).initial_value (ContinuousLinearMap.id ℝ AdjointModel)
  have he := comparison_parallel_frame_unique S hS p z hz.1 δ hδ hδ14
    (ContinuousLinearMap.id ℝ AdjointModel) (deckPulledFrame S hS p k z) (actualLocalColourField S hS p z)
    (deckPulledFrame_smooth S hS p hAb z hz k δ hmap) hF
    (deckPulledFrame_parallel S hS p hAb z hz k δ hsub hmap)
    (fun x hx => actualFlatMetricField_parallel S hS hAb p z hz x (hsub hx))
    (deckPulledFrame_initial S hS p z hz k haxis) hF0
  intro x hx a
  have hv := congrArg (fun L : ActualModelEnd => (S.atlas.charts p).isotropy k (L a)) (he hx)
  simpa only [deckPulledFrame,isotropyConjugation_apply,LinearIsometryEquiv.apply_symm_apply] using hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame.deckPulledFrame_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrame.exists_actual_deck_frame_equivariance
