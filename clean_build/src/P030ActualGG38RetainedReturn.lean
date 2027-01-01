import P026ActualConsumerClosure

/-! Actual GG17 physical endpoint in the existing P026
retained fibre, with the comparison frame produced by the original GG16
parallel transport. This is not the canonical GG38 or PH01 yet. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38RetainedReturn
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG17
open Geometry.GG17PhysicalEndpoint GG28Construction
open Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D7 : GG07Data x d n S hn) (i : D7.native.Chart)
  (p : Completion.Surface d.disk) (z : E4)
  (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
  (D : GG17Data S hS hAb p z hz haxis)

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7 i
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7 i

def startFrame : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  GG17FrameInput.actualFrame S hS hAb p z hz D.start.val
    (fixedNativeBox_mono z D.radius_le D.start_small)

def startComparison : AdjointModel ≃ₗᵢ[ℝ] F :=
  (startFrame (S := S) (hS := hS) (hAb := hAb)
    (p := p) (z := z) (hz := hz) (haxis := haxis) (D := D)).trans (e).symm

/-- Read the actual start fibre in the old raw cover chart and the existing
selected P026 colour, not in a newly chosen physical frame. -/
def physicalSelectedRead (v : Fiber S.bundle (D.physicalPath 0)) : F :=
  (e).symm ((S.atlas.charts p).fiberIsometry D.start v)

def selectedPhysicalReturn (a : F) : F :=
  physicalSelectedRead x d S hS hAb anchor hn D7 i p z hz haxis D
    (show Fiber S.bundle (D.physicalPath 0) from
      D.physicalPath_closed ▸ D.physicalTransport (e a) 1)

theorem actual_return_conjugation (b : AdjointModel) :
    selectedPhysicalReturn x d S hS hAb anchor hn D7 i p z hz haxis D
      (startComparison x d S hS hAb anchor hn D7 i p z hz haxis D b) =
      startComparison x d S hS hAb anchor hn D7 i p z hz haxis D (D.positiveReturn b) := by
  rw [D.positiveReturn_physical_endpoint b]
  simp only [selectedPhysicalReturn, physicalSelectedRead, startComparison,
    LinearIsometryEquiv.trans_apply, startFrame, originalNormalizedReadback,
    LinearIsometryEquiv.apply_symm_apply]

def actualSelectedLower (c : ℂ) : F :=
  startComparison x d S hS hAb anchor hn D7 i p z hz haxis D (originalNativeLowerRoot c)

def actualSelectedCartan : F :=
  startComparison x d S hS hAb anchor hn D7 i p z hz haxis D originalNativeH

theorem actual_return_lower (c : ℂ) :
    selectedPhysicalReturn x d S hS hAb anchor hn D7 i p z hz haxis D
      (actualSelectedLower x d S hS hAb anchor hn D7 i p z hz haxis D c) =
      actualSelectedLower x d S hS hAb anchor hn D7 i p z hz haxis D
        ((lowerGeneratorCharacter x.omega)⁻¹ * c) := by
  unfold actualSelectedLower
  rw [actual_return_conjugation, D.positiveReturn_lower]

theorem actual_return_Cartan :
    selectedPhysicalReturn x d S hS hAb anchor hn D7 i p z hz haxis D
      (actualSelectedCartan x d S hS hAb anchor hn D7 i p z hz haxis D) =
      actualSelectedCartan x d S hS hAb anchor hn D7 i p z hz haxis D := by
  unfold actualSelectedCartan
  rw [actual_return_conjugation, D.positiveReturn_H]

/-- The produced line is exactly the root plane of the ACTUAL transported
Cartan, identified without separating characters. -/
theorem actual_selected_lower_plane (w : F) :
    inner ℝ (actualSelectedCartan x d S hS hAb anchor hn D7 i p z hz haxis D) w = 0 ↔
      ∃ c : ℂ, w = actualSelectedLower x d S hS hAb anchor hn D7 i p z hz haxis D c := by
  let J := startComparison x d S hS hAb anchor hn D7 i p z hz haxis D
  have hi : inner ℝ (J originalNativeH) w = inner ℝ originalNativeH (J.symm w) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      J.inner_map_map originalNativeH (J.symm w)
  change inner ℝ (J originalNativeH) w = 0 ↔
    ∃ c : ℂ, w = J (originalNativeLowerRoot c)
  rw [hi, originalNative_root_plane]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, LinearIsometryEquiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, J.symm_apply_apply _⟩

theorem axis_centre_frame_identity (hc : z ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (b : AdjointModel) :
    (e).symm (GG17FrameInput.actualFrame S hS hAb p z hz z hc b) = (e).symm b := by
  apply congrArg (e).symm
  exact (GG16Data.ofActual S hS hAb p z hz).initial_value b

#print axioms actual_return_conjugation
#print axioms actual_return_lower
#print axioms actual_return_Cartan
#print axioms actual_selected_lower_plane
#print axioms axis_centre_frame_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38RetainedReturn
