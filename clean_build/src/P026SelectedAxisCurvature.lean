import P026SelectedCurvaturePieces
import P026FoundationGG33

/-! Actual fixed-axis TT and oriented NN slots of the SAME selected GG32
curvature family, and direct calls of the original lower-root PH03 heads. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026AxisCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261109
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter SourceActualDeckCurvature
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open P026Curvature P026Connection GG28Construction Geometry.GG33Coordinates

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def selectedRetainedPair (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : Model 4) (r s : Fin 4) :
    selectedFibre x d n S hS hAb anchor hn D7 i :=
  selectedCurvature x d S hS hAb anchor hn D7 i z
    ![retained950NativeGauge (retained984Weight x d n S p a.val) (coordinateBasis r),
      retained950NativeGauge (retained984Weight x d n S p a.val) (coordinateBasis s)]

theorem selectedRetained_domain (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (z : Model 4) (hz : z ∈ D7.native.domain i) :
    z ∈ (retained809NormalizedChart x d n S hn D7.charts.beta p a).domain := by
  change z ∈ (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at hz
  simpa only [hi, normalized809Family] using hz

theorem selectedRetainedPair_read (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (z : Model 4) (hz : z ∈ D7.native.domain i) (r s : Fin 4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z r s) =
    retainedCurvature x d S hS p
      ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z)
      ![coordinateBasis r, coordinateBasis s] := by
  unfold selectedRetainedPair
  rw [selectedCurvature_retained_read x d S hS hAb anchor hn D7 i p a hi]
  rw [retained809Curvature_readback x d S hS hn D7.charts.beta p a z
    (selectedRetained_domain x d S hn D7 i p a hi z hz)]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem selectedTT_fixed (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (k : ℤ) (z : Model 4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    (S.atlas.charts p).isotropy k
      (selectedCoordinates x d n S hS hAb anchor hn D7 i
        (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 0 1)) =
      selectedCoordinates x d n S hS hAb anchor hn D7 i
        (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 0 1) := by
  rw [selectedRetainedPair_read x d S hS hAb anchor hn D7 i p a hi z hz 0 1]
  exact retainedTT_fixed x d S hS p k _
    (selectedRetained_domain x d S hn D7 i p a hi z hz).1.1 haxis

theorem selectedNN_fixed (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (k : ℤ) (z : Model 4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    (S.atlas.charts p).isotropy k
      (selectedCoordinates x d n S hS hAb anchor hn D7 i
        (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 2 3)) =
      selectedCoordinates x d n S hS hAb anchor hn D7 i
        (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 2 3) := by
  rw [selectedRetainedPair_read x d S hS hAb anchor hn D7 i p a hi z hz 2 3]
  exact retainedNN_fixed x d S hS p k _
    (selectedRetained_domain x d S hn D7 i p a hi z hz).1.1 haxis

/-- The same actual TT coefficient enters the original signed lower-root
similarity head directly. -/
theorem selectedTT_similarity (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (z : Model 4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 0 1)
    complexRootFrame * adjointComplex A * complexRootInverse =
      rootScaledCurvature (-modelMatrix A 0 0) := by
  intro A
  exact actual_axis_curvature_similarity S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 A
    (selectedTT_fixed x d S hS hAb anchor hn D7 i p a hi 1 z hz haxis)

/-- The oriented normal pair is evaluated on the same selected tensor. -/
theorem selectedNN_similarity (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (z : Model 4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 2 3)
    complexRootFrame * adjointComplex A * complexRootInverse =
      rootScaledCurvature (-modelMatrix A 0 0) := by
  intro A
  exact actual_axis_curvature_similarity S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 A
    (selectedNN_fixed x d S hS hAb anchor hn D7 i p a hi 1 z hz haxis)

/-- Actual same-selected-R TT value supplies hA to the original PH03 head. -/
theorem PH03_selectedTT_character (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (k : ℤ) (z : Model 4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 0 1)
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex A) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k) (-modelMatrix A 0 0) := by
  intro A
  exact actual_axis_curvature_character S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 k A
    (selectedTT_fixed x d S hS hAb anchor hn D7 i p a hi 1 z hz haxis)

theorem PH03_selectedNN_character (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (k : ℤ) (z : Model 4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedRetainedPair x d S hS hAb anchor hn D7 i p a z 2 3)
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex A) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k) (-modelMatrix A 0 0) := by
  intro A
  exact actual_axis_curvature_character S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 k A
    (selectedNN_fixed x d S hS hAb anchor hn D7 i p a hi 1 z hz haxis)

#print axioms selectedTT_fixed
#print axioms selectedNN_fixed
#print axioms selectedTT_similarity
#print axioms selectedNN_similarity
#print axioms PH03_selectedTT_character
#print axioms PH03_selectedNN_character
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026AxisCurvature
