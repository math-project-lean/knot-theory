import P026OrdinaryCurvature
import P026FoundationGG28

set_option synthInstance.maxHeartbeats 1000000

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The literal full fixed-family coefficient choice. Both cap entries are
zero; retained entries are the original reference; ordinary entries use the
one original global frame and same S.nativeAdjoint. -/
def modelCoefficients (_hn : 0 < n) (β : ℝ) :
    Normalized809Index x d n S → LocalCoefficients AdjointModel
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl ⟨p,a⟩)) => retained809Coefficients x d S hS p a
  | .inr (.inr (.inr ⟨q,b⟩)) => P026OrdinaryCurvature.actualCoefficients x d S β q b

theorem modelCoefficients_smooth (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (modelCoefficients x d S hS hn β i)
      (normalized809Family x d n S hn β i).domain := by
  rcases i with q | q | ⟨p,a⟩ | ⟨q,b⟩
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact retained809Coefficients_smooth x d S hS hn β p a
  · exact P026OrdinaryCurvature.actualCoefficients_smooth x d S β q b

theorem modelCoefficients_skew (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (z : E4) (hz : z ∈ (normalized809Family x d n S hn β i).domain)
    (w : E4) (a b : AdjointModel) :
    inner ℝ (modelCoefficients x d S hS hn β i z w a) b +
      inner ℝ a (modelCoefficients x d S hS hn β i z w b) = 0 := by
  rcases i with q | q | ⟨p,c⟩ | ⟨q,c⟩
  · simp [modelCoefficients]
  · simp [modelCoefficients]
  · exact retained809Coefficients_metric x d S hS hn β p c z hz w a b
  · exact P026OrdinaryCurvature.actualCoefficients_skew x d S β q c z hz w a b

theorem modelCoefficients_derivation (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (z : E4) (hz : z ∈ (normalized809Family x d n S hn β i).domain)
    (w : E4) (a b : AdjointModel) :
    modelCoefficients x d S hS hn β i z w (nativeBracket a b) =
      nativeBracket (modelCoefficients x d S hS hn β i z w a) b +
      nativeBracket a (modelCoefficients x d S hS hn β i z w b) :=
  nativeAdjoint_skew_derivation _ (modelCoefficients_skew x d S hS hn β i z hz w) a b

def selectedModelCoefficients (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) : LocalCoefficients AdjointModel :=
  modelCoefficients x d S hS hn D7.charts.beta (D7.charts.finite.index i)

theorem selectedModelCoefficients_smooth (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) :
    ContDiffOn ℝ ∞ (selectedModelCoefficients x d S hS hn D7 i) (D7.native.domain i) :=
  modelCoefficients_smooth x d S hS hn D7.charts.beta (D7.charts.finite.index i)

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)

def selectedCoefficients (hn : 0 < n) (D7 : GG07Data x d n S hn) (i : D7.native.Chart) :
    LocalCoefficients (selectedFibre x d n S hS hAb anchor hn D7 i) :=
  conjugateCoefficients (selectedCoordinates x d n S hS hAb anchor hn D7 i)
    (selectedModelCoefficients x d S hS hn D7 i)

theorem selectedCoefficients_read (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) (z w : E4)
    (a : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedCoefficients x d S hS hAb anchor hn D7 i z w a) =
    selectedModelCoefficients x d S hS hn D7 i z w
      (selectedCoordinates x d n S hS hAb anchor hn D7 i a) :=
  (selectedCoordinates x d n S hS hAb anchor hn D7 i).apply_symm_apply _

theorem selectedCoefficients_smooth (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) :
    ContDiffOn ℝ ∞ (selectedCoefficients x d S hS hAb anchor hn D7 i) (D7.native.domain i) :=
  conjugateCoefficients_smooth _ _ _ (selectedModelCoefficients_smooth x d S hS hn D7 i)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
