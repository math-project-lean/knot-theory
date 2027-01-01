import P026SelectedCoefficients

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

theorem selectedModelCoefficients_skew (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i)
    (w : E4) (a b : AdjointModel) :
    inner ℝ (selectedModelCoefficients x d S hS hn D7 i z w a) b +
      inner ℝ a (selectedModelCoefficients x d S hS hn D7 i z w b) = 0 :=
  modelCoefficients_skew x d S hS hn D7.charts.beta (D7.charts.finite.index i) z hz w a b

theorem selectedModelCoefficients_derivation (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i)
    (w : E4) (a b : AdjointModel) :
    selectedModelCoefficients x d S hS hn D7 i z w (nativeBracket a b) =
      nativeBracket (selectedModelCoefficients x d S hS hn D7 i z w a) b +
      nativeBracket a (selectedModelCoefficients x d S hS hn D7 i z w b) :=
  modelCoefficients_derivation x d S hS hn D7.charts.beta (D7.charts.finite.index i) z hz w a b

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)

theorem selectedCoefficients_skew (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i) (w : E4)
    (a b : selectedFibre x d n S hS hAb anchor hn D7 i) :
    inner ℝ (selectedCoefficients x d S hS hAb anchor hn D7 i z w a) b +
      inner ℝ a (selectedCoefficients x d S hS hAb anchor hn D7 i z w b) = 0 := by
  let e := selectedCoordinates x d n S hS hAb anchor hn D7 i
  rw [← e.inner_map_map (selectedCoefficients x d S hS hAb anchor hn D7 i z w a) b,
    ← e.inner_map_map a (selectedCoefficients x d S hS hAb anchor hn D7 i z w b)]
  change inner ℝ (e (selectedCoefficients x d S hS hAb anchor hn D7 i z w a)) (e b) +
    inner ℝ (e a) (e (selectedCoefficients x d S hS hAb anchor hn D7 i z w b)) = 0
  rw [selectedCoefficients_read, selectedCoefficients_read]
  exact selectedModelCoefficients_skew x d S hS hn D7 i z hz w (e a) (e b)

theorem selectedCoefficients_derivation (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i) (w : E4)
    (a b : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoefficients x d S hS hAb anchor hn D7 i z w
      (selectedBracket x d n S hS hAb anchor hn D7 i a b) =
    selectedBracket x d n S hS hAb anchor hn D7 i
      (selectedCoefficients x d S hS hAb anchor hn D7 i z w a) b +
    selectedBracket x d n S hS hAb anchor hn D7 i a
      (selectedCoefficients x d S hS hAb anchor hn D7 i z w b) := by
  let e := selectedCoordinates x d n S hS hAb anchor hn D7 i
  apply e.injective
  change selectedCoordinates x d n S hS hAb anchor hn D7 i _ = _
  rw [selectedCoefficients_read, selected_bracket_read, map_add,
    selected_bracket_read, selected_bracket_read, selectedCoefficients_read, selectedCoefficients_read]
  exact selectedModelCoefficients_derivation x d S hS hn D7 i z hz w (e a) (e b)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
