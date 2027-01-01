import P026NativeModelBundle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open P026Connection
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (anchor : Circle) (hn : 0 < n) (D7 : GG07Data x d n S hn)

/-- The exact literal selected instance of the internally constructed all-arrow data. -/
abbrev ModelBundle := NativeModelBundle D7.native D7.laws
  (fun i g => originalChartNativeDeck x d n S anchor hn D7.charts.beta
    (D7.charts.finite.index i) g)

variable (hAb : EndpointIndexContracts.AbelianBoundary S)

theorem selectedCoordinates_cast {i j : D7.native.Chart} (h : i = j)
    (v : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoordinates x d n S hS hAb anchor hn D7 j
      (nativeFibreCast (selectedFibre x d n S hS hAb anchor hn D7) h v) =
      selectedCoordinates x d n S hS hAb anchor hn D7 i v := by
  cases h
  rfl


end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
