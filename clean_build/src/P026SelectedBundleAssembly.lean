import P026NativeCoordinateBundle
import P026SelectedModelBundle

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

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
namespace ModelBundle
variable {x d S anchor hn D7} (M : ModelBundle x d S anchor hn D7)

/-- The exact literal original selected bundle, assembled from actual model
transitions by coordinate conjugation; the caps keep the same initial V. -/
def native : NativeAdjointData D7.native (selectedFibre x d n S hS hAb anchor hn D7) :=
  NativeModelBundle.coordinateData D7.native D7.laws
    (selectedFibre x d n S hS hAb anchor hn D7)
    (selectedCoordinates x d n S hS hAb anchor hn D7)
    (fun i g => originalChartNativeDeck x d n S anchor hn D7.charts.beta
      (D7.charts.finite.index i) g)
    (fun i => originalChartNativeDeck_zero x d n S anchor hn D7.charts.beta
      (D7.charts.finite.index i))
    (fun i => originalChartNativeDeck_add x d n S anchor hn D7.charts.beta
      (D7.charts.finite.index i))
    (fun i => originalChartNativeDeck_bracket x d n S anchor hn D7.charts.beta
      (D7.charts.finite.index i)) M

theorem native_transition_read (a : D7.native.Arrow) (z : E4)
    (v : selectedFibre x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)) :
    selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.targetChart a)
      ((M.native hS hAb).transition a z v) =
    M.transition a z (selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.sourceChart a) v) :=
  (selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.targetChart a)).apply_symm_apply _

theorem native_deck_read (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (v : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i ((M.native hS hAb).deck i g v) =
    originalChartNativeDeck x d n S anchor hn D7.charts.beta (D7.charts.finite.index i) g
      (selectedCoordinates x d n S hS hAb anchor hn D7 i v) :=
  (selectedCoordinates x d n S hS hAb anchor hn D7 i).apply_symm_apply _

theorem native_bracket : (M.native hS hAb).bracket =
    selectedBracket x d n S hS hAb anchor hn D7 := rfl

theorem native_orientation : (M.native hS hAb).orientationForm =
    selectedOrientation x d n S hS hAb anchor hn D7 := rfl

def laws : NativeAdjointLaws D7.native D7.laws
    (selectedFibre x d n S hS hAb anchor hn D7) (M.native hS hAb) :=
  NativeModelBundle.coordinateLaws

end ModelBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
