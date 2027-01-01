import P026FibrePieces
import P026FibreExtension
import P026GG28RetainedLocalFibre
import P026GG28OutgoingLocality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02.NormalizedFamily809
open scoped ContDiff
universe u

namespace GG28Construction
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (D7 : GG07Data x d n S hn)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The chart family on the literal already fixed GG07 finite selection.
The caps use exactly the one original initial V. The retained model is only
universe lifted and has the explicit original coefficient readback below. -/
def selectedFibre (i : D7.native.Chart) : Type u :=
  originalChartFibre x d n S hS hAb anchor (D7.charts.finite.index i)

instance selectedFibreNormed (i : D7.native.Chart) :
    NormedAddCommGroup (selectedFibre x d n S hS hAb anchor hn D7 i) :=
  inferInstanceAs (NormedAddCommGroup
    (originalChartFibre x d n S hS hAb anchor (D7.charts.finite.index i)))

instance selectedFibreInner (i : D7.native.Chart) :
    InnerProductSpace ℝ (selectedFibre x d n S hS hAb anchor hn D7 i) :=
  inferInstanceAs (InnerProductSpace ℝ
    (originalChartFibre x d n S hS hAb anchor (D7.charts.finite.index i)))

def selectedCoordinates (i : D7.native.Chart) :
    selectedFibre x d n S hS hAb anchor hn D7 i ≃ₗᵢ[ℝ] AdjointModel :=
  originalChartCoordinates x d n S hS hAb anchor (D7.charts.finite.index i)

instance selectedFibreFinite (i : D7.native.Chart) :
    FiniteDimensional ℝ (selectedFibre x d n S hS hAb anchor hn D7 i) :=
  originalChartFinite x d n S hS hAb anchor (D7.charts.finite.index i)

theorem selected_rank_three (i : D7.native.Chart) :
    Module.finrank ℝ (selectedFibre x d n S hS hAb anchor hn D7 i) = 3 :=
  originalChart_rank_three x d n S hS hAb anchor (D7.charts.finite.index i)

def selectedBracket (i : D7.native.Chart) :
    selectedFibre x d n S hS hAb anchor hn D7 i →L[ℝ]
      selectedFibre x d n S hS hAb anchor hn D7 i →L[ℝ]
        selectedFibre x d n S hS hAb anchor hn D7 i :=
  originalChartBracket x d n S hS hAb anchor (D7.charts.finite.index i)

def selectedOrientation (i : D7.native.Chart) :
    ContinuousAlternatingMap ℝ (selectedFibre x d n S hS hAb anchor hn D7 i) ℝ (Fin 3) :=
  originalChartOrientation x d n S hS hAb anchor (D7.charts.finite.index i)

def selectedDeck (i : D7.native.Chart) (g : ZMod (D7.native.order i)) :
    selectedFibre x d n S hS hAb anchor hn D7 i ≃ₗᵢ[ℝ]
      selectedFibre x d n S hS hAb anchor hn D7 i :=
  originalChartDeck x d n S hS hAb anchor hn D7.charts.beta (D7.charts.finite.index i) g

theorem selected_deck_zero (i : D7.native.Chart)
    (a : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedDeck x d n S hS hAb anchor hn D7 i 0 a = a :=
  originalChartDeck_zero x d n S hS hAb anchor hn D7.charts.beta (D7.charts.finite.index i) a

theorem selected_deck_add (i : D7.native.Chart) (g h : ZMod (D7.native.order i))
    (a : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedDeck x d n S hS hAb anchor hn D7 i (g+h) a =
      selectedDeck x d n S hS hAb anchor hn D7 i g
        (selectedDeck x d n S hS hAb anchor hn D7 i h a) :=
  originalChartDeck_add x d n S hS hAb anchor hn D7.charts.beta (D7.charts.finite.index i) g h a

theorem selected_bracket_read (i : D7.native.Chart)
    (a b : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedBracket x d n S hS hAb anchor hn D7 i a b) =
    nativeBracket (selectedCoordinates x d n S hS hAb anchor hn D7 i a)
      (selectedCoordinates x d n S hS hAb anchor hn D7 i b) :=
  originalChart_bracket_read x d n S hS hAb anchor (D7.charts.finite.index i) a b

theorem selected_bracket_skew (i : D7.native.Chart)
    (a b : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedBracket x d n S hS hAb anchor hn D7 i a b =
      - selectedBracket x d n S hS hAb anchor hn D7 i b a :=
  pullNativeBracket_skew _ _ _

theorem selected_bracket_jacobi (i : D7.native.Chart)
    (a b c : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedBracket x d n S hS hAb anchor hn D7 i a
      (selectedBracket x d n S hS hAb anchor hn D7 i b c) +
    selectedBracket x d n S hS hAb anchor hn D7 i b
      (selectedBracket x d n S hS hAb anchor hn D7 i c a) +
    selectedBracket x d n S hS hAb anchor hn D7 i c
      (selectedBracket x d n S hS hAb anchor hn D7 i a b) = 0 :=
  pullNativeBracket_jacobi _ _ _ _

theorem selected_deck_inner (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (a b : selectedFibre x d n S hS hAb anchor hn D7 i) :
    inner ℝ (selectedDeck x d n S hS hAb anchor hn D7 i g a)
      (selectedDeck x d n S hS hAb anchor hn D7 i g b) = inner ℝ a b :=
  (selectedDeck x d n S hS hAb anchor hn D7 i g).inner_map_map a b

theorem selected_deck_bracket (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (a b : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedDeck x d n S hS hAb anchor hn D7 i g
      (selectedBracket x d n S hS hAb anchor hn D7 i a b) =
      selectedBracket x d n S hS hAb anchor hn D7 i
        (selectedDeck x d n S hS hAb anchor hn D7 i g a)
        (selectedDeck x d n S hS hAb anchor hn D7 i g b) :=
  originalChartDeck_bracket x d n S hS hAb anchor hn D7.charts.beta
    (D7.charts.finite.index i) g a b

theorem selected_orientation_nonzero (i : D7.native.Chart) :
    selectedOrientation x d n S hS hAb anchor hn D7 i ≠ 0 :=
  pullNativeOrientation_nonzero _

theorem selected_deck_orientation (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (v : Fin 3 → selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedOrientation x d n S hS hAb anchor hn D7 i
      (fun j => selectedDeck x d n S hS hAb anchor hn D7 i g (v j)) =
    selectedOrientation x d n S hS hAb anchor hn D7 i v :=
  originalChartDeck_orientation x d n S hS hAb anchor hn D7.charts.beta
    (D7.charts.finite.index i) g v

end GG28Construction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
