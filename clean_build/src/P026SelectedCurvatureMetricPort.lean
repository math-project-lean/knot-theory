import P026SelectedCurvatureTransport
import P026GG34ActualMetricPort

/-! The literal new curvature six-vector enters the original inverse-Gram
Hodge receiver with exactly the SAME GG08 tensor and GG29 transport. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG28Construction GG29Construction P026Hodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
  (gcap : ∀ _z : CapFilledCarrier x d n, Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The six coefficients use the actual original GG08 metric Gram matrix. -/
def selectedHodgeSix (i : D7.native.Chart) (z : Model 4) :
    Fin 6 → selectedFibre x d n S hS hAb anchor hn D7 i :=
  tensorHodgeCoefficients (selectedBasis x d n S hn D7) (D8.metric.tensor i z)
    (selectedCurvature x d S hS hAb anchor hn D7 i z)

theorem selectedHodgeSix_actual (i : D7.native.Chart) (z : Model 4) :
    selectedHodgeSix x d S hS hAb anchor hn D7 gcap D8 i z =
      inverseGramHodge (metricGram (selectedBasis x d n S hn D7) (D8.metric.tensor i z))
        (selectedSix x d S hS hAb anchor hn D7 i z) := rfl

variable (B : NativeAdjointData D7.native (selectedFibre x d n S hS hAb anchor hn D7))
  (hbracket : B.bracket = selectedBracket x d n S hS hAb anchor hn D7)
  (hC : SelectedCoefficientArrowLaw x d S hS hAb anchor hn D7 B)
include hbracket hC

/-- Actual GG34 invocation on this SAME new curvature, after the proved
full two-slot transport has identified the receiver input. -/
theorem GG34_selected_curvature_arrow (a : D7.native.Arrow) (z : Model 4)
    (hz : z ∈ D7.native.arrowDomain a) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z))
      (selectedHodgeSix x d S hS hAb anchor hn D7 gcap D8 (D7.native.targetChart a) (D7.native.arrow a z)) =
      fun k => B.transition a z
        (selectedHodgeSix x d S hS hAb anchor hn D7 gcap D8 (D7.native.sourceChart a) z k) := by
  unfold selectedHodgeSix
  rw [selectedCurvature_arrow_transport x d S hS hAb anchor hn D7 B hbracket hC a z hz]
  exact actual_GG34_arrow x d n S hn gcap D7 D8
    (selectedFibre x d n S hS hAb anchor hn D7) B
    (alternatingData D7.native (selectedFibre x d n S hS hAb anchor hn D7) B 2)
    a z hz (selectedCurvature x d S hS hAb anchor hn D7 (D7.native.sourceChart a) z)

variable (BL : NativeAdjointLaws D7.native D7.laws
  (selectedFibre x d n S hS hAb anchor hn D7) B)
include BL

theorem GG34_selected_curvature_deck (i : D7.native.Chart) (g : ZMod (D7.native.order i))
    (z : Model 4) (hz : z ∈ D7.native.domain i) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i g z))
      (selectedHodgeSix x d S hS hAb anchor hn D7 gcap D8 i (D7.native.deck i g z)) =
      fun k => B.deck i g (selectedHodgeSix x d S hS hAb anchor hn D7 gcap D8 i z k) := by
  unfold selectedHodgeSix
  rw [selectedCurvature_deck_transport x d S hS hAb anchor hn D7 B hbracket hC BL i g z hz]
  exact actual_GG34_deck x d n S hn gcap D7 D8
    (selectedFibre x d n S hS hAb anchor hn D7) B
    (alternatingData D7.native (selectedFibre x d n S hS hAb anchor hn D7) B 2)
    i g z hz (selectedCurvature x d S hS hAb anchor hn D7 i z)

#print axioms GG34_selected_curvature_arrow
#print axioms GG34_selected_curvature_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
