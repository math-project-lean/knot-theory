import P026NativeModelConnection
import P026SelectedBundleAssembly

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

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
  (M : GG28Construction.ModelBundle x d S anchor hn D7)

/-- The same full selected model coefficient law, constructed from the
original pieces, gives the equation in the literal different fibres. -/
theorem selected_native_coefficient_change
    (hC : GG28Construction.NativeModelBundle.CoefficientLaw D7.native D7.laws
      (fun i g => originalChartNativeDeck x d n S anchor hn D7.charts.beta
        (D7.charts.finite.index i) g) M (selectedModelCoefficients x d S hS hn D7))
    (a : D7.native.Arrow) (z : E4) (hz : z ∈ D7.native.arrowDomain a)
    (v : E4) (T : selectedFibre x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)) :
    selectedCoefficients x d S hS hAb anchor hn D7 (D7.native.targetChart a)
        (D7.native.arrow a z) (D7.native.derivative a z v) ((M.native hS hAb).transition a z T) =
      (M.native hS hAb).transition a z
        (selectedCoefficients x d S hS hAb anchor hn D7 (D7.native.sourceChart a) z v T) -
      fderiv ℝ (fun y => ((M.native hS hAb).transition a y).toContinuousLinearMap) z v T := by
  have hd : D7.native.derivative a z v = fderiv ℝ (D7.native.arrow a) z v :=
    congrArg (fun L : E4 →L[ℝ] E4 => L v)
      (GG29Construction.arrowDerivative_eq_fderiv D7.native a z hz)
  have hm : ∀ w b,
      selectedModelCoefficients x d S hS hn D7 (D7.native.targetChart a)
        (D7.native.arrow a z) (fderiv ℝ (D7.native.arrow a) z w) (M.transition a z b) =
      M.transition a z (selectedModelCoefficients x d S hS hn D7 (D7.native.sourceChart a) z w b) -
        fderiv ℝ (fun y => (M.transition a y).toContinuousLinearEquiv.toContinuousLinearMap) z w b := by
    intro w b
    rw [← GG29Construction.arrowDerivative_eq_fderiv D7.native a z hz]
    exact hC a z hz w b
  rw [hd]
  exact conjugateCoefficients_change
    (selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.sourceChart a))
    (selectedCoordinates x d n S hS hAb anchor hn D7 (D7.native.targetChart a))
    _ _ _ _ z
    (((M.smooth a).contDiffAt ((D7.native.arrowDomain_open a).mem_nhds hz)).differentiableAt (by simp))
    hm v T

theorem selected_native_coefficient_forward
    (hC : GG28Construction.NativeModelBundle.CoefficientLaw D7.native D7.laws
      (fun i g => originalChartNativeDeck x d n S anchor hn D7.charts.beta
        (D7.charts.finite.index i) g) M (selectedModelCoefficients x d S hS hn D7))
    (a : D7.native.Arrow) (z : E4) (hz : z ∈ D7.native.arrowDomain a)
    (v : E4) (T : selectedFibre x d n S hS hAb anchor hn D7 (D7.native.sourceChart a)) :
    (M.native hS hAb).transition a z
      (selectedCoefficients x d S hS hAb anchor hn D7 (D7.native.sourceChart a) z v T) =
    fderiv ℝ (fun y => ((M.native hS hAb).transition a y).toContinuousLinearMap) z v T +
      selectedCoefficients x d S hS hAb anchor hn D7 (D7.native.targetChart a)
        (D7.native.arrow a z) (D7.native.derivative a z v) ((M.native hS hAb).transition a z T) := by
  rw [selected_native_coefficient_change x d S hS hAb anchor hn D7 M hC a z hz v T]
  abel

/-- The literal finite deck law follows from the actual deck arrow. Its
fibre derivative is zero because its value is the original constant rho. -/
theorem selected_native_coefficient_deck
    (hC : GG28Construction.NativeModelBundle.CoefficientLaw D7.native D7.laws
      (fun i g => originalChartNativeDeck x d n S anchor hn D7.charts.beta
        (D7.charts.finite.index i) g) M (selectedModelCoefficients x d S hS hn D7))
    (i : D7.native.Chart) (k : ZMod (D7.native.order i)) (z : E4) (hz : z ∈ D7.native.domain i)
    (v : E4) (T : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoefficients x d S hS hAb anchor hn D7 i (D7.native.deck i k z)
      (D7.native.deckDerivative i k z v) ((M.native hS hAb).deck i k T) =
    (M.native hS hAb).deck i k (selectedCoefficients x d S hS hAb anchor hn D7 i z v T) := by
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  rw [selectedCoefficients_read, ModelBundle.native_deck_read, ModelBundle.native_deck_read,
    selectedCoefficients_read]
  exact M.coefficient_deck (selectedModelCoefficients x d S hS hn D7) hC i k z hz v _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
