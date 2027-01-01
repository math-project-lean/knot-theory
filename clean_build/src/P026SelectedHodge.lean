import P026SelectedDerivative
import P026GG34ActualMetricPort
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7


open P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
variable (M : GG28Construction.ModelBundle x d S anchor hn D7)
local notation "B" => M.native hS hAb

/-- A material invocation of original GG34, using exactly the new actual
GG29 two-form transport, unchanged D7 and literal D8 metric. -/
theorem actual_GG34_arrow (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a)
    (T : NativeAlternating 4 2 (F (D7.native.sourceChart a))) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z))
      (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
        (D8.metric.tensor (D7.native.targetChart a) (D7.native.arrow a z))
        ((exteriorTransport x d S hS hAb anchor hn D7 M 2).overlap a z T)) =
      fun k => (M.native hS hAb).transition a z
        (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
          (D8.metric.tensor (D7.native.sourceChart a) z) T k) :=
  P026Hodge.actual_GG34_arrow x d n S hn gcap D7 D8 F B
    (exteriorTransport x d S hS hAb anchor hn D7 M 2) a z hz T

theorem actual_GG34_deck (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i)
    (T : NativeAlternating 4 2 (F i)) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i k z))
      (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
        (D8.metric.tensor i (D7.native.deck i k z))
        ((exteriorTransport x d S hS hAb anchor hn D7 M 2).deck i k z T)) =
      fun j => (M.native hS hAb).deck i k
        (tensorHodgeCoefficients (selectedBasis x d n S hn D7) (D8.metric.tensor i z) T j) :=
  P026Hodge.actual_GG34_deck x d n S hn gcap D7 D8 F B
    (exteriorTransport x d S hS hAb anchor hn D7 M 2) i k z hz T

theorem actual_GG34_metric :
    D8.metric.tensor = GG08Reentry1034.selected1034Tensor x d n S hn gcap D7 :=
  D8.actualTensor

#print axioms actual_GG34_arrow
#print axioms actual_GG34_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
