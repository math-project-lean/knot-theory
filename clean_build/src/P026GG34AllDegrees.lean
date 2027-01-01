import P026GG29Whole
import P026HodgeLowDegreeTensor
import P026GG34ActualMetricPort

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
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

local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7



open P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
namespace GG29Data
variable {x d S hS hAb anchor hn gcap D7 D8}
  {D28 : GG28Data x d n S hS hAb anchor hn D7}
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
  (D8 : GG08Data x d n S hn gcap D7)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7


/-- Actual GG34 0→4 receiver, with literal GG29 degree-zero transport. -/
theorem actual_GG34_zero_arrow (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a)
    (T : NativeAlternating 4 0 (F (D7.native.sourceChart a))) :
    (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z)).det •
      tensorZeroHodge (selectedBasis x d n S hn D7)
        (D8.metric.tensor (D7.native.targetChart a) (D7.native.arrow a z))
        ((D29.tensor.alternating 0).overlap a z T) =
    D28.native.transition a z
      (tensorZeroHodge (selectedBasis x d n S hn D7) (D8.metric.tensor (D7.native.sourceChart a) z) T) :=
  native_zeroHodge_arrow D7.native D7.laws D8.metric F D28.native (D29.tensor.alternating 0)
    (selectedBasis x d n S hn D7) a z hz T


theorem actual_GG34_zero_deck (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i) (T : NativeAlternating 4 0 (F i)) :
    (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i k z)).det •
      tensorZeroHodge (selectedBasis x d n S hn D7)
        (D8.metric.tensor i (D7.native.deck i k z)) ((D29.tensor.alternating 0).deck i k z T) =
    D28.native.deck i k (tensorZeroHodge (selectedBasis x d n S hn D7) (D8.metric.tensor i z) T) :=
  native_zeroHodge_deck D7.native D7.laws D8.metric F D28.native (D29.tensor.alternating 0)
    (selectedBasis x d n S hn D7) i k z hz T


/-- Actual GG34 1→3 inverse-Gram receiver. The four entries are literal
one-form evaluations, transformed in the oriented contraction basis. -/
theorem actual_GG34_one_arrow (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a)
    (T : NativeAlternating 4 1 (F (D7.native.sourceChart a))) :
    threeFormPullback (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z))
      (tensorOneHodge (selectedBasis x d n S hn D7)
        (D8.metric.tensor (D7.native.targetChart a) (D7.native.arrow a z))
        ((D29.tensor.alternating 1).overlap a z T)) =
      fun j => D28.native.transition a z
        (tensorOneHodge (selectedBasis x d n S hn D7) (D8.metric.tensor (D7.native.sourceChart a) z) T j) :=
  native_oneHodge_arrow D7.native D7.laws D8.metric F D28.native (D29.tensor.alternating 1)
    (selectedBasis x d n S hn D7) a z hz T


theorem actual_GG34_one_deck (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i) (T : NativeAlternating 4 1 (F i)) :
    threeFormPullback (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i k z))
      (tensorOneHodge (selectedBasis x d n S hn D7)
        (D8.metric.tensor i (D7.native.deck i k z)) ((D29.tensor.alternating 1).deck i k z T)) =
      fun j => D28.native.deck i k
        (tensorOneHodge (selectedBasis x d n S hn D7) (D8.metric.tensor i z) T j) :=
  native_oneHodge_deck D7.native D7.laws D8.metric F D28.native (D29.tensor.alternating 1)
    (selectedBasis x d n S hn D7) i k z hz T


/-- The same receiver in degree two uses this exact D29 output as well. -/
theorem actual_GG34_two_arrow (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a)
    (T : NativeAlternating 4 2 (F (D7.native.sourceChart a))) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z))
      (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
        (D8.metric.tensor (D7.native.targetChart a) (D7.native.arrow a z))
        ((D29.tensor.alternating 2).overlap a z T)) =
      fun j => D28.native.transition a z
        (tensorHodgeCoefficients (selectedBasis x d n S hn D7) (D8.metric.tensor (D7.native.sourceChart a) z) T j) :=
  P026Hodge.actual_GG34_arrow x d n S hn gcap D7 D8 F D28.native (D29.tensor.alternating 2) a z hz T


theorem actual_GG34_two_deck (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i) (T : NativeAlternating 4 2 (F i)) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i k z))
      (tensorHodgeCoefficients (selectedBasis x d n S hn D7)
        (D8.metric.tensor i (D7.native.deck i k z)) ((D29.tensor.alternating 2).deck i k z T)) =
      fun j => D28.native.deck i k
        (tensorHodgeCoefficients (selectedBasis x d n S hn D7) (D8.metric.tensor i z) T j) :=
  P026Hodge.actual_GG34_deck x d n S hn gcap D7 D8 F D28.native (D29.tensor.alternating 2) i k z hz T

end GG29Data
#print axioms GG29Data.actual_GG34_zero_arrow
#print axioms GG29Data.actual_GG34_zero_deck
#print axioms GG29Data.actual_GG34_one_arrow
#print axioms GG29Data.actual_GG34_one_deck
#print axioms GG29Data.actual_GG34_two_arrow
#print axioms GG29Data.actual_GG34_two_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306
