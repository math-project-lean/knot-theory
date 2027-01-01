import P026ActualConsumers
import P026GG34AllDegrees

/-! Material downstream calls on ONE full original P026 output.
These are applications of the actual receiver theorems, with the selected
bundle, tensor transports, reference derivative and curvature substituted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.defProp false
open Set Function MeasureTheory Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P026Connection P026Hodge
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open CovariantSobolev CovariantWeakSobolev ASDDomains
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7

/-- Actual GG34 degree-zero receiver on the same closed P026 output. -/
def actual_GG34_zero (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a)
    (T : NativeAlternating 4 0 (F (Q.D7.native.sourceChart a))) :=
  (P).D29.actual_GG34_zero_arrow Q.D8 a z hz T

/-- Actual GG34 degree-one inverse-Gram receiver on the same output. -/
def actual_GG34_one (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a)
    (T : NativeAlternating 4 1 (F (Q.D7.native.sourceChart a))) :=
  (P).D29.actual_GG34_one_arrow Q.D8 a z hz T

def actual_GG34_zero_deck (i : Q.D7.native.Chart)
    (k : ZMod (Q.D7.native.order i)) (z : E4)
    (hz : z ∈ Q.D7.native.domain i) (T : NativeAlternating 4 0 (F i)) :=
  (P).D29.actual_GG34_zero_deck Q.D8 i k z hz T

def actual_GG34_one_deck (i : Q.D7.native.Chart)
    (k : ZMod (Q.D7.native.order i)) (z : E4)
    (hz : z ∈ Q.D7.native.domain i) (T : NativeAlternating 4 1 (F i)) :=
  (P).D29.actual_GG34_one_deck Q.D8 i k z hz T

def actual_GG34_two_deck (i : Q.D7.native.Chart)
    (k : ZMod (Q.D7.native.order i)) (z : E4)
    (hz : z ∈ Q.D7.native.domain i) (T : NativeAlternating 4 2 (F i)) :=
  (P).D29.actual_GG34_two_deck Q.D8 i k z hz T

/-- L01 cap d is evaluated at the literal target point and true tangent
map of a genuine selected arrow, on the SAME GG30 coefficients. -/
def actual_L01_cap_arrow (f : Q.D7.native.Arrow)
    (hcap : (∃ q, Q.D7.charts.finite.index (Q.D7.native.targetChart f) = .inl q) ∨
      (∃ q, Q.D7.charts.finite.index (Q.D7.native.targetChart f) = .inr (.inl q)))
    (s : E4 → F (Q.D7.native.targetChart f)) (z w : E4)
    (_hz : z ∈ Q.D7.native.arrowDomain f)
    (hs : DifferentiableAt ℝ s (Q.D7.native.arrow f z))
    (out : Fin coefficientDimension) :=
  P026L01.selectedCapCoefficientSlot x d S hS hAb anchor hn Q.D7
    (P).D28.model (P).D30 (Q.D7.native.targetChart f) hcap s
    (Q.D7.native.arrow f z) (Q.D7.native.derivative f z w) hs out

#print axioms actual_GG34_zero
#print axioms actual_GG34_one
#print axioms actual_GG34_zero_deck
#print axioms actual_GG34_one_deck
#print axioms actual_GG34_two_deck
#print axioms actual_L01_cap_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Original
