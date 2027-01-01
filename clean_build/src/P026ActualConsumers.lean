import P026WholeOriginal
import P026L01Original
import P026GG32WholePorts
import P026GG32Commutator
import P026GG33Ports

/-! Material downstream calls on ONE full original P026 output.
These are applications of the actual receiver theorems, with the selected
bundle, tensor transports, reference derivative and curvature substituted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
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

/-- GG34 receives the actual GG29 alternating transport and exact GG28
fibre map, with the same original GG08 metric and GG07 orientation. -/
def actual_GG34_tensor (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a)
    (T : NativeAlternating 4 2 (F (Q.D7.native.sourceChart a))) :=
  P026Hodge.actual_GG34_arrow x d n S hn Q.g Q.D7 Q.D8 F
    (P).D28.native ((P).D29.tensor.alternating 2) a z hz T

/-- The same receiver is applied to the actual newly constructed curvature,
rather than a freely chosen coefficient array. -/
def actual_GG34_curvature (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a) :=
  (P).D32.actual_GG34_arrow a z hz

def actual_GG34_curvature_deck (i : Q.D7.native.Chart)
    (k : ZMod (Q.D7.native.order i)) (z : E4)
    (hz : z ∈ Q.D7.native.domain i) :=
  (P).D32.actual_GG34_deck i k z hz

/-- The two actual GG31 operators act on the same section and their
commutator is the bracket with exactly this packet's GG32 curvature. -/
def actual_GG31_to_GG32 (i : Q.D7.native.Chart) (s : E4 → F i)
    (hs : ContDiffOn ℝ ∞ s (Q.D7.native.domain i)) (z : E4)
    (hz : z ∈ Q.D7.native.domain i) (v w : E4) :=
  GG32Data.actual_GG31_commutator x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    Q.nu Q.beta Q.mu Q.D11 (P).D28.model (P).D32 (P).D31 i s hs z hz v w

/-- Actual L01 retained coefficient expression at the literal target of
the actual selected arrow, using its true base differential. -/
def actual_L01_retained (f : Q.D7.native.Arrow) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index (Q.D7.native.targetChart f) = .inr (.inr (.inl ⟨p,bp⟩)))
    (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (z w : E4)
    (_hz : z ∈ Q.D7.native.arrowDomain f) :=
  P026L01.selectedRetainedCoefficientSlot x d S hS hAb anchor hn Q.D7
    (P).D28.model (P).D30 (Q.D7.native.targetChart f) p bp hi a T hT
    (Q.D7.native.arrow f z) (Q.D7.native.derivative f z w)

/-- Actual L01 on each original cap is literally the ordinary derivative
in the SAME initial cap fibre coordinates. -/
def actual_L01_cap (i : Q.D7.native.Chart)
    (hcap : (∃ q, Q.D7.charts.finite.index i = .inl q) ∨
      (∃ q, Q.D7.charts.finite.index i = .inr (.inl q)))
    (s : E4 → F i) (z w : E4) (hs : DifferentiableAt ℝ s z)
    (out : Fin coefficientDimension) :=
  P026L01.selectedCapCoefficientSlot x d S hS hAb anchor hn Q.D7
    (P).D28.model (P).D30 i hcap s z w hs out

/-- GG38: exact signed056 matrix, its original lower root, and inverse
readback to the same actual curvature fibre, all on two literal slots. -/
def actual_GG38 (i : Q.D7.native.Chart) (z v w : E4) :=
  And.intro ((P).D32.actual_GG38_matrix i z v w)
    (And.intro ((P).D32.actual_GG38_lower_root i z v w)
      ((P).D32.actual_GG38_original_fibre i z v w))

/-- PH03 receives the proved actual TT fixedness and its positive 2ell
character with the retained original minus-modelMatrix diagonal sign. -/
def actual_PH03_TT (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (k : ℤ) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (haxis : normalProjection
      ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :=
  (P).D33.actual_PH03_TT i p a hi k z hz haxis

/-- PH03 on the oriented NN slot of the SAME actual curvature tensor. -/
def actual_PH03_NN (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (k : ℤ) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (haxis : normalProjection
      ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :=
  (P).D33.actual_PH03_NN i p a hi k z hz haxis

#print axioms actual_GG34_tensor
#print axioms actual_GG34_curvature
#print axioms actual_GG31_to_GG32
#print axioms actual_L01_retained
#print axioms actual_L01_cap
#print axioms actual_GG38
#print axioms actual_PH03_TT
#print axioms actual_PH03_NN
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Original
