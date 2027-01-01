import P026L01Selected
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026L01
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint ASDGeometry FloerObjects ASDConfiguration EndpointIndexContracts
open CovariantSobolev CovariantWeakSobolev ASDDomains
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryConnectionOperator
open P026Connection
open NativeCoverCoordinateDifferential NativeOrbifoldBaseDifferential

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle

open GG28Construction Geometry.GG06.Rescue809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.OriginalFrame809 Geometry.GG02.NormalizedFamily809
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7

open Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

theorem selectedCapCoefficientSlot (M : GG28Construction.ModelBundle x d S anchor hn D7)
    (D30 : GG30Data x d n S hS hAb anchor hn D7 M) (i : D7.native.Chart)
    (hcap : (∃ q, D7.charts.finite.index i = .inl q) ∨
      (∃ q, D7.charts.finite.index i = .inr (.inl q)))
    (s : E4 → F i) (z w : E4) (hs : DifferentiableAt ℝ s z) (out : Fin coefficientDimension) :
    coefficientBasis.repr (e i (localDerivative (D30.coefficients i) s z w)) out =
      fderiv ℝ (fun y => coefficientBasis.repr (e i (s y)) out) z w := by
  have hc : D30.coefficients i = 0 := by
    rw [D30.prescribed]
    rcases hcap with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact P026SelectedDerivative.outgoing_coefficient_zero x d S hS hAb anchor hn D7 i q hq
    · exact P026SelectedDerivative.incoming_coefficient_zero x d S hS hAb anchor hn D7 i q hq
  rw [hc, localDerivative_zero]
  let L : F i →L[ℝ] ℝ := (coefficientBasis.coord out).toContinuousLinearMap.comp
    (e i).toContinuousLinearEquiv.toContinuousLinearMap
  exact (congrArg (fun D : E4 →L[ℝ] ℝ => D w) (L.hasFDerivAt.comp z hs.hasFDerivAt).fderiv).symm

open ASDCharacteristicNumbers SourceCapBranchedCarrier ASDNormalConventions
variable [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g D7.charts.beta)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

/-- Actual L01 call with the completely constructed GG30 output, at the
literal target of a genuine fixed GG07 arrow and its true differential. -/
def actualRetainedArrow (f : D7.native.Arrow) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index (D7.native.targetChart f) = .inr (.inr (.inl ⟨p,bp⟩)))
    (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (z w : E4)
    (_hz : z ∈ D7.native.arrowDomain f) :=
  selectedRetainedCoefficientSlot x d S hS hAb anchor hn D7
    (P026ActualBundle.model D7 g D5 hS hAb pos anchor hR D20)
    (GG30Data.ofOriginal D7 g D5 hS hAb pos anchor hR D20)
    (D7.native.targetChart f) p bp hi a T hT (D7.native.arrow f z) (D7.native.derivative f z w)

/-- Actual L01 cap call on the SAME constructed selected coefficient family
and SAME original cap initial fibre coordinates. -/
def actualCap (i : D7.native.Chart)
    (hcap : (∃ q, D7.charts.finite.index i = .inl q) ∨
      (∃ q, D7.charts.finite.index i = .inr (.inl q)))
    (s : E4 → F i) (z w : E4) (hs : DifferentiableAt ℝ s z) (out : Fin coefficientDimension) :=
  selectedCapCoefficientSlot x d S hS hAb anchor hn D7
    (P026ActualBundle.model D7 g D5 hS hAb pos anchor hR D20)
    (GG30Data.ofOriginal D7 g D5 hS hAb pos anchor hR D20)
    i hcap s z w hs out

#print axioms actualRetainedArrow
#print axioms actualCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026L01
