import P030IncomingOriginalOrientation
import P030IncomingFullNativeCoefficients
import KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality

/-! Full native incoming signed Hodge coefficients in the genuine old ball
tangent basis and the one original cap initial fibre. The source axis is
included; every tangent differential below belongs to a true smooth chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction
open Geometry.GG02 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingGlobalMetric001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceMetricHodgeNaturality SourceOrientedHodgeModel
open SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "Vcap" => V S hS hAb anchor
local notation "e" => selectedBasis x d n S hn Q.D7

/-- Exact old metric Hodge, with the original positive physical volume,
on the genuine incoming native ball at every selected native point, including
its source axis. Both tangent slots and the cap initial fibre are literal. -/
theorem incoming_full_exact_original_metricHodge
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] Vcap) :
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
      (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A) =
    incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz'
      (metricHodge (incomingGlobalMetric x d S hS hn) (incomingOriginalChart center z)
        (incomingOriginalNativeOrientation (incomingOriginalChart center z)) A) := by
  dsimp only
  apply actualTwoFormFrameCoefficient_injective e
  rw [incoming_full_original_signed_coefficients x d n S hS hAb hn anchor Q i center hi z hz A, incomingOriginalTwoForm_coefficients,
    metricHodge_eq_in_actual_basis _ _ _
      (incomingOriginalNativeOrientation_nonzero center z
        (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz))
      (incomingOriginalNativeBasis center z
        (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz)),
    orientedHodge_coefficients]

theorem incomingOriginalTwoForm_injective
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (z : E4) (hz : z ∈ (incomingOriginalChart center).source) :
    Injective (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz) := by
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro v
  apply (incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i).injective
  have hv := congrArg (fun T => T (fun j => (incomingOriginalTangent center z hz).symm (v j))) h
  simpa only [incomingOriginalTwoForm_true_slots, ContinuousLinearEquiv.apply_symm_apply] using hv

theorem incoming_full_exact_original_selfDual_iff
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] Vcap) :
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
      (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A) =
      incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A ↔
    metricHodge (incomingGlobalMetric x d S hS hn) (incomingOriginalChart center z)
      (incomingOriginalNativeOrientation (incomingOriginalChart center z)) A = A := by
  dsimp only
  rw [incoming_full_exact_original_metricHodge x d n S hS hAb hn anchor Q i center hi z hz A]
  exact (incomingOriginalTwoForm_injective x d n S hS hAb hn anchor Q i center z
    (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz)).eq_iff

#print axioms incoming_full_exact_original_metricHodge
#print axioms incoming_full_exact_original_selfDual_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
