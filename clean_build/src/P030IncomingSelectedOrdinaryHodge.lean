import P030IncomingOrdinaryMetricHodge

/-! Literal old positive incoming cap Hodge at the actual selected
regular point, with the true native covering derivative in both slots and
the original cap initial fibre. -/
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
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001 SourceActualIncomingMetricDescent001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingBallNative001
open SourceOpenInclusionSmooth001
open KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001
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

theorem incomingOriginalChart_value (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    (incomingOriginalChart center z).val = z :=
  (openInclusionPartialDiffeomorph_apply (𝓡 4) incomingCapBall center
    (incomingOriginalChart center z)).symm.trans ((incomingOriginalChart center).left_inv hz)

/-- The old ordinary upstairs point is forced by the actual selected
regular projection, with its original divisor removed. -/
def incomingSelectedRegularPoint
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    incomingComplementOpen := by
  refine ⟨incomingOriginalChart center z, ?_⟩
  change ¬ ((incomingOriginalChart center z).val 2 = 0 ∧
    (incomingOriginalChart center z).val 3 = 0)
  rw [incomingOriginalChart_value center z
    (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz)]
  intro ha
  have hdom : z ∈ (Q.D7.charts.chart i).domain := by
    simpa only [GG07Data.literal_domain] using hz
  have haxis := Q.D7.charts.axis_exact i z hdom
  unfold GG06Data.axis at haxis
  rw [hi] at haxis
  apply hr
  rw [GG07Data.literal_projection]
  apply haxis.mpr
  exact ha

theorem incomingSelectedRegularPoint_ambient
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr).val.val = z :=
  incomingOriginalChart_value center z
    (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz)

theorem incomingSelectedOrdinaryPoint_projection
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    Q.D7.native.projection i z =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (actualIncomingNativeCapProjection n
          (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)).val :=
  (selectedIncomingLiteral x d n S hn Q i center hi z hz).1

def incomingSelectedOrdinaryTwoForm
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion)
    (A : TangentSpace (𝓡 4)
      (actualIncomingNativeCapProjection n
        (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)) [⋀^Fin 2]→L[ℝ] Vcap) :
    NativeAlternating 4 2 (F i) :=
  incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z
    (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz)
    (A.compContinuousLinearMap
      (incomingNativeToOrdinary n hn
        (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)).toContinuousLinearMap)

theorem incomingSelectedOrdinaryTwoForm_true_slots
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion)
    (A : TangentSpace (𝓡 4)
      (actualIncomingNativeCapProjection n
        (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)) [⋀^Fin 2]→L[ℝ] Vcap)
    (v : Fin 2 → E4) :
    incomingSelectedOrdinaryTwoForm x d n S hS hAb hn anchor Q i center hi z hz hr A v =
      incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        (A (fun j => incomingNativeToOrdinary n hn
          (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)
          (incomingOriginalTangent center z
            (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz) (v j)))) := rfl

/-- Exact old ordinary positive physical metricHodge at the same actual
incoming cap point. The true C_n derivative acts in both tangent slots;
the genuine native initial fibre maps through the original selected frame. -/
theorem incoming_selected_exact_old_ordinary_metricHodge
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion)
    (A : TangentSpace (𝓡 4)
      (actualIncomingNativeCapProjection n
        (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)) [⋀^Fin 2]→L[ℝ] Vcap) :
    let p := incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
      (incomingSelectedOrdinaryTwoForm x d n S hS hAb hn anchor Q i center hi z hz hr A) =
    incomingSelectedOrdinaryTwoForm x d n S hS hAb hn anchor Q i center hi z hz hr
      (metricHodge (incomingDownstairsMetric x d S hS hn) (actualIncomingNativeCapProjection n p)
        (actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p)) A) := by
  dsimp only
  unfold incomingSelectedOrdinaryTwoForm
  rw [incoming_full_exact_original_metricHodge x d n S hS hAb hn anchor Q i center hi z hz]
  exact congrArg
    (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z
      (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz))
    (incoming_regular_exact_original_metricHodge x d n S hS hn
      (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr) A)

#print axioms incomingSelectedOrdinaryTwoForm_true_slots
#print axioms incomingSelectedOrdinaryPoint_projection
#print axioms incoming_selected_exact_old_ordinary_metricHodge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
