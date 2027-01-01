import P030IncomingOriginalOrientation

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

theorem incomingOriginalFullGram (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    (actualMetricBilinear (incomingGlobalMetric x d S hS hn) (incomingOriginalChart center z)).toMatrix
      (incomingOriginalNativeBasis center z hz') =
        P026Hodge.metricGram e (Q.D8.metric.tensor i z) := by
  dsimp only
  ext j k
  simp only [P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply]
  exact (incomingOriginalFullMetric_equiv x d n S hS hn anchor Q i center hi z hz (e j) (e k)).symm

def incomingOriginalFibreReadout (i : Q.D7.native.Chart) : Vcap ≃ₗᵢ[ℝ] F i :=
  (initialFrame S hS hAb anchor).symm.trans
    (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).symm

def incomingOriginalTwoForm (i : Q.D7.native.Chart) (center : incomingCapBall)
    (z : E4) (hz : z ∈ (incomingOriginalChart center).source)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] Vcap) :
    NativeAlternating 4 2 (F i) :=
  (incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (A.compContinuousLinearMap (incomingOriginalTangent center z hz).toContinuousLinearMap)

theorem incomingOriginalTwoForm_true_slots (i : Q.D7.native.Chart) (center : incomingCapBall)
    (z : E4) (hz : z ∈ (incomingOriginalChart center).source)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] Vcap)
    (v : Fin 2 → E4) :
    incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz A v =
      incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        (A (fun j => incomingOriginalTangent center z hz (v j))) := rfl

theorem incomingOriginalTwoForm_coefficients (i : Q.D7.native.Chart) (center : incomingCapBall)
    (z : E4) (hz : z ∈ (incomingOriginalChart center).source)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] Vcap) :
    actualTwoFormFrameCoefficient
      (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz A) e =
      fun k => incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        (actualTwoFormFrameCoefficient A (incomingOriginalNativeBasis center z hz) k) := by
  funext k
  unfold actualTwoFormFrameCoefficient
  rw [incomingOriginalTwoForm_true_slots]
  apply congrArg (incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i)
  apply congrArg (fun w => A w)
  funext j
  fin_cases j <;> rfl

/-- The original positive physical volume and original incoming global
metric determine every coefficient of the actual selected star at every
native point. This is the full signed old metric formula, on true fibres. -/
theorem incoming_full_original_signed_coefficients
    (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] Vcap) :
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    let B := incomingOriginalNativeBasis center z hz'
    let G := (actualMetricBilinear (incomingGlobalMetric x d S hS hn)
      (incomingOriginalChart center z)).toMatrix B
    actualTwoFormFrameCoefficient
      ((originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
        (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A)) e =
      fun k => incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        ((nativeScalarOrientationSign
            (incomingOriginalNativeOrientation (incomingOriginalChart center z) B) * Real.sqrt G.det) •
          actualTwoFormCoefficientHodge
            (actualTwoFormCoefficientPullback G⁻¹ (actualTwoFormFrameCoefficient A B)) k) := by
  dsimp only
  rw [incomingOriginalFullGram x d n S hS hn anchor Q i center hi z hz,
    incomingOriginalNativeOrientation_sign]
  simp only [one_mul]
  change actualTwoFormFrameCoefficient
    (selectedStar x d n S hn Q.g Q.D7 Q.D8 F i z
      (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z
        (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz) A)) e = _
  rw [selectedStar_coefficients]
  unfold tensorHodgeCoefficients
  rw [incomingOriginalTwoForm_coefficients]
  exact inverseGramHodge_map
    (incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i).toContinuousLinearEquiv.toContinuousLinearMap
    (P026Hodge.metricGram e (Q.D8.metric.tensor i z))
    (actualTwoFormFrameCoefficient A
      (incomingOriginalNativeBasis center z (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz)))

#print axioms incomingOriginalFullGram
#print axioms incomingOriginalTwoForm_true_slots
#print axioms incoming_full_original_signed_coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
