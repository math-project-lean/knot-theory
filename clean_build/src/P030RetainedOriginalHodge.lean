import P030RetainedOriginalOrientation

/-! Read back the original hodgeAt at the genuine original cover point.
The same original colour fibre and both actual covering tangent slots are
transported into the unchanged D7/D8 selected native fibre. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction P030Original
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open ASDNormalConventions ASDCharacteristicNumbers

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "e" => selectedBasis x d n S hn Q.D7

/-- The genuine original retained fibre isometry followed by the actual
selected GG28 coordinates, with their existing normalization unchanged. -/
def retainedOriginalFibreReadout (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z) ≃ₗᵢ[ℝ] F i :=
  ((S.atlas.charts p).fiberIsometry z).trans
    (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).symm

/-- Actual two-slot pullback: the complete native chart gauge, the true
covering tangent, and the same original colour fibre all appear literally. -/
def retainedOriginalTwoForm (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)) :
    NativeAlternating 4 2 (F i) :=
  (retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (A.compContinuousLinearMap
      ((coverTangent n (S.atlas.charts p).chart z).comp
        (retained950NativeGauge (retained984Weight x d n S p a.val)).symm.toContinuousLinearMap))

theorem retainedOriginalTwoForm_true_slots (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z))
    (v : Fin 2 → E4) :
    retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A v =
      retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z
        (A (fun j => coverTangent n (S.atlas.charts p).chart z
          ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm (v j)))) := rfl

private theorem retainedOriginalTwoForm_coefficients (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)) :
    actualTwoFormFrameCoefficient
      (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A) e =
      fun k => retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z
        (actualTwoFormFrameCoefficient A
          (retainedOriginalPhysicalBasis x d n S hS p a z) k) := by
  funext k
  unfold actualTwoFormFrameCoefficient
  rw [retainedOriginalTwoForm_true_slots]
  apply congrArg (retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z)
  apply congrArg (fun w => A w)
  funext j
  fin_cases j <;> rfl

/-- The actual selected star is precisely the pullback of the original
hodgeAt at its genuine original point. The orientation comparison is the
proved retained ambient-volume calculation, never a compatibility premise. -/
theorem retained_exact_original_hodgeAt
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i (L z.val)
      (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A) =
    retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z
      (hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) A) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  let B := retainedOriginalPhysicalBasis x d n S hS p a z
  let G := metricGram e (Q.D8.metric.tensor i (L z.val))
  have hG : (actualMetricBilinear S.metricData.metric
      (coverPoint n (S.atlas.charts p).chart z)).toMatrix B = G := by
    rw [retainedD8Gram_eq_actualPhysical x d n S hS anchor hn Q i p a hi z]
    ext j k
    simp only [G, P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply,
      retainedD8Gram, Matrix.of_apply, selectedBasis, OrthonormalBasis.coe_toBasis]
    rfl
  have hOld : actualTwoFormFrameCoefficient
      (hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) A) B =
      inverseGramHodge G (actualTwoFormFrameCoefficient A B) := by
    rw [nativeHodgeAt_basisCoefficients, nativeHodgeBasisVolume_eq_signedDensity, hG]
    rw [retainedOriginalPhysicalOrientationSign x d n S hS hn anchor Q i p a hi z hz]
    simp only [one_mul]
    rfl
  suffices hc : actualTwoFormFrameCoefficient
      ((originalSelectedHodge x d n S hS hAb anchor hn Q).star i (L z.val)
        (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A)) e =
      actualTwoFormFrameCoefficient
        (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z
          (hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) A)) e by
    apply twoForm_eq_of_six_frame_values e
    exact fun k => congrFun hc k
  change actualTwoFormFrameCoefficient
    (selectedStar x d n S hn Q.g Q.D7 Q.D8 F i (L z.val)
      (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A)) e = _
  rw [selectedStar_coefficients]
  change inverseGramHodge G (actualTwoFormFrameCoefficient
    (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A) e) = _
  rw [retainedOriginalTwoForm_coefficients]
  rw [retainedOriginalTwoForm_coefficients, hOld]
  exact inverseGramHodge_map
    (retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z).toContinuousLinearEquiv.toContinuousLinearMap
    G (actualTwoFormFrameCoefficient A B)

#print axioms retainedOriginalFibreReadout
#print axioms retainedOriginalTwoForm
#print axioms retainedOriginalTwoForm_true_slots
#print axioms retained_exact_original_hodgeAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
