import P030IncomingOriginalHodge
import KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001

/-! Exact old ordinary incoming Hodge descent on the original regular
locus. The genuine local-cover derivative transports both tangent slots;
its original physical determinant is n and hence positive. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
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
open SourceActualEndHodgeTransport SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
universe u
open SourceActualTwoCapComplement SourceActualIncomingMetricDescent001
open SourceActualIncomingMetricRestriction001 SourceActualIncomingOrdinaryCover001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingBallNative001
open SourceActualIncomingCoverDerivative001 SourceOpenInclusionSmooth001
open KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
open KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001

/-- Actual derivative of the open inclusion of the punctured incoming
ball into its full native ball. -/
def incomingRegularToBall (p : incomingComplementOpen) :
    TangentSpace (𝓡 4) p ≃L[ℝ] TangentSpace (𝓡 4) p.val :=
  (LinearEquiv.ofBijective
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall) p).toLinearMap
    (open_inclusion_derivative_bijective (𝓡 4) incomingComplementOpen p)).toContinuousLinearEquiv

/-- True native-to-old-ordinary derivative, defined only off the real
branch divisor by the literal ordinary local covering. -/
def incomingNativeToOrdinary (n : ℕ) (hn : 0 < n) (p : incomingComplementOpen) :
    TangentSpace (𝓡 4) p.val ≃L[ℝ]
      TangentSpace (𝓡 4) (actualIncomingNativeCapProjection n p) :=
  (incomingRegularToBall p).symm.trans (actualIncomingOrdinaryDerivativeEquiv n hn p)

theorem incomingNativeToOrdinary_original_metric
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0 < n)
    (p : incomingComplementOpen) (v w : TangentSpace (𝓡 4) p.val) :
    (incomingGlobalMetric x d S hS hn).tensor p.val v w =
    (incomingDownstairsMetric x d S hS hn).tensor (actualIncomingNativeCapProjection n p)
      (incomingNativeToOrdinary n hn p v) (incomingNativeToOrdinary n hn p w) := by
  rw [incomingDownstairsMetric_tensor]
  symm
  calc
    _ = incomingUpstairsTensor x d S hn p
        ((incomingRegularToBall p).symm v) ((incomingRegularToBall p).symm w) :=
      incomingDownstairsTensor_actual_pullback x d S hn p _ _
    _ = _ := by
      change (incomingGlobalMetric x d S hS hn).tensor p.val
        (incomingRegularToBall p ((incomingRegularToBall p).symm v))
        (incomingRegularToBall p ((incomingRegularToBall p).symm w)) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The old ambient derivative composed with the actual local-cover
transport is exactly the original C_n derivative on both physical slots. -/
theorem incomingNativeToOrdinary_physical_slots
    (n : ℕ) (hn : 0 < n) (p : incomingComplementOpen)
    (v : TangentSpace (𝓡 4) p.val) :
    actualIncomingOrdinaryAmbientDerivative (actualIncomingNativeCapProjection n p)
      (incomingNativeToOrdinary n hn p v) =
    fderiv ℝ (incomingNativeCover n) p.val.val
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) p.val v) := by
  let C := actualIncomingNativeCapProjection n
  let A := actualIncomingOrdinaryAmbientPoint
  let I := incomingRegularToBall p
  have hA : MDifferentiableAt (𝓡 4) (𝓡 4) A p :=
    actualIncomingOrdinaryAmbientPoint_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hAC : MDifferentiableAt (𝓡 4) (𝓡 4) A (C p) :=
    actualIncomingOrdinaryAmbientPoint_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hC : MDifferentiableAt (𝓡 4) (𝓡 4) C p :=
    (actualIncomingNativeCapProjection_smooth n).contMDiffAt.mdifferentiableAt (by simp)
  have hF := incomingNativeCover_hasFDerivAt n p.val.val (actualIncomingCapNormal_ne_zero p)
  have hchain : (mfderiv (𝓡 4) (𝓡 4) A (C p)).comp
      (mfderiv (𝓡 4) (𝓡 4) C p) =
      (fderiv ℝ (incomingNativeCover n) p.val.val).comp
        (mfderiv (𝓡 4) (𝓡 4) A p) := by
    calc
      _ = mfderiv (𝓡 4) (𝓡 4) (A ∘ C) p := (mfderiv_comp p hAC hC).symm
      _ = mfderiv (𝓡 4) (𝓡 4) (incomingNativeCover n ∘ A) p := rfl
      _ = _ := by
        rw [mfderiv_comp p hF.differentiableAt.mdifferentiableAt hA]
        rw [mfderiv_eq_fderiv]
        rfl
  have hval : (mfderiv (𝓡 4) (𝓡 4) A p) =
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) p.val).comp
        I.toContinuousLinearMap := by
    exact mfderiv_comp p
      ((contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
        (Subtype.val : incomingCapBall → E4)).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
        (Subtype.val : incomingComplementOpen → incomingCapBall)).contMDiffAt.mdifferentiableAt (by simp))
  have hv := congrArg (fun T => T (I.symm v)) hchain
  rw [hval] at hv
  change actualIncomingOrdinaryAmbientDerivative (actualIncomingNativeCapProjection n p)
      (incomingNativeToOrdinary n hn p v) =
    (fderiv ℝ (incomingNativeCover n) p.val.val)
      ((mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) p.val) (I (I.symm v))) at hv
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv

private theorem physicalFourVolume_linear_map (L : E4 →L[ℝ] E4) (v : Fin 4 → E4) :
    KnotHolonomy.Dots.Development.ImmersedCobordism.physicalFourVolume (fun j => L (v j)) =
      L.toLinearMap.det * KnotHolonomy.Dots.Development.ImmersedCobordism.physicalFourVolume v := by
  let A := KnotHolonomy.Dots.Development.ImmersedCobordism.physicalFourVolume
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hA := AlternatingMap.eq_smul_basis_det b A.toAlternatingMap
  have h1 := congrArg (fun T : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => T (L.toLinearMap ∘ v)) hA
  have h2 := congrArg (fun T : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => T v) hA
  change A (fun j => L (v j)) = A b * b.det (L.toLinearMap ∘ v) at h1
  change A v = A b * b.det v at h2
  change A (fun j => L (v j)) = L.toLinearMap.det * A v
  rw [h1, h2, Module.Basis.det_comp]
  ring

theorem incomingNativeToOrdinary_positive_orientation
    (n : ℕ) (hn : 0 < n) (p : incomingComplementOpen)
    (v : Fin 4 → TangentSpace (𝓡 4) p.val) :
    actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p)
      (fun j => incomingNativeToOrdinary n hn p (v j)) =
      (n : ℝ) * incomingOriginalNativeOrientation p.val v := by
  change KnotHolonomy.Dots.Development.ImmersedCobordism.physicalFourVolume
      (fun j => actualIncomingOrdinaryAmbientDerivative (actualIncomingNativeCapProjection n p)
        (incomingNativeToOrdinary n hn p (v j))) = _
  simp only [incomingNativeToOrdinary_physical_slots]
  let w : Fin 4 → E4 := fun j =>
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) p.val (v j)
  have hvol := physicalFourVolume_linear_map (fderiv ℝ (incomingNativeCover n) p.val.val) w
  have hoff : unknotNormalReadout p.val.val ≠ 0 := by
    intro hzero
    exact p.property ((unknotNormalReadout_eq_zero_iff p.val.val).mp hzero)
  rw [incoming909_actual_cover_det n p.val.val hoff] at hvol
  exact hvol

theorem incomingOriginalNativeOrientation_nonzero_of_point (p : incomingCapBall) :
    incomingOriginalNativeOrientation p ≠ 0 := by
  let L := (LinearEquiv.ofBijective
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) p).toLinearMap
    (open_inclusion_derivative_bijective (𝓡 4) incomingCapBall p)).toContinuousLinearEquiv
  exact actualPhysicalFourVolume_pullback_nonzero L

/-- The original positive ordinary incoming metric Hodge pulls back to
the original full-native metric Hodge on the actual regular locus. -/
theorem incoming_regular_exact_original_metricHodge
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0 < n)
    (p : incomingComplementOpen)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : TangentSpace (𝓡 4) (actualIncomingNativeCapProjection n p) [⋀^Fin 2]→L[ℝ] W) :
    metricHodge (incomingGlobalMetric x d S hS hn) p.val (incomingOriginalNativeOrientation p.val)
      (A.compContinuousLinearMap (incomingNativeToOrdinary n hn p).toContinuousLinearMap) =
    (metricHodge (incomingDownstairsMetric x d S hS hn) (actualIncomingNativeCapProjection n p)
      (actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p)) A).compContinuousLinearMap
        (incomingNativeToOrdinary n hn p).toContinuousLinearMap := by
  have ho :
      0 < incomingOriginalNativeOrientation p.val (actualMetricBasis (incomingGlobalMetric x d S hS hn) p.val) ↔
      0 < actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p)
        ((actualMetricBasis (incomingGlobalMetric x d S hS hn) p.val).map
          (incomingNativeToOrdinary n hn p).toLinearEquiv) := by
    change _ ↔ 0 < actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p)
      (fun j => incomingNativeToOrdinary n hn p
        (actualMetricBasis (incomingGlobalMetric x d S hS hn) p.val j))
    rw [incomingNativeToOrdinary_positive_orientation]
    exact (mul_pos_iff_of_pos_left (by exact_mod_cast hn)).symm
  have hid (B : TangentSpace (𝓡 4) p.val [⋀^Fin 2]→L[ℝ] W) :
      (ContinuousLinearMap.id ℝ W).compContinuousAlternatingMap B = B := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  simpa only [hid] using metricHodge_pullback
    (incomingGlobalMetric x d S hS hn) (incomingDownstairsMetric x d S hS hn)
    p.val (actualIncomingNativeCapProjection n p) (incomingNativeToOrdinary n hn p)
    (ContinuousLinearMap.id ℝ W) (incomingOriginalNativeOrientation p.val)
    (actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p))
    (incomingOriginalNativeOrientation_nonzero_of_point p.val)
    (actualIncomingOrdinarySignedOrientation_nonzero _) 
    (incomingNativeToOrdinary_original_metric x d n S hS hn p) ho A

#print axioms incomingNativeToOrdinary_original_metric
#print axioms incomingNativeToOrdinary_physical_slots
#print axioms incomingNativeToOrdinary_positive_orientation
#print axioms incoming_regular_exact_original_metricHodge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
