import KnotHolonomy.ContractRevision20261111.SourceActualCapSelectedOverlapHodge001

/-! Actual ordinary cap Hodge objects for the SAME selected cap metrics.
The outgoing physical cap orientation is reversed, and the incoming unit
ball has its physical positive orientation. Both are literal ambient
four-volume pullbacks by actual open inclusions, hence nonzero at EVERY
ordinary cap point. No overlap sign comparison with the original manifold
is assumed or claimed here. That actual comparison is a separate theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
set_option linter.style.haveILetI false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint FloerObjects
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open SourceMetricHodgeNaturality
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualCapOrdinaryMetric001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricMeasure013 SourceActualCapSelectedOverlapHodge001

/-- The original actual physical ambient four-volume is nonzero. -/
theorem actualPhysicalFourVolume_nonzero : physicalFourVolume ≠ 0 := by
  intro h
  have hv := congrArg (fun A : E4 [⋀^Fin 4]→L[ℝ] ℝ =>
    A (EuclideanSpace.basisFun (Fin 4) ℝ)) h
  change physicalFourVolume (EuclideanSpace.basisFun (Fin 4) ℝ) = 0 at hv
  have hm : (fun i j : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ j i) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp [Matrix.one_apply,eq_comm]
  rw [physicalFourVolume_apply,hm,Matrix.det_one] at hv
  exact one_ne_zero hv

theorem actualPhysicalFourVolume_pullback_nonzero (D : E4 ≃L[ℝ] E4) :
    physicalFourVolume.compContinuousLinearMap D.toContinuousLinearMap ≠ 0 := by
  intro h
  apply actualPhysicalFourVolume_nonzero
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun A => A (fun i => D.symm (v i))) h
  change physicalFourVolume (fun i => D (D.symm (v i))) = 0 at hv
  change physicalFourVolume v = 0
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualOutgoingOrdinaryAmbientDerivative (p : outgoingComplementOpen x d) :
    TangentSpace (𝓡 4) p ≃L[ℝ] E4 :=
  let L := mfderiv (𝓡 4) 𝓘(ℝ,E4) (fun q : outgoingComplementOpen x d => q.val.val) p
  let hi := actualOutgoingAmbientPoint_derivative_injective x d p
  (LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

theorem actualOutgoingOrdinaryAmbientDerivative_coe (p : outgoingComplementOpen x d) :
    (actualOutgoingOrdinaryAmbientDerivative x d p).toContinuousLinearMap =
      mfderiv (𝓡 4) 𝓘(ℝ,E4) (fun q : outgoingComplementOpen x d => q.val.val) p := rfl

def actualOutgoingOrdinarySignedOrientation (p : outgoingComplementOpen x d) :
    TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ :=
  -(physicalFourVolume.compContinuousLinearMap
    (actualOutgoingOrdinaryAmbientDerivative x d p).toContinuousLinearMap)

theorem actualOutgoingOrdinarySignedOrientation_nonzero (p : outgoingComplementOpen x d) :
    actualOutgoingOrdinarySignedOrientation x d p ≠ 0 :=
  neg_ne_zero.mpr (actualPhysicalFourVolume_pullback_nonzero (actualOutgoingOrdinaryAmbientDerivative x d p))

def actualIncomingOrdinaryAmbientPoint (p : incomingComplementOpen) : E4 := p.val.val

theorem actualIncomingOrdinaryAmbientPoint_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ actualIncomingOrdinaryAmbientPoint :=
  (contMDiff_subtype_val (U := incomingCapBall)).comp
    (contMDiff_subtype_val (U := incomingComplementOpen))

theorem actualIncomingOrdinaryAmbientPoint_derivative_injective (p : incomingComplementOpen) :
    Injective (mfderiv (𝓡 4) 𝓘(ℝ,E4) actualIncomingOrdinaryAmbientPoint p) := by
  have houter := (contMDiff_subtype_val (I := 𝓘(ℝ,E4)) (U := incomingCapBall) (n := ∞))
  have hinner := (contMDiff_subtype_val (I := 𝓡 4) (U := incomingComplementOpen) (n := ∞))
  change Injective (mfderiv (𝓡 4) 𝓘(ℝ,E4)
    ((Subtype.val : incomingCapBall → E4) ∘ (Subtype.val : incomingComplementOpen → incomingCapBall)) p)
  rw [mfderiv_comp p ((houter p.val).mdifferentiableAt (by simp))
    ((hinner p).mdifferentiableAt (by simp))]
  exact ((Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ,E4)) (n := ∞)
    incomingCapBall).isImmersion.mfderiv_injective (by simp) p.val).comp
    ((Manifold.IsSmoothEmbedding.of_opens (I := 𝓡 4) (n := ∞)
      incomingComplementOpen).isImmersion.mfderiv_injective (by simp) p)

def actualIncomingOrdinaryAmbientDerivative (p : incomingComplementOpen) :
    TangentSpace (𝓡 4) p ≃L[ℝ] E4 :=
  let L := mfderiv (𝓡 4) 𝓘(ℝ,E4) actualIncomingOrdinaryAmbientPoint p
  let hi := actualIncomingOrdinaryAmbientPoint_derivative_injective p
  (LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

theorem actualIncomingOrdinaryAmbientDerivative_coe (p : incomingComplementOpen) :
    (actualIncomingOrdinaryAmbientDerivative p).toContinuousLinearMap =
      mfderiv (𝓡 4) 𝓘(ℝ,E4) actualIncomingOrdinaryAmbientPoint p := rfl

def actualIncomingOrdinarySignedOrientation (p : incomingComplementOpen) :
    TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ :=
  physicalFourVolume.compContinuousLinearMap (actualIncomingOrdinaryAmbientDerivative p).toContinuousLinearMap

theorem actualIncomingOrdinarySignedOrientation_nonzero (p : incomingComplementOpen) :
    actualIncomingOrdinarySignedOrientation p ≠ 0 :=
  actualPhysicalFourVolume_pullback_nonzero (actualIncomingOrdinaryAmbientDerivative p)

end KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001
