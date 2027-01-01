import GP041075ActualQuotientChartV2
import P019ClockCore
import P019NormalIncomingCalibration
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockQuotient
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer

open SourceCapNativeTubeDiffeomorph SourceActualCapLocalNativeTube
open P019Clock
open KnotHolonomy.Dots.Development.ReferenceConnection

open SourceCapNativeReferenceOrientation SourceActualCapNormalComplement
open SourceActualCapRelativeNormalMap

def outgoingPoint (z : outgoingParameterOpen x d) : capAttachmentBall x d :=
  ⟨(sourceCap x d).map z.val, z.property⟩

theorem outgoingPoint_inclusion (z : outgoingParameterOpen x d) :
    (pushedOutgoingToFull x d S.completion z).val =
      outgoingInclusion x d S.completion (outgoingPoint x d z) := rfl


/-- The derivative of the ordinary physical outgoing inclusion is invertible. -/
def outgoingPieceTangent (z : outgoingParameterOpen x d) : V4 ≃L[ℝ] V4 := by
  let L : V4 →L[ℝ] V4 :=
    mfderiv I4 I4 (outgoingInclusion x d S.completion) (outgoingPoint x d z)
  have hL : Bijective L := GP041071.openPiece_mfderiv_bijective
    (outgoingInclusion_open x d S.completion)
    (outgoingPieceDiffeomorph x d S.completion (GP031044Record.actual_same_completion x d n S))
    (fun _ => rfl) (outgoingPoint x d z)
  exact (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

/-- The open surface parameter inclusion has its actual invertible derivative. -/
def outgoingSurfaceParameterTangent (z : outgoingParameterOpen x d) : V2 ≃L[ℝ] V2 := by
  let A := mfderiv boundaryModel boundaryModel
    (Subtype.val : outgoingParameterOpen x d → CapSurface x) z
  have hi : Injective A :=
    (IsSmoothEmbedding.of_opens (n := ∞) (outgoingParameterOpen x d)).isImmersion.mfderiv_injective (by simp) z
  have hb : Bijective A := ⟨hi, LinearMap.surjective_of_injective hi⟩
  exact (LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv

/-- The original ordinary native tube differential, transported into the same X. -/
def outgoingOrdinaryTangent (z : outgoingParameterOpen x d) :
    (V2 × V2) ≃L[ℝ] V4 :=
  ((outgoingSurfaceParameterTangent x d z).prodCongr (ContinuousLinearEquiv.refl ℝ V2)).trans
    ((capNativeReferenceEquiv x d z.val).trans (outgoingPieceTangent x d n S z))

/-- Restricting the original cap immersion to its open physical cap does not
change its derivative. -/
theorem outgoingPoint_derivative (z : outgoingParameterOpen x d) :
    mfderiv boundaryModel I4 (outgoingPoint x d) z =
      (mfderiv boundaryModel I4 (sourceCap x d).map z.val).comp
        (mfderiv boundaryModel boundaryModel
          (Subtype.val : outgoingParameterOpen x d → CapSurface x) z) := by
  have hf : ContMDiff boundaryModel I4 ∞ (outgoingPoint x d) := outgoingParameterToCap_smooth x d
  have h₁ := mfderiv_comp z (((sourceCap x d).map.contMDiff z.val).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp z ((contMDiff_subtype_val (n := ∞) (outgoingPoint x d z)).mdifferentiableAt (by simp))
    ((hf z).mdifferentiableAt (by simp))
  rw [openInclusion_mfderiv_eq_id] at h₂
  change mfderiv boundaryModel I4
    ((Subtype.val : capAttachmentBall x d → V4) ∘ outgoingPoint x d) z = _ at h₁
  rw [h₂] at h₁
  ext v
  exact congrArg (fun L => L v) h₁

/-- Horizontal vectors of the original ordinary tube are exactly the cap tangent. -/
theorem outgoingOrdinaryTangent_horizontal (z : outgoingParameterOpen x d) (v : V2) :
    outgoingOrdinaryTangent x d n S z (v, 0) =
      mfderiv boundaryModel I4
        (fun q => (pushedOutgoingToFull x d S.completion q).val) z v := by
  have sf := outgoingParameterToCap_smooth x d
  have sg : ContMDiff I4 I4 ∞ (outgoingInclusion x d S.completion) := by
    exact contMDiff_subtype_val.comp
      (outgoingPieceDiffeomorph x d S.completion (GP031044Record.actual_same_completion x d n S)).contMDiff
  have hc := mfderiv_comp z ((sg _).mdifferentiableAt (by simp)) ((sf z).mdifferentiableAt (by simp))
  change outgoingPieceTangent x d n S z
    (capNativeReferenceEquiv x d z.val (outgoingSurfaceParameterTangent x d z v, 0)) = _
  rw [capNativeReferenceEquiv_apply]
  simp only [map_zero, add_zero]
  change mfderiv I4 I4 (outgoingInclusion x d S.completion) (outgoingPoint x d z)
    ((mfderiv boundaryModel I4 (sourceCap x d).map z.val).comp
      (mfderiv boundaryModel boundaryModel
        (Subtype.val : outgoingParameterOpen x d → CapSurface x) z) v) = _
  rw [← outgoingPoint_derivative x d z]
  change _ = mfderiv boundaryModel I4
    ((outgoingInclusion x d S.completion) ∘ outgoingParameterToCap x d) z v
  rw [hc]
  rfl

/-- The subspace used in the literal physical quotient is precisely the
horizontal range of the actual ordinary outgoing tube differential. -/
theorem actual_outgoing_tangent_plane (z : outgoingParameterOpen x d) :
    actualTangentPlane x d n S (pushedOutgoingToFull x d S.completion z) =
      ((outgoingOrdinaryTangent x d n S z).toLinearMap.comp
        (LinearMap.inl ℝ V2 V2)).range := by
  let P0 := GP031044Record.actual_same_completion x d n S
  have sj := originalSigma_inclusion_smooth x d S.completion P0
  have sf := outgoingInSigma_smooth x d S.completion P0
  have sur := ((actualBranch_bijective x d S.completion P0).1 z).2
  have hc := mfderiv_comp z ((sj _).mdifferentiableAt (by simp)) ((sf z).mdifferentiableAt (by simp))
  have hr : (mfderiv boundaryModel I4
      (fun q => (pushedOutgoingToFull x d S.completion q).val) z).toLinearMap.range =
      actualTangentPlane x d n S (pushedOutgoingToFull x d S.completion z) := by
    change (mfderiv boundaryModel I4
      ((Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) ∘
        pushedOutgoingToFull x d S.completion) z).toLinearMap.range = _
    rw [hc]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨mfderiv boundaryModel I2 (pushedOutgoingToFull x d S.completion) z w, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := sur w
      exact ⟨a, rfl⟩
  rw [← hr]
  congr 1
  ext v
  exact (outgoingOrdinaryTangent_horizontal x d n S z v).symm

/-- Physical normal readout of the *ordinary* native tube at the cap axis. -/
def outgoingPhysicalNormalReadout (z : outgoingParameterOpen x d) : V4 →L[ℝ] ℂ :=
  normalComplexCLM.comp
    ((ContinuousLinearMap.snd ℝ V2 V2).comp
      (outgoingOrdinaryTangent x d n S z).symm.toContinuousLinearMap)

theorem outgoingPhysicalNormalReadout_kernel (z : outgoingParameterOpen x d) :
    (outgoingPhysicalNormalReadout x d n S z).toLinearMap.ker =
      actualTangentPlane x d n S (pushedOutgoingToFull x d S.completion z) := by
  rw [actual_outgoing_tangent_plane]
  let L := outgoingOrdinaryTangent x d n S z
  ext v
  change normalComplexCLM (L.symm v).2 = 0 ↔ ∃ w, L (w, 0) = v
  constructor
  · intro h
    have hz : (L.symm v).2 = 0 := by
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      exact h.trans (map_zero _).symm
    refine ⟨(L.symm v).1, ?_⟩
    have he : ((L.symm v).1, (0 : V2)) = L.symm v := Prod.ext rfl hz.symm
    rw [he]
    exact L.apply_symm_apply v
  · rintro ⟨w, rfl⟩
    rw [L.symm_apply_apply]
    exact map_zero _

theorem outgoingPhysicalNormalReadout_surjective (z : outgoingParameterOpen x d) :
    Surjective (outgoingPhysicalNormalReadout x d n S z) := by
  intro w
  refine ⟨outgoingOrdinaryTangent x d n S z (0, Complex.orthonormalBasisOneI.repr w), ?_⟩
  change normalComplexCLM
    (((outgoingOrdinaryTangent x d n S z).symm
      (outgoingOrdinaryTangent x d n S z (0, Complex.orthonormalBasisOneI.repr w))).2) = w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply w

/-- Literal E4/range(d inclusion), with its actual ordinary outgoing native clock. -/
def outgoingNormalQuotientEquiv (z : outgoingParameterOpen x d) :
    physicalNormalFiber x d n S (pushedOutgoingToFull x d S.completion z) ≃ₗ[ℝ] ℂ :=
  (Submodule.quotEquivOfEq _ _ (outgoingPhysicalNormalReadout_kernel x d n S z).symm).trans
    (LinearMap.quotKerEquivOfSurjective (outgoingPhysicalNormalReadout x d n S z).toLinearMap
      (outgoingPhysicalNormalReadout_surjective x d n S z))

theorem outgoingNormalQuotientEquiv_projection (z : outgoingParameterOpen x d) (v : V4) :
    outgoingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) =
      outgoingPhysicalNormalReadout x d n S z v := rfl

/-- Lift obtained from the actual zero-section differential of the same native tube. -/
def outgoingNormalFrameLift (z : outgoingParameterOpen x d) (w : ℂ) : V4 :=
  outgoingOrdinaryTangent x d n S z (0, Complex.orthonormalBasisOneI.repr w)

theorem outgoingNormalFrameLift_coordinate (z : outgoingParameterOpen x d) (w : ℂ) :
    outgoingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
        (outgoingNormalFrameLift x d n S z w)) = w := by
  rw [outgoingNormalQuotientEquiv_projection]
  change normalComplexCLM
    (((outgoingOrdinaryTangent x d n S z).symm
      (outgoingOrdinaryTangent x d n S z (0, Complex.orthonormalBasisOneI.repr w))).2) = w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply w

def outgoingClockQuotientBasis (z : outgoingParameterOpen x d) :
    Module.Basis (Fin 2) ℝ (physicalNormalFiber x d n S (pushedOutgoingToFull x d S.completion z)) :=
  Complex.orthonormalBasisOneI.toBasis.map (outgoingNormalQuotientEquiv x d n S z).symm

theorem outgoingClockQuotientBasis_lifts (z : outgoingParameterOpen x d) (i : Fin 2) :
    physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
      (outgoingNormalFrameLift x d n S z (Complex.orthonormalBasisOneI i)) =
      outgoingClockQuotientBasis x d n S z i := by
  apply (outgoingNormalQuotientEquiv x d n S z).injective
  rw [outgoingNormalFrameLift_coordinate]
  simp [outgoingClockQuotientBasis]

/-- Pointwise equality with the actual ordinary native tube, before any quotient. -/
theorem original_ordinary_tube_value (p : CapSurface x) (a : CapFullChartDomain x d p) :
    (capLocalNativeTube x d p a).val = capNativeAmbientFunction x d (a.1.val, a.2.val) := rfl

/-- The quotient lift is the derivative of the ordinary tube followed by the
original physical cap inclusion; the branched projection is never differentiated at its axis. -/
theorem outgoingNormalFrameLift_ordinary_derivative (z : outgoingParameterOpen x d) (w : ℂ) :
    outgoingNormalFrameLift x d n S z w =
      outgoingPieceTangent x d n S z
        (mfderiv SourceCapHalfspaceModel.NativeCapProductModel I4
          (capNativeAmbientFunction x d) (z.val, 0)
          (0, Complex.orthonormalBasisOneI.repr w)) := by
  rw [capNativeAmbientFunction_mfderiv_axis]
  change outgoingPieceTangent x d n S z
    (capNativeReferenceEquiv x d z.val
      (outgoingSurfaceParameterTangent x d z 0, Complex.orthonormalBasisOneI.repr w)) = _
  rw [map_zero]
  rfl

#print axioms outgoingOrdinaryTangent_horizontal
#print axioms actual_outgoing_tangent_plane
#print axioms outgoingNormalQuotientEquiv_projection
#print axioms outgoingClockQuotientBasis_lifts
#print axioms original_ordinary_tube_value
#print axioms outgoingNormalFrameLift_ordinary_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockQuotient
