import P040SigmaProjectedCapPointReadback
import P040SigmaOriginalProductCycle
import P040SigmaPointExt

universe uRaw36

/-! The actual TE06 product representative capped with the named TE07
normalized rank-two class projects to the original positive GP03 Sigma
fundamental class. No cap projection identity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
open P040SigmaModel P040SigmaGlue
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local notation "T" => originalSigmaTube x d n raw
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

theorem originalSigmaProductCycle_point_positive
    (F : TE06OriginalPositiveProduct x d n raw) (p : Y) :
    (TopPair.singularHomologyMap (P040DG06Glue.tubeAmbientPoint Y T p) coeff 4).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 4).hom (originalSigmaProductCycle x d n raw F)) =
      primitivePointOrientation 4 PD04.literalFourClass
        (boxProductChart Y (originalSigmaPositiveChart x d n raw))
        (boxProductChart_mem Y (originalSigmaPositiveChart x d n raw)
          (originalSigmaPositiveChart_mem x d n raw)) (p,p) := by
  have he : tubeToDiagonalPair Y T ≫ supportRestrictPair (diagonalPointSubset Y p) =
      P040DG06Glue.tubeAmbientPoint Y T p := by
    ext <;> rfl
  rw [originalSigmaProductCycle_class]
  rw [←he]
  exact originalSigmaTubeProductClass_positive x d n raw F p

def originalSigmaProjectedCapClass (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) : AbsoluteH Y 2 :=
  projectedRelativeCapClass Y D.delta D.closed
    (originalSigmaProductCycle x d n raw F) (originalSigmaProductRepresentative x d n raw F)
    (originalSigmaProductRepresentative_readback x d n raw F)

theorem originalSigmaProjection_normalization
    (F : TE06OriginalPositiveProduct x d n raw) (D : TE07OriginalNormalizedRankTwo x d n raw) :
    originalSigmaProjectedCapClass x d n raw F D = originalSigmaFundamentalClass x d n raw := by
  apply originalSigma_homology2_ext x d n raw
  intro p
  have h := projectedRelativeCap_point_readback Y (originalSigmaPositiveChart x d n raw)
    (originalSigmaPositiveChart_mem x d n raw) (originalSigmaNormalBox x d n raw)
    D.delta D.closed (originalSigmaProductCycle x d n raw F)
    (originalSigmaProductRepresentative x d n raw F)
    (originalSigmaProductRepresentative_readback x d n raw F)
    (originalSigmaTube_open x d n raw) p (originalSigmaTube_diagonal x d n raw p)
    (originalSigmaProductCycle_point_positive x d n raw F p) (D.normal_class p)
  exact h.trans (originalSigmaFundamentalClass_positive x d n raw p).symm

#print axioms originalSigmaProductCycle_point_positive
#print axioms originalSigmaProjection_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
