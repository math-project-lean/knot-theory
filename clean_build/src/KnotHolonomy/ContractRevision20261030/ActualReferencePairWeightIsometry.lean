import KnotHolonomy.ContractRevision20261030.ActualReferenceWeightReadoutIdentities
import KnotHolonomy.ContractRevision20261030.ReferenceReadoutClosureIsometry
import KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEstimate
import Mathlib.Analysis.Normed.Operator.Compact.Basic

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Explicit isometry transport for the SAME original reference pair space
when only the analytic delta/weight fields are replaced. All source,
genuine target, physical zero jets and norms are retained. Each proof
uses the preceding small readout equality instead of asking the kernel
to normalize two complete closed pair-space operators at once.

The final compactness implication has the original consumer's hypothesis
and conclusion. No compactness hypothesis is added to the final contract:
the previously verified actual compact-middle theorem supplies that
intermediate premise. No closed-range/Fredholm result is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairWeightIsometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualOriginalLowerClosure ActualReferencePairClosure ActualReferencePairGlobalEstimate
open ActualReferenceWeightReadoutIdentities ReferenceReadoutClosureIsometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualReferencePairAmbientWeightEquiv
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) :
    actualReferencePairAmbient (withWeight S delta phi) ≃ₗᵢ[ℝ] actualReferencePairAmbient S :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (OriginalTensorSobolevModule S 1 0))
    (actualAuxiliaryTargetWeightEquiv S delta phi)

theorem actualReferencePairAmbientWeightEquiv_value
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (z : actualReferencePairAmbient (withWeight S delta phi)) :
    (actualReferencePairAmbientWeightEquiv S delta phi z).ofLp =
      (z.ofLp.1,actualAuxiliaryTargetWeightEquiv S delta phi z.ofLp.2) := rfl

theorem actualReferenceHighPairMap_apply_literal
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualGraphSource S) :
    actualReferenceHighPairMap S D0 x =
      WithLp.toLp 2 (actualReferenceSourceZeroReadout S x,actualHighToBaseTarget S (D0 x)) := rfl

theorem actualReferenceHighPairMap_withWeight_intertwines
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualGraphSource S) :
    actualReferencePairAmbientWeightEquiv S delta phi
      (actualReferenceHighPairMap (withWeight S delta phi) D0 x) =
        actualReferenceHighPairMap S D0 x := by
  calc
    _ = actualReferencePairAmbientWeightEquiv S delta phi
        (WithLp.toLp 2 (actualReferenceSourceZeroReadout (withWeight S delta phi) x,
          actualHighToBaseTarget (withWeight S delta phi) (D0 x))) :=
      congrArg (actualReferencePairAmbientWeightEquiv S delta phi)
        (actualReferenceHighPairMap_apply_literal (withWeight S delta phi) D0 x)
    _ = WithLp.toLp 2 (actualReferenceSourceZeroReadout S x,actualHighToBaseTarget S (D0 x)) := by
      apply WithLp.ofLp_injective 2
      rw [actualReferencePairAmbientWeightEquiv_value]
      change (actualReferenceSourceZeroReadout (withWeight S delta phi) x,
        actualAuxiliaryTargetWeightEquiv S delta phi
          (actualHighToBaseTarget (withWeight S delta phi) (D0 x))) =
        (actualReferenceSourceZeroReadout S x,actualHighToBaseTarget S (D0 x))
      apply Prod.ext
      · exact congrArg (fun L => L x) (actualReferenceSourceZeroReadout_withWeight S delta phi)
      · exact actualHighToBaseTarget_withWeight_intertwines S delta phi (D0 x)
    _ = _ := (actualReferenceHighPairMap_apply_literal S D0 x).symm

/-- Range closure is transported by its actual ambient isometry. The
two pair-space carrier definitions are never identified by `rfl`. -/
def actualReferencePairWeightEquiv
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace (withWeight S delta phi) D0 ≃ₗᵢ[ℝ] actualReferencePairSpace S D0 :=
  readoutClosureIsometry (actualReferencePairAmbientWeightEquiv S delta phi)
    (actualReferenceHighPairMap (withWeight S delta phi) D0)
    (actualReferenceHighPairMap S D0)
    (actualReferenceHighPairMap_withWeight_intertwines S delta phi D0)

theorem actualReferencePairWeightEquiv_value
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace (withWeight S delta phi) D0) :
    (actualReferencePairWeightEquiv S delta phi D0 x).val =
      actualReferencePairAmbientWeightEquiv S delta phi x.val :=
  readoutClosureIsometry_value (actualReferencePairAmbientWeightEquiv S delta phi)
    (actualReferenceHighPairMap (withWeight S delta phi) D0)
    (actualReferenceHighPairMap S D0)
    (actualReferenceHighPairMap_withWeight_intertwines S delta phi D0) x

theorem actualReferencePairWeightEquiv_source_value
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace (withWeight S delta phi) D0) :
    actualReferencePairValue S D0 (actualReferencePairWeightEquiv S delta phi D0 x) =
      actualReferencePairValue (withWeight S delta phi) D0 x := by
  change (actualReferencePairWeightEquiv S delta phi D0 x).val.ofLp.1 = x.val.ofLp.1
  rw [actualReferencePairWeightEquiv_value]
  exact congrArg Prod.fst (actualReferencePairAmbientWeightEquiv_value S delta phi x.val)

/-- The original compact-middle observation commutes pointwise with
the inverse isometry, by the two actual zero-jet identities. -/
theorem actualReferencePairMiddleReadout_withWeight_intertwines
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) :
    actualReferencePairMiddleReadout (withWeight S delta phi) D0
      ((actualReferencePairWeightEquiv S delta phi D0).symm x) =
        actualReferencePairMiddleReadout S D0 x := by
  let e := actualReferencePairWeightEquiv S delta phi D0
  have hv := actualReferencePairWeightEquiv_source_value S delta phi D0 (e.symm x)
  change actualReferencePairValue S D0 (e (e.symm x)) =
    actualReferencePairValue (withWeight S delta phi) D0 (e.symm x) at hv
  rw [e.apply_symm_apply] at hv
  change actualPhysicalJetRestrict (withWeight S delta phi) 1 0 0
      (actualBracketInterior S 4)
      (actualReferencePairValue (withWeight S delta phi) D0 (e.symm x)) =
    actualPhysicalJetRestrict S 1 0 0 (actualBracketInterior S 4)
      (actualReferencePairValue S D0 x)
  rw [actualPhysicalJetRestrict_withWeight_apply]
  exact congrArg (actualPhysicalJetRestrict S 1 0 0 (actualBracketInterior S 4)) hv.symm

/-- The unchanged original compactness consumer, proved through an
explicit isometry rather than conversion of the entire pair-space map. -/
theorem actualPairMiddleReadout_compact_withWeight (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (h : IsCompactOperator (actualReferencePairMiddleReadout (withWeight S delta phi) D0)) :
    IsCompactOperator (actualReferencePairMiddleReadout S D0) := by
  let e := actualReferencePairWeightEquiv S delta phi D0
  have hc := h.comp_clm e.symm.toLinearIsometry.toContinuousLinearMap
  change IsCompactOperator (fun x : actualReferencePairSpace S D0 =>
    actualReferencePairMiddleReadout (withWeight S delta phi) D0 (e.symm x)) at hc
  have heq : (fun x : actualReferencePairSpace S D0 =>
      actualReferencePairMiddleReadout (withWeight S delta phi) D0 (e.symm x)) =
        (fun x : actualReferencePairSpace S D0 => actualReferencePairMiddleReadout S D0 x) :=
    funext (actualReferencePairMiddleReadout_withWeight_intertwines S delta phi D0)
  rw [heq] at hc
  exact hc

#print axioms actualReferenceHighPairMap_withWeight_intertwines
#print axioms actualReferencePairWeightEquiv_value
#print axioms actualReferencePairWeightEquiv_source_value
#print axioms actualReferencePairMiddleReadout_withWeight_intertwines
#print axioms actualPairMiddleReadout_compact_withWeight
end KnotHolonomy.ContractRevision20261030.ActualReferencePairWeightIsometry
end
