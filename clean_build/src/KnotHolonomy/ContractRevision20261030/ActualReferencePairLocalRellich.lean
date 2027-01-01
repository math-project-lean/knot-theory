import KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryLocalH1
import KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalLocalH1

set_option synthInstance.maxHeartbeats 1000000

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Same-value local compact maps on the complete original value/output
pair. The actual weak rows supply qualitative H1; the existing bounded
H0 cutoff maps and closed-graph receiver supply bounded H1 and Rellich.
Completeness comes from the L2 by L2 pair closure, independently of any
desired H1 estimate. Global compact-middle gluing remains separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairLocalRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeRellich NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalChartCutoff ActualCanonicalCoverCutoff
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferencePairOrdinaryLocalH1 ActualReferencePairNormalLocalH1 ActualBoundaryLocalGraphRellich

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance actualSourceH0_complete : CompleteSpace (OriginalTensorSobolevModule S 1 0) :=
  (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 0).completeSpace_coe
local instance actualAuxiliaryTarget_complete : CompleteSpace (actualAuxiliaryTarget S) :=
  (actualTargetZeroJetReadout S).range.isClosed_topologicalClosure.completeSpace_coe
local instance actualPair_complete (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    CompleteSpace (actualReferencePairSpace S D0) :=
  (actualReferenceHighPairMap S D0).range.isClosed_topologicalClosure.completeSpace_coe

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hphi in
theorem actualReferencePairOrdinary_local_compact_map
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (C : Set (Model 4)), IsCompact C → C ⊆ Q →
          ∃ J : actualReferencePairSpace S D0 →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
            IsCompactOperator J ∧ ∀ x,
              (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
                (actualCanonicalChartScalar S hS q 1 0 0 index out
                  (actualReferencePairValue S D0 x) z.val : ℂ)) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualReferencePairOrdinary_local_H1 S hS hphi q z0 hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 index out C hC hCQ
  obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
  exact exists_sameCutoffCompactMap
    (fun x : actualReferencePairSpace S D0 =>
      actualCanonicalChartScalar S hS q 1 0 0 index out (actualReferencePairValue S D0 x))
    Q (fun x => hgain D0 hD0 x index out) psi hpsi hc hsub
    ((actualChartCutoffMap S hS q 1 0 0 index out psi hpsi hc (hsub.trans hQU)).comp
      (actualReferencePairValue S D0))
    (fun x => actualChartCutoffMap_ae S hS q 1 0 0 index out psi hpsi hc
      (hsub.trans hQU) (actualReferencePairValue S D0 x)) C hC hone

include hphi in
theorem actualReferencePairNormal_local_compact_map
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (C : Set (Model 4)), IsCompact C → C ⊆ Q →
          ∃ J : actualReferencePairSpace S D0 →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
            IsCompactOperator J ∧ ∀ x,
              (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
                (canonicalCoverScalarCoefficient S hS s 1 0
                  (actualReferencePairValue S D0 x) 0 index out z.val : ℂ)) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualReferencePairNormal_local_H1 S hS hphi q0 s z0 hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 index out C hC hCQ
  obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
  have hH1 (x : actualReferencePairSpace S D0) :
      nativeLocalFourierSobolev Q
        (canonicalCoverScalarCoefficient S hS s 1 0 (actualReferencePairValue S D0 x) 0 index out) 1 :=
    hgain D0 hD0 x (nativeModelScalarTensorProjection ASDDomains.coefficientBasis index out)
  exact exists_sameCutoffCompactMap
    (fun x : actualReferencePairSpace S D0 =>
      canonicalCoverScalarCoefficient S hS s 1 0 (actualReferencePairValue S D0 x) 0 index out)
    Q hH1 psi hpsi hc hsub
    ((actualCoverCutoffMap S hS q0 s 1 0 0 index out psi hpsi hc (hsub.trans hQU)).comp
      (actualReferencePairValue S D0))
    (fun x => actualCoverCutoffMap_ae S hS q0 s 1 0 0 index out psi hpsi hc
      (hsub.trans hQU) (actualReferencePairValue S D0 x)) C hC hone

#print axioms actualReferencePairOrdinary_local_compact_map
#print axioms actualReferencePairNormal_local_compact_map
end KnotHolonomy.ContractRevision20261030.ActualReferencePairLocalRellich
end
