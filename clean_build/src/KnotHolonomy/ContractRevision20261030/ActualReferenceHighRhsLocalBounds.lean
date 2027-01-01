import KnotHolonomy.ContractRevision20261030.SameValueFiniteSobolevClosedGraph
import KnotHolonomy.ContractRevision20261030.ActualReferencePairLocalHighForcing

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY until matching complete kernel-on receipts exist.

The closed fiber product B z = J y uses the SAME low pair and the original
genuine high target. It is complete in its product norm before any high
regularity is proved. Actual local high forcing plus the bounded original
H0 cutoff readout therefore gives a bounded H^(ell+1) cutoff map.

All neighborhoods and operators are chosen before their pair/target
arguments. These are quantitative bounds on fixed local patches only.
Uniform translated-end bounds, global original jets and high-core lifts
remain separate obligations. No new final Input is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceHighRhsLocalBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalChartCutoff ActualCanonicalCoverCutoff
open ActualMaximalNormalTensorH1 ActualMaximalOrdinaryTensorH1
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferencePairNormalWeak ActualReferencePairOrdinaryWeak
open ActualReferencePairLocalHighForcing SameValueFiniteSobolevClosedGraph

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
local instance actualSourceH0_complete : CompleteSpace (OriginalTensorSobolevModule S 1 0) :=
  (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 0).completeSpace_coe
local instance actualAuxiliaryTarget_complete : CompleteSpace (actualAuxiliaryTarget S) :=
  (actualTargetZeroJetReadout S).range.isClosed_topologicalClosure.completeSpace_coe
local instance actualPair_complete (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    CompleteSpace (actualReferencePairSpace S D0) :=
  (actualReferenceHighPairMap S D0).range.isClosed_topologicalClosure.completeSpace_coe
local instance actualHighTarget_complete : CompleteSpace (actualGraphTarget S) :=
  (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe

/-- Exactly B z = J y; no Sobolev order is required of the unknown value
other than its already defined original low-pair membership. -/
def actualReferenceHighRhsSubmodule
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    Submodule ℝ (actualReferencePairSpace S D0 × actualGraphTarget S) :=
  ((actualReferencePairOutput S D0).comp (ContinuousLinearMap.fst ℝ _ _) -
    (actualHighToBaseTarget S).comp (ContinuousLinearMap.snd ℝ _ _)).ker

abbrev actualReferenceHighRhsSpace
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
  ↥(actualReferenceHighRhsSubmodule S D0)

instance actualReferenceHighRhs_normedSpace
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    NormedSpace ℝ (actualReferenceHighRhsSpace S D0) :=
  Submodule.normedSpace (𝕜 := ℝ) (actualReferenceHighRhsSubmodule S D0)

instance actualReferenceHighRhs_complete
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    CompleteSpace (actualReferenceHighRhsSpace S D0) :=
  (((actualReferencePairOutput S D0).comp (ContinuousLinearMap.fst ℝ _ _) -
    (actualHighToBaseTarget S).comp (ContinuousLinearMap.snd ℝ _ _)).isClosed_ker).completeSpace_coe

def actualReferenceHighRhsPairMap
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferenceHighRhsSpace S D0 →L[ℝ] actualReferencePairSpace S D0 :=
  (ContinuousLinearMap.fst ℝ _ _).comp (actualReferenceHighRhsSubmodule S D0).subtypeL

theorem actualReferenceHighRhs_output
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferenceHighRhsSpace S D0) :
    actualReferencePairOutput S D0 x.val.1 = actualHighToBaseTarget S x.val.2 := by
  have h := x.property
  change actualReferencePairOutput S D0 x.val.1 - actualHighToBaseTarget S x.val.2 = 0 at h
  exact sub_eq_zero.mp h

private theorem highRhs_norm_le_sum
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferenceHighRhsSpace S D0) :
    ‖x‖ ≤ ‖x.val.1‖+‖x.val.2‖ := by
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ _
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hphi in
theorem actualReferenceHighRhsOrdinary_local_bounded_map
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (ell : ℕ) (hell : ell ≤ S.order-1) :
    ∃ (Q : Set (Model 4)) (hQU : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q),
      IsOpen Q ∧ z0 ∈ Q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
          (hsub : tsupport psi ⊆ Q),
          ∃ R : actualReferenceHighRhsSpace S D0 →L[ℝ] H^{(ell : ℝ)+1}(Model 4,ℂ),
            (∀ x, (R x).toDistr =
              (actualChartCutoffMap S hS q 1 0 0 index out psi hpsi hc (hsub.trans hQU)
                (actualReferencePairValue S D0 x.val.1) : 𝓢'(Model 4,ℂ))) ∧
            ∀ x, ‖R x‖ ≤ ‖R‖*(‖x.val.1‖+‖x.val.2‖) := by
  classical
  have hlocal :=
    actualReferencePairOrdinary_local_high_of_output S hS hphi q z0 hz0 ell hell
  trace "ordinary local gain application elaborated"
  let Q := hlocal.choose
  have hQ := hlocal.choose_spec.1
  have hzQ := hlocal.choose_spec.2.1
  have hQU := hlocal.choose_spec.2.2.1
  have hgain := hlocal.choose_spec.2.2.2
  trace "ordinary local gain projections elaborated"
  refine ⟨Q,hQU,hQ,hzQ,?_⟩
  trace "ordinary local patch witnesses elaborated"
  intro D0 hD0 index out psi hpsi hc hsub
  trace "ordinary local map arguments introduced"
  let V : actualReferenceHighRhsSpace S D0 →L[ℝ] OriginalTensorSobolevModule S 1 0 :=
    (actualReferencePairValue S D0).comp (actualReferenceHighRhsPairMap S D0)
  trace "ordinary original H0 map elaborated"
  let F := fun x : actualReferenceHighRhsSpace S D0 =>
    actualCanonicalChartScalar S hS q 1 0 0 index out
      (actualReferencePairValue S D0 x.val.1)
  have hF (x : actualReferenceHighRhsSpace S D0) :
      nativeLocalFourierSobolev Q (F x) ((ell : ℝ)+1) := by
    exact actualOrdinaryCoefficient_localSobolev_of_frozen S q z0 hz0.1 Q hQ ((ell : ℝ)+1)
      (actualCanonicalTensor S hS 1 0 0 (actualReferencePairValue S D0 x.val.1))
      (hgain D0 hD0 x.val.1 x.val.2 (actualReferenceHighRhs_output S D0 x)) index out
  trace "ordinary original scalar gain elaborated"
  let L := (actualChartCutoffMap S hS q 1 0 0 index out psi hpsi hc
    (hsub.trans hQU)).comp V
  trace "ordinary original cutoff map elaborated"
  have hL (x : actualReferenceHighRhsSpace S D0) :
      (L x : Model 4 → ℂ) =ᵐ[volume] (fun z => ((psi z*F x z : ℝ) : ℂ)) :=
    actualChartCutoffMap_ae S hS q 1 0 0 index out psi hpsi hc
      (hsub.trans hQU) (V x)
  trace "ordinary same cutoff AE elaborated"
  have hchoice := @exists_sameCutoffFiniteSobolevMap
    (actualReferenceHighRhsSpace S D0) inferInstance
    (actualReferenceHighRhs_normedSpace S D0) (actualReferenceHighRhs_complete S D0)
    ell F Q hF psi hpsi hc hsub L hL
  trace "ordinary closed graph application elaborated"
  let R := hchoice.choose
  have hR := hchoice.choose_spec.1
  have hbound := hchoice.choose_spec.2
  trace "ordinary closed graph projections elaborated"
  refine ⟨R,hR,?_⟩
  intro x
  exact (hbound x).trans (mul_le_mul_of_nonneg_left
    (highRhs_norm_le_sum S D0 x) R.opNorm_nonneg)

include hphi in
theorem actualReferenceHighRhsNormal_local_bounded_map
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (ell : ℕ) (hell : ell ≤ S.order-1) :
    ∃ (Q : Set (Model 4))
      (hQU : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart),
      IsOpen Q ∧ z0 ∈ Q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
          (hsub : tsupport psi ⊆ Q),
          ∃ R : actualReferenceHighRhsSpace S D0 →L[ℝ] H^{(ell : ℝ)+1}(Model 4,ℂ),
            (∀ x, (R x).toDistr =
              (actualCoverCutoffMap S hS q0 s 1 0 0 index out psi hpsi hc (hsub.trans hQU)
                (actualReferencePairValue S D0 x.val.1) : 𝓢'(Model 4,ℂ))) ∧
            ∀ x, ‖R x‖ ≤ ‖R‖*(‖x.val.1‖+‖x.val.2‖) := by
  classical
  have hlocal :=
    actualReferencePairNormal_local_high_of_output S hS hphi q0 s z0 hz0 ell hell
  trace "normal local gain application elaborated"
  let Q := hlocal.choose
  have hQ := hlocal.choose_spec.1
  have hzQ := hlocal.choose_spec.2.1
  have hQU := hlocal.choose_spec.2.2.1
  have hgain := hlocal.choose_spec.2.2.2
  trace "normal local gain projections elaborated"
  refine ⟨Q,hQU,hQ,hzQ,?_⟩
  trace "normal local patch witnesses elaborated"
  intro D0 hD0 index out psi hpsi hc hsub
  trace "normal local map arguments introduced"
  let V : actualReferenceHighRhsSpace S D0 →L[ℝ] OriginalTensorSobolevModule S 1 0 :=
    (actualReferencePairValue S D0).comp (actualReferenceHighRhsPairMap S D0)
  trace "normal original H0 map elaborated"
  let F := fun x : actualReferenceHighRhsSpace S D0 =>
    canonicalCoverScalarCoefficient S hS s 1 0
      (actualReferencePairValue S D0 x.val.1) 0 index out
  have hF (x : actualReferenceHighRhsSpace S D0) :
      nativeLocalFourierSobolev Q (F x) ((ell : ℝ)+1) := by
    exact actualNormalTensor_linearReadout_localSobolev S s z0 hz0 Q hQ ((ell : ℝ)+1) _
      (hgain D0 hD0 x.val.1 x.val.2 (actualReferenceHighRhs_output S D0 x))
      (nativeModelScalarTensorProjection ASDDomains.coefficientBasis index out)
  trace "normal original scalar gain elaborated"
  let L := (actualCoverCutoffMap S hS q0 s 1 0 0 index out psi hpsi hc
    (hsub.trans hQU)).comp V
  trace "normal original cutoff map elaborated"
  have hL (x : actualReferenceHighRhsSpace S D0) :
      (L x : Model 4 → ℂ) =ᵐ[volume] (fun z => ((psi z*F x z : ℝ) : ℂ)) :=
    actualCoverCutoffMap_ae S hS q0 s 1 0 0 index out psi hpsi hc
      (hsub.trans hQU) (V x)
  trace "normal same cutoff AE elaborated"
  have hchoice := @exists_sameCutoffFiniteSobolevMap
    (actualReferenceHighRhsSpace S D0) inferInstance
    (actualReferenceHighRhs_normedSpace S D0) (actualReferenceHighRhs_complete S D0)
    ell F Q hF psi hpsi hc hsub L hL
  trace "normal closed graph application elaborated"
  let R := hchoice.choose
  have hR := hchoice.choose_spec.1
  have hbound := hchoice.choose_spec.2
  trace "normal closed graph projections elaborated"
  refine ⟨R,hR,?_⟩
  intro x
  exact (hbound x).trans (mul_le_mul_of_nonneg_left
    (highRhs_norm_le_sum S D0 x) R.opNorm_nonneg)

#print axioms actualReferenceHighRhs_output
#print axioms actualReferenceHighRhsOrdinary_local_bounded_map
#print axioms actualReferenceHighRhsNormal_local_bounded_map
end KnotHolonomy.ContractRevision20261030.ActualReferenceHighRhsLocalBounds
end
