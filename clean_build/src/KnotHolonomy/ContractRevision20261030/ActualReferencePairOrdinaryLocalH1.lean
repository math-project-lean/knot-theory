import KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryWeak

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The already proved actual ordinary first-order local gain is applied to
the exact weak rows of the original pair. The geometry neighborhood is
chosen before every pair element, and the frozen inverse returns H1 to
the same original canonical one-form coefficients. No global H1 norm,
new maximal-domain equality, or high-order core admission is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFourierRegularity
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualOrdinaryLowerRows ActualOrdinaryRowFormalIdentification
open ActualFormalTransposeFiniteFlux ActualOrdinaryCoulombCoefficients
open ActualSignedOrdinaryFiniteFlux ActualOffAxisCoulombLocalGain ActualMaximalOrdinaryTensorH1
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualReferencePairOrdinaryWeak

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferencePairOrdinaryCorrectedSource
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (out : Fin coefficientDimension) (r : Fin 4) :
    Model 4 → ℝ :=
  finiteCorrectedSource
    (fun i : Fin 4 × Fin coefficientDimension =>
      actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
    (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
    (fun i => actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2)
    (actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ)

include hphi in
theorem actualReferencePairOrdinary_local_H1
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (x : actualReferencePairSpace S D0)
          (index : Fin 1 → Fin 4) (out : Fin coefficientDimension),
          nativeLocalFourierSobolev Q
            (actualCanonicalChartScalar S hS q 1 0 0 index out
              (actualReferencePairValue S D0 x)) 1 := by
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOrdinaryCoulomb_local_gain_one
    S.completion S.metricData.metric q z0 U hU (fun _ hz => hz.1) hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 x index out
  have hfrozen (j : Fin 4) (out : Fin coefficientDimension) :
      nativeLocalFourierSobolev Q
        (actualReferencePairOrdinaryValue S hS D0 q z0 x j out) 1 := by
    have hv (i : Fin 4 × Fin coefficientDimension) :=
      actualReferencePairOrdinaryValue_locallyL2 S hS D0 q z0 x i.1 i.2
    have hs (r : Fin 4) : LocallyL2 U
        (actualReferencePairOrdinaryCorrectedSource S hS hphi D0 q z0 x out r) :=
      finiteCorrectedSource_locallyL2 (n := 4)
        (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) U hU
        (fun i => actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
        (fun i d => actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d)
        (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
        (fun i => actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2)
        (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn)
        hv (actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out)
        (actualReferencePairOrdinarySource_locallyL2 S hS hphi D0 q z0 x r out)
        (EuclideanSpace.basisFun (Fin 4) ℝ)
    apply hgain (fun j => actualReferencePairOrdinaryValue S hS D0 q z0 x j out)
      (actualReferencePairOrdinaryCorrectedSource S hS hphi D0 q z0 x out)
      (fun j => hv (j,out)) hs ?_ j
    intro r psi hpsi hpc hps
    have h := finiteFormalTranspose_weak_flux (n := 4)
      (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) U hU
      (fun i => actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
      (fun i d => actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d)
      (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
      (fun i => actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2)
      (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn)
      hv (actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out)
      (actualReferencePairOrdinarySource_locallyL2 S hS hphi D0 q z0 x r out)
      (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hps
      (actualReferencePairOrdinary_compact_test S hS hphi D0 hD0 q z0 hz0.1 r out
        psi hpsi hpc hps x)
    rw [actualOrdinaryScalarPrincipal_flux_sum S q z0 r out
      (actualReferencePairOrdinaryValue S hS D0 q z0 x) psi] at h
    simpa only [actualReferencePairOrdinaryCorrectedSource,Fintype.sum_prod_type,
      actualCoulombLocalFlux,actualCoulombFluxDirections] using h
  exact actualOrdinaryCoefficient_localSobolev_of_frozen S q z0 hz0.1 Q hQ 1
    (actualCanonicalTensor S hS 1 0 0 (actualReferencePairValue S D0 x)) hfrozen index out

#print axioms actualReferencePairOrdinary_local_H1
end KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryLocalH1
end
