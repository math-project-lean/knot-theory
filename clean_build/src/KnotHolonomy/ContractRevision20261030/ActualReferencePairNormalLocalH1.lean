import KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalWeak

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The existing actual normal local gain applies to the proved pair weak
equation and returns H1 on a full normal neighborhood, including the
axis. The same original tensor is recovered through the fixed inverse
frame. The neighborhood is selected before the operator and pair value.
This is qualitative local H1 only, not global H1 or original high-order
core admission.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFourierRegularity
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualFormalTransposeFiniteFlux ActualNormalCoulombCoefficients
open ActualSignedNormalFiniteFlux ActualOffAxisCoulombLocalGain ActualMaximalNormalTensorH1
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualReferencePairNormalWeak

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferencePairNormalCorrectedSource
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (s : Completion.Surface disk) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (out : Fin coefficientDimension) (r : Fin 4) :
    Model 4 → ℝ :=
  finiteCorrectedSource
    (fun i : Fin 4 × Fin coefficientDimension =>
      actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
    (fun i => actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2)
    (actualReferencePairNormalSource S hS hphi D0 s z0 x r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ)

include hphi in
theorem actualReferencePairNormal_local_H1
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (x : actualReferencePairSpace S D0)
          (L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ),
          nativeLocalFourierSobolev Q
            (fun z => L (canonicalCoverTensor S hS s 1 0 (actualReferencePairValue S D0 x) 0 z)) 1 := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualNormalCoulomb_local_gain_one S hS s z0 U hU
    (fun _ hz => hz) hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 x L
  have hfrozen (j : Fin 4) (out : Fin coefficientDimension) :
      nativeLocalFourierSobolev Q
        (actualReferencePairNormalValue S hS D0 s z0 x j out) 1 := by
    have hv (i : Fin 4 × Fin coefficientDimension) :=
      actualReferencePairNormalValue_locallyL2 S hS D0 q0 s z0 x i.1 i.2
    have hs (r : Fin 4) : LocallyL2 U
        (actualReferencePairNormalCorrectedSource S hS hphi D0 s z0 x out r) :=
      finiteCorrectedSource_locallyL2 (n := 4)
        (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) U hU
        (fun i => actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
        (fun i d => actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d)
        (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
        (fun i => actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2)
        (fun i => (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn)
        hv (actualReferencePairNormalSource S hS hphi D0 s z0 x r out)
        (actualReferencePairNormalSource_locallyL2 S hS hphi D0 q0 s z0 x r out)
        (EuclideanSpace.basisFun (Fin 4) ℝ)
    apply hgain (fun j => actualReferencePairNormalValue S hS D0 s z0 x j out)
      (actualReferencePairNormalCorrectedSource S hS hphi D0 s z0 x out)
      (fun j => hv (j,out)) hs ?_ j
    intro r psi hpsi hpc hps
    have hpsU : tsupport psi ⊆ U := fun z hz => (hps hz).1
    have hpsOff : tsupport psi ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      fun z hz => NativeNormalCoverAlmostEverywhere.actualOffAxisSource_mem_of_normalProjection_ne_zero
        S.completion nu (S.atlas.charts s).chart z (hps hz).1 (hps hz).2
    have h := finiteFormalTranspose_weak_flux (n := 4)
      (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) U hU
      (fun i => actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
      (fun i d => actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d)
      (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
      (fun i => actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2)
      (fun i => (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn)
      hv (actualReferencePairNormalSource S hS hphi D0 s z0 x r out)
      (actualReferencePairNormalSource_locallyL2 S hS hphi D0 q0 s z0 x r out)
      (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hpsU
      (actualReferencePairNormal_compact_test S hS hphi D0 hD0 q0 s z0 hz0 r out
        psi hpsi hpc hpsOff x)
    rw [actualNormalScalarPrincipal_flux_sum S s z0 r out
      (actualReferencePairNormalValue S hS D0 s z0 x) psi] at h
    simpa only [actualReferencePairNormalCorrectedSource,Fintype.sum_prod_type,
      actualCoulombLocalFlux,actualCoulombFluxDirections] using h
  exact actualNormalTensor_linearReadout_localSobolev S s z0 hz0 Q hQ 1 _ hfrozen L

#print axioms actualReferencePairNormal_local_H1
end KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalLocalH1
end
