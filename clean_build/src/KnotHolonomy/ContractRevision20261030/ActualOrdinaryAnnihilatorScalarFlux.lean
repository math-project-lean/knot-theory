import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAnnihilatorIntegral
import KnotHolonomy.ContractRevision20261029.ActualLocalFluxLocality

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual original core annihilator implies the needed ordinary
transpose weak equation. The principal matrix is literally transposed;
the same chart density, original reference/LC rows and derived W0-adjoint
source are retained. This is restricted to the original annihilator,
not an identification of full maximal or Hilbert-adjoint domains.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryAnnihilatorScalarFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualOrdinaryLowerRows ActualOrdinaryRankTwoGreen
open ActualLocalFluxLocality ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference ActualReferenceCorePhysicalPairing
open ActualOrdinaryDualScalarL2 ActualOrdinaryAdjointPairingReadout ActualOrdinaryAdjointCoordinateTests
open ActualOrdinaryAdjointScalarData ActualOrdinaryAnnihilatorIntegral ActualReferenceLogAdjointSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle
local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualOrdinaryAdjoint_scalar_test_pointwise
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualAuxiliaryTarget S) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (test : Model 4 → ℝ) (z : Model 4) (htest : DifferentiableAt ℝ test z) :
    let T := fun w => test w • actualOrdinaryRieszOneUnit S q z0 j out
    actualOrdinaryAdjointTestPairing S hS q z0 y T z +
        actualOrdinaryAdjointLogTestPairing S hS hphi q y T z =
      (∑ p : Fin 4 × Fin 4,
        actualCoulombLocalFlux
          (fun r k d => actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 k r d)
          (actualReferenceOrdinaryAdjointValue S hS q z0 y out) j p z *
            fderiv ℝ test z (actualCoulombFluxDirections p)) +
      actualReferenceOrdinaryAdjointSource S hS hphi q z0 y out j z * test z := by
  let E := actualOrdinaryRieszOneUnit S q z0 j out
  let T := fun w => test w • E
  let V := actualOrdinaryTargetDualField S hS q z0 y
  let rho := ordinaryVolumeDensity S.metricData.metric q z
  have hrow (r : Fin 4) := actualOrdinaryRieszOneTest_row_pairing S q z0 j out
    test z htest r (V r z)
  have hfirst : actualOrdinaryAdjointTestPairing S hS q z0 y T z =
      rho * (∑ r : Fin 4, ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
            ASDDomains.coefficientBasis.repr (V r z) out) +
      rho * test z * (∑ r : Fin 4, inner ℝ
        (actualOrdinaryLowerRowLinear S q z0 z r
          (fun b => E (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b))) (V r z)) := by
    unfold actualOrdinaryAdjointTestPairing
    dsimp only [T,E,V] at hrow ⊢
    simp_rw [hrow]
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    dsimp only [rho]
    ring
  have hprincipal : rho * (∑ r : Fin 4, ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
            ASDDomains.coefficientBasis.repr (V r z) out) =
      ∑ p : Fin 4 × Fin 4,
        actualCoulombLocalFlux
          (fun r k d => actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 k r d)
          (actualReferenceOrdinaryAdjointValue S hS q z0 y out) j p z *
            fderiv ℝ test z (actualCoulombFluxDirections p) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [actualCoulombLocalFlux,actualCoulombFluxDirections,
      actualReferenceOrdinaryAdjointValue,V,actualOrdinaryTargetDualField,rho]
    rw [actualH0OrdinaryDualField_repr]
    ring
  have hlog : actualOrdinaryAdjointLogTestPairing S hS hphi q y T z =
      rho * actualOrdinaryOneModelPairing S q
        (fun b => E (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b))
        (fun b => actualOrdinaryH0OneComponent S hS q
          (actualReferenceLogAdjointSourceMap S hS hphi y) b z) z * test z := by
    unfold actualOrdinaryAdjointLogTestPairing actualOrdinaryOneModelPairing
    simp only [T,ContinuousMultilinearMap.smul_apply,real_inner_smul_left]
    dsimp only [rho]
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  dsimp only
  rw [hfirst,hprincipal,hlog]
  unfold actualReferenceOrdinaryAdjointSource
  dsimp only [E,V,rho]
  ring

include hS hphi in
/-- The only hypothesis about y is annihilation of original m-core
outputs. The displayed ordinary weak PDE is a derived conclusion. -/
theorem actualReferenceOrdinaryAdjoint_flux
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (out : Fin ASDDomains.coefficientDimension)
    (j : Fin 4) (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (htc : HasCompactSupport test)
    (htsub : tsupport test ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    (∫ z, actualReferenceOrdinaryAdjointSource S hS hphi q z0 y out j z * test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux
          (fun r k d => actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 k r d)
          (actualReferenceOrdinaryAdjointValue S hS q z0 y out) j p z *
            fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let f := actualReferenceOrdinaryAdjointValue S hS q z0 y out
  let g := actualReferenceOrdinaryAdjointSource S hS hphi q z0 y out
  let a := fun r k d => actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 k r d
  have hL2 := actualReferenceOrdinaryAdjoint_value_source_locallyL2 S hS hphi q z0 hz0 y out
  have hflux (p : Fin 4 × Fin 4) : LocallyL2 U (actualCoulombLocalFlux a f j p) :=
    actualCoulombLocalFlux_locallyL2 U a
      (fun r k d => (actualOrdinaryCoulombCoefficient_contDiffOn S.completion
        S.metricData.metric q z0 k r d).mono (fun _ hz => hz.1)) f hL2.1 j p
  apply actualLocalFlux_weak_of_locally U (actualCoulombLocalFlux a f j) (g j)
    actualCoulombFluxDirections hflux (hL2.2 j) ?_ test htest htc htsub
  intro z hz
  obtain ⟨W,hW,hzW,hWc,hweak⟩ :=
    exists_actualOrdinaryAnnihilatorPatch_integral S hS hphi q z0 hz0 z hz
  refine ⟨W,hW,hzW,?_⟩
  intro psi hpsi hpc hps
  let E := actualOrdinaryRieszOneUnit S q z0 j out
  let T := fun w => psi w • E
  have hT : ContDiff ℝ ∞ T := hpsi.smul contDiff_const
  have hTc : HasCompactSupport T := hpc.smul_right
  have hTW : tsupport T ⊆ W :=
    (tsupport_smul_subset_left psi (fun _ => E)).trans (hps.trans inter_subset_right)
  obtain ⟨hI,hJ,heq⟩ := hweak D0 hD0 y hy T hT hTc hTW
  have hpsiU : tsupport psi ⊆ U := hps.trans inter_subset_left
  have hIf (p : Fin 4 × Fin 4) : Integrable
      (fun z => actualCoulombLocalFlux a f j p z * fderiv ℝ psi z (actualCoulombFluxDirections p)) :=
    nativeLocalL2_testPairing_integrable U _ (hflux p) (tsupport psi) hpc hpsiU _
      ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl)
  have hIg : Integrable (fun z => g j z * psi z) :=
    nativeLocalL2_testPairing_integrable U _ (hL2.2 j) (tsupport psi) hpc hpsiU _
      hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hIfsum : Integrable (fun z => ∑ p : Fin 4 × Fin 4,
      actualCoulombLocalFlux a f j p z * fderiv ℝ psi z (actualCoulombFluxDirections p)) :=
    integrable_finsetSum Finset.univ (fun p _ => hIf p)
  have he : (fun z => actualOrdinaryAdjointTestPairing S hS q z0 y T z +
      actualOrdinaryAdjointLogTestPairing S hS hphi q y T z) =
      (fun z => (∑ p : Fin 4 × Fin 4,
        actualCoulombLocalFlux a f j p z * fderiv ℝ psi z (actualCoulombFluxDirections p)) +
          g j z * psi z) := by
    funext z
    exact actualOrdinaryAdjoint_scalar_test_pointwise S hS hphi q z0 y out j psi z
      ((hpsi.differentiable (by simp)).differentiableAt)
  have hint := congrArg (fun F : Model 4 → ℝ => ∫ z, F z) he
  rw [integral_add hI hJ,integral_add hIfsum hIg,
    integral_finsetSum Finset.univ (fun p _ => hIf p)] at hint
  linarith only [heq,hint]

#print axioms actualOrdinaryAdjoint_scalar_test_pointwise
#print axioms actualReferenceOrdinaryAdjoint_flux
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryAnnihilatorScalarFlux
end
