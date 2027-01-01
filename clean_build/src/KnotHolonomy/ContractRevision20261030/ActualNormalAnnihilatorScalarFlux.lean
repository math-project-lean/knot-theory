import KnotHolonomy.ContractRevision20261030.ActualNormalAnnihilatorSheet
import KnotHolonomy.ContractRevision20261029.ActualLocalFluxLocality

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Scalarization of the original compact-test annihilator. Riesz dual
coordinate tests preserve the original coefficient basis. Every actual
reference/LC lower term and the same logarithmic adjoint source remain
on the right. The principal matrix is literally transposed. Only the
necessary off-axis test identity is supplied here; the existing local
transpose gain performs full-axis admission.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAnnihilatorScalarFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor NativeMetricTraceBasis
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature NativeNormalCoverAlmostEverywhere
open NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalPhysicalFourRowDictionary ActualFrozenTwoTensorTrace
open ActualNormalCoulombCoefficients ActualNormalLowerCoefficientOperators
open ActualLocalFluxLocality ActualOffAxisCoulombLocalGain ActualNormalRowTestModels
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference ActualReferenceCorePhysicalPairing
open ActualNormalAdjointCoordinateTests ActualNormalAdjointScalarData ActualNormalAdjointPairingReadout
open ActualNormalAnnihilatorSheet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalAdjoint_scalar_test_pointwise
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (y : actualAuxiliaryTarget S) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (test : Model 4 → ℝ) (z : Model 4) (htest : DifferentiableAt ℝ test z) :
    let T := fun w => test w • actualNormalRieszOneUnit S s z0 j out
    actualNormalAdjointTestPairing S hS s z0 y T z +
        actualNormalAdjointLogTestPairing S hS hphi s y T z =
      (∑ p : Fin 4 × Fin 4,
        actualCoulombLocalFlux (fun r k d => actualNormalCoulombCoefficient S s z0 k r d)
          (actualReferenceNormalAdjointValue S hS s z0 y out) j p z *
            fderiv ℝ test z (actualCoulombFluxDirections p)) +
      actualReferenceNormalAdjointSource S hS hphi s z0 y out j z * test z := by
  let E := actualNormalRieszOneUnit S s z0 j out
  let T := fun w => test w • E
  let V := actualNormalTargetDualField S hS s z0 y
  let rho := actualNormalFullDensity S s z
  have harray : (fun i k => actualReferenceCoverCovariantTensor S hS s T z
      ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 k]) =
      (fun i k => ∑ d : Fin 4, ∑ l : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 d i * nativeNormalFrozenFrameMatrix S s z0 l k) •
          actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s) T z ![d,l]) := by
    funext i k
    unfold normalFrozenCoverFrame
    rw [twoTensor_fixed_coordinates]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (fun v : AdjointModel =>
      (nativeNormalFrozenFrameMatrix S s z0 d i * nativeNormalFrozenFrameMatrix S s z0 l k) • v)
    change actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) T z _ = _
    have he : ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ l] =
        (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ ((![d,l] : Fin 2 → Fin 4) j)) := by
      funext j
      fin_cases j <;> rfl
    exact (congrArg (actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) T z) he).trans
      (actualModelCovariantTensor_basis (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) T z ![d,l])
  have hrow (r : Fin 4) := actualNormalRieszOneTest_row_pairing S hS s z0 hz0
    j out test z htest r (V r z)
  have hfirst : actualNormalAdjointTestPairing S hS s z0 y T z =
      rho * (∑ r : Fin 4, ∑ d : Fin 4,
        actualNormalCoulombCoefficient S s z0 r j d z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
            ASDDomains.coefficientBasis.repr (V r z) out) +
      rho * test z * (∑ r : Fin 4,
        inner ℝ (actualNormalOneFormLowerOperator S hS s z0 r z E) (V r z)) := by
    calc
      _ = rho * ∑ r : Fin 4, inner ℝ
          (actualCoulombTargetSign r • normalFourJetReadout S s z0 z
            (fun i k => ∑ d : Fin 4, ∑ l : Fin 4,
              (nativeNormalFrozenFrameMatrix S s z0 d i * nativeNormalFrozenFrameMatrix S s z0 l k) •
                actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
                  (referenceCoverCoefficients S hS s) T z ![d,l]) r) (V r z) :=
        congrArg (fun A : Fin 4 → Fin 4 → AdjointModel =>
          rho * ∑ r : Fin 4, inner ℝ
            (actualCoulombTargetSign r • normalFourJetReadout S s z0 z A r) (V r z)) harray
      _ = rho * ∑ r : Fin 4,
          ((∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
              ASDDomains.coefficientBasis.repr (V r z) out) +
          test z * inner ℝ (actualNormalOneFormLowerOperator S hS s z0 r z E) (V r z)) :=
        congrArg (fun F : Fin 4 → ℝ => rho * ∑ r : Fin 4, F r) (funext hrow)
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum]
        ring
  have hprincipal : rho * (∑ r : Fin 4, ∑ d : Fin 4,
        actualNormalCoulombCoefficient S s z0 r j d z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
            ASDDomains.coefficientBasis.repr (V r z) out) =
      ∑ p : Fin 4 × Fin 4,
        actualCoulombLocalFlux (fun r k d => actualNormalCoulombCoefficient S s z0 k r d)
          (actualReferenceNormalAdjointValue S hS s z0 y out) j p z *
            fderiv ℝ test z (actualCoulombFluxDirections p) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [actualCoulombLocalFlux,actualCoulombFluxDirections,
      actualReferenceNormalAdjointValue,actualNormalAdjointScalarValue,rho,V]
    ring
  have hlog : actualNormalAdjointLogTestPairing S hS hphi s y T z =
      rho * actualNormalOneModelPairing S s E
        (KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp.canonicalCoverTensor
          S hS s 1 0 (ActualReferenceLogAdjointSource.actualReferenceLogAdjointSourceMap
            S hS hphi y) 0 z) z * test z := by
    let G := KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp.canonicalCoverTensor
      S hS s 1 0 (ActualReferenceLogAdjointSource.actualReferenceLogAdjointSourceMap
        S hS hphi y) 0 z
    have hm : actualNormalOneModelPairing S s (T z) G z =
        test z * actualNormalOneModelPairing S s E G z := by
      unfold actualNormalOneModelPairing
      simp only [T,ContinuousMultilinearMap.smul_apply,real_inner_smul_left]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    change rho * actualNormalOneModelPairing S s (T z) G z =
      rho * actualNormalOneModelPairing S s E G z * test z
    rw [hm]
    ring
  dsimp only
  rw [hfirst,hprincipal,hlog]
  unfold actualReferenceNormalAdjointSource actualNormalAdjointScalarSource
  dsimp only [E,V,rho]
  ring

include hS hphi in
/-- The exact equation follows from annihilation of the SAME original
core outputs. No local PDE or rough first derivative is an input. -/
theorem actualReferenceNormalAdjoint_offAxis_flux
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (out : Fin ASDDomains.coefficientDimension)
    (j : Fin 4) (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (htc : HasCompactSupport test)
    (htsub : tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :
    (∫ z, actualReferenceNormalAdjointSource S hS hphi s z0 y out j z * test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux (fun r k d => actualNormalCoulombCoefficient S s z0 k r d)
          (actualReferenceNormalAdjointValue S hS s z0 y out) j p z *
            fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let f := actualReferenceNormalAdjointValue S hS s z0 y out
  let g := actualReferenceNormalAdjointSource S hS hphi s z0 y out
  let a := fun r k d => actualNormalCoulombCoefficient S s z0 k r d
  have hL2 := actualReferenceNormalAdjoint_value_source_locallyL2 S hS hphi q0 s z0 hz0 U hUc y out
  have hflux (p : Fin 4 × Fin 4) : LocallyL2 U (actualCoulombLocalFlux a f j p) :=
    actualCoulombLocalFlux_locallyL2 U a
      (fun r k d => (actualNormalCoulombCoefficient_contDiffOn S hS s z0 k r d).mono hUc)
      f hL2.1 j p
  apply actualLocalFlux_weak_of_locally (U ∩ {z | ASDGeometry.normalProjection z ≠ 0})
    (actualCoulombLocalFlux a f j) (g j) actualCoulombFluxDirections
    (fun p P hP hPV => hflux p P hP (hPV.trans inter_subset_left))
    (fun P hP hPV => hL2.2 j P hP (hPV.trans inter_subset_left)) ?_ test htest htc htsub
  intro z hz
  have hzoff := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hUc hz.1) hz.2
  obtain ⟨W,hW,hzW,_hWoff,hweak⟩ :=
    exists_actualNormalAnnihilatorSheet_integral S hS hphi s z0 hz0 ⟨z,hzoff⟩
  refine ⟨W,hW,hzW,?_⟩
  intro psi hpsi hpc hps
  let E := actualNormalRieszOneUnit S s z0 j out
  let T := fun z => psi z • E
  have hT : ContDiff ℝ ∞ T := hpsi.smul contDiff_const
  have hTc : HasCompactSupport T := hpc.smul_right
  have hTW : tsupport T ⊆ W :=
    (tsupport_smul_subset_left psi (fun _ => E)).trans (hps.trans inter_subset_right)
  obtain ⟨hI,hJ,heq⟩ := hweak D0 hD0 y hy T hT hTc hTW
  have hpsiU : tsupport psi ⊆ U := hps.trans (inter_subset_left.trans inter_subset_left)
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
  have hs : (fun z => actualNormalAdjointTestPairing S hS s z0 y T z +
      actualNormalAdjointLogTestPairing S hS hphi s y T z) =
      (fun z => (∑ p : Fin 4 × Fin 4,
        actualCoulombLocalFlux a f j p z * fderiv ℝ psi z (actualCoulombFluxDirections p)) +
          g j z * psi z) := by
    funext z
    exact actualNormalAdjoint_scalar_test_pointwise S hS hphi s z0 hz0 y out j psi z
      ((hpsi.differentiable (by simp)).differentiableAt)
  have hint := congrArg (fun F : Model 4 → ℝ => ∫ z, F z) hs
  rw [integral_add hI hJ,integral_add hIfsum hIg,
    integral_finsetSum Finset.univ (fun p _ => hIf p)] at hint
  linarith only [heq,hint]

#print axioms actualNormalAdjoint_scalar_test_pointwise
#print axioms actualReferenceNormalAdjoint_offAxis_flux
end KnotHolonomy.ContractRevision20261030.ActualNormalAnnihilatorScalarFlux
end
