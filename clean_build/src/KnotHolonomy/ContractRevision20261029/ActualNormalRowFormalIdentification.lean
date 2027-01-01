import KnotHolonomy.ContractRevision20261029.ActualNormalRowComparison
import KnotHolonomy.ContractRevision20261029.ActualFiniteFormalAdjointIdentification

set_option synthInstance.maxHeartbeats 1000000

/-! The actual normal row transpose is identified from actual smooth
physical comparisons and the proved Green identity. Its coefficients
are exactly the original normal principal symbol and full B/LC lower
matrix. The rough maximal-domain field does not enter this argument. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowFormalIdentification
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualScalarTestCovariantReadout
open ActualNormalDualRowTests ActualNormalRowTestModels ActualNormalIntrinsicGreen
open ActualNormalFrozenScalarUnits ActualNormalScalarUnitComparison
open ActualNormalTransposeCompactSupport ActualNormalTransposeScalarKernel
open ActualNormalRowComparison ActualFiniteFormalAdjointIdentification ActualCoefficientDualTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

include circle0 anchor in
theorem actualNormalRowKernel_formalTranspose
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (hcomparison : ∀ A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ U →
      ∃ (a : CovariantTensor S.bundle 1)
        (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
          letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
          SmoothTensor AdjointModel a),
        ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, z.val ∈ U →
          nativeNormalTensorPullback S s a z.val = A z.val)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ U)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (eta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (Theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (heta : ContDiff ℝ ∞ eta) (hTheta : ContDiff ℝ ∞ Theta)
    (hetas : tsupport eta ⊆ tsupport psi) (hThetas : tsupport Theta ⊆ tsupport psi)
    (hetaRead : ∀ z ∈ U, eta z = nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f) z)
    (hThetaRead : ∀ z ∈ U, Theta z = nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z)
    (hread : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, z.val ∈ U →
      f (coverPoint nu (S.atlas.charts s).chart z) = actualNormalRowScalarTest S s z r
        (actualNormalDensityNormalizedTest S s (actualScalarCoefficientTest out psi) z.val) ∧
      F (coverPoint nu (S.atlas.charts s).chart z) = actualNormalRowTwoTest S s z0 z r
        (actualNormalDensityNormalizedTest S s (actualScalarCoefficientTest out psi) z.val))
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
    EqOn (actualNormalTransposeScalarKernel S hS s z0 eta Theta j input)
      (finiteFormalTranspose (actualNormalScalarPrincipalCoefficient S s z0 r out j input)
        (actualNormalLowerScalarMatrix S hS s z0 r out j input) psi
        (EuclideanSpace.basisFun (Fin 4) ℝ)) U := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun z hz => (hUoff hz).1
  apply finiteFormalTranspose_eq_of_test_identity U hU
    (actualNormalScalarPrincipalCoefficient S s z0 r out j input)
    (fun d => (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out j input d).mono hUc)
    (actualNormalLowerScalarMatrix S hS s z0 r out j input) psi
    (actualNormalTransposeScalarKernel S hS s z0 eta Theta j input)
    ((actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out j input).continuousOn.mono hUc)
    hpsi ((actualNormalTransposeScalarKernel_contDiffOn S hS s z0 eta Theta heta hTheta j input).continuousOn.mono hUc)
    (EuclideanSpace.basisFun (Fin 4) ℝ)
  intro phi hphi hphic hphis
  let A := fun z => phi z • actualNormalFrozenOneUnit S s z0 j input
  have hA : ContDiff ℝ ∞ A := hphi.smul contDiff_const
  have hAsp : Function.support A ⊆ Function.support phi := by
    intro z hz
    contrapose! hz
    simp only [Function.mem_support,not_ne_iff] at *
    simp only [A,hz,zero_smul]
  have hAts : tsupport A ⊆ tsupport phi := closure_mono hAsp
  obtain ⟨a,ha,hreadA⟩ := hcomparison A hA (hphic.mono hAsp) (hAts.trans hphis)
  have hgreen := actualNormalIntrinsicGreen_compact_integral S hS s (tsupport psi) hc
    (hs.trans hUc) A eta Theta hA heta hTheta hetas hThetas
  have hpoint (z : Model 4) (hz : z ∈ tsupport psi) :
      actualNormalFullDensity S s z * actualNormalIntrinsicPrimalPairing S hS s A eta Theta z =
        psi z * ((∑ d : Fin 4, actualNormalScalarPrincipalCoefficient S s z0 r out j input d z *
          fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
          actualNormalLowerScalarMatrix S hS s z0 r out j input z * phi z) := by
    have hzU := hs hz
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hUoff hzU⟩
    have hgerm : nativeNormalTensorPullback S s a =ᶠ[𝓝 z] A := by
      filter_upwards [hU.mem_nhds hzU] with y hy
      exact hreadA ⟨y,hUoff hy⟩ hy
    have hp := actualNormalPrimal_modelRow S hS circle0 side anchor s z0 hz0 a ha A f F eta Theta
      zz (hUtail zz hzU) hgerm (hetaRead z hzU) (hThetaRead z hzU) r
      (actualScalarCoefficientTest out psi) (hread zz hzU).1 (hread zz hzU).2
    dsimp only [actualScalarCoefficientTest,zz] at hp
    rw [actualCoefficientDual_smul_pairing] at hp
    rw [actualNormalScalarUnit_coulombRow S hS s z0 hz0 r j out input phi z
      (hphi.differentiable (by simp) z)] at hp
    exact hp.trans (mul_comm _ _)
  have hLzero : ∀ z, z ∉ tsupport psi →
      phi z * actualNormalTransposeScalarKernel S hS s z0 eta Theta j input z = 0 := by
    intro z hz
    rw [actualNormalTransposeScalarKernel,
      actualNormalWeightedTransposePairing_zero S hS s _ eta Theta (tsupport psi) hetas hThetas z hz,mul_zero]
  have hRzero : ∀ z, z ∉ tsupport psi →
      psi z * ((∑ d : Fin 4, actualNormalScalarPrincipalCoefficient S s z0 r out j input d z *
        fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
        actualNormalLowerScalarMatrix S hS s z0 r out j input z * phi z) = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  calc
    _ = ∫ z in tsupport psi, phi z * actualNormalTransposeScalarKernel S hS s z0 eta Theta j input z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hLzero).symm
    _ = ∫ z in tsupport psi, actualNormalWeightedTransposePairing S hS s A eta Theta z := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact (actualNormalWeightedTranspose_scalarUnit S hS s z0 eta Theta j input phi z).symm
    _ = ∫ z in tsupport psi, actualNormalFullDensity S s z * actualNormalIntrinsicPrimalPairing S hS s A eta Theta z :=
      hgreen.2.2
    _ = ∫ z in tsupport psi, psi z * ((∑ d : Fin 4,
        actualNormalScalarPrincipalCoefficient S s z0 r out j input d z *
          fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
          actualNormalLowerScalarMatrix S hS s z0 r out j input z * phi z) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hc.isCompact.measurableSet] with z hz
      exact hpoint z hz
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hRzero

#print axioms actualNormalRowKernel_formalTranspose
end KnotHolonomy.ContractRevision20261029.ActualNormalRowFormalIdentification
end
