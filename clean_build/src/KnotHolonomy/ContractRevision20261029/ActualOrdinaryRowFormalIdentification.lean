import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeCompactSupport
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricPrimal
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryScalarUnitComparison
import KnotHolonomy.ContractRevision20261029.ActualFiniteFormalAdjointIdentification
import KnotHolonomy.ContractRevision20261029.ActualCoefficientDualTests

/-! The actual physical ordinary-row transpose has precisely the formal
adjoint of the original principal symbol and full lower matrix. Compact
Green and arbitrary-array metric primal readback discharge the comparison;
no derivative or H1 of the rough maximal field is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowFormalIdentification
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryCoulombCoefficients ActualOrdinaryLowerRows
open ActualOrdinaryReferenceCoefficients ActualOrdinaryRankTwoGreen ActualOrdinaryReferenceGreen
open ActualOrdinaryFourRowReadout ActualOrdinaryScalarUnitComparison ActualOrdinaryMetricPrimal
open ActualOrdinaryDualRowTests ActualOrdinaryRowTestModels ActualOrdinaryTransposeScalarKernel
open ActualOrdinaryTransposeCompactSupport ActualFiniteFormalAdjointIdentification ActualCoefficientDualTests
open ActualScalarTestCovariantReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryScalarPrincipalCoefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (d : Fin 4) (z : Model 4) : ℝ :=
  if input=out then actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z else 0

theorem actualOrdinaryScalarPrincipalCoefficient_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (d : Fin 4) :
    ContDiffOn ℝ ∞ (actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input d)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  have htarget : chartDomain AdjointModel (V := Fiber S.bundle) q ⊆ (extChartAt (𝓡 4) q).target :=
    fun _ hz => hz.1
  change ContDiffOn ℝ ∞ (fun z => if input=out then
    actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z else 0)
      (chartDomain AdjointModel (V := Fiber S.bundle) q)
  by_cases h : input=out
  · simpa only [if_pos h] using
      (actualOrdinaryCoulombCoefficient_contDiffOn S.completion S.metricData.metric q z0 r j d).mono
        htarget
  · simpa only [if_neg h] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : ℝ))
        (chartDomain AdjointModel (V := Fiber S.bundle) q))

theorem actualOrdinaryRowKernel_formalTranspose
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUchart : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ U)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (eta : Model 4 → AdjointModel) (Theta : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (heta : ContDiff ℝ ∞ eta) (hTheta : ∀ c d, ContDiff ℝ ∞ (Theta c d))
    (hetas : tsupport eta ⊆ tsupport psi) (hThetas : ∀ c d, tsupport (Theta c d) ⊆ tsupport psi)
    (hetaRead : ∀ z ∈ U, eta z =
      ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z)
    (hThetaRead : ∀ z ∈ U, ∀ c d, Theta c d z =
      ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![c,d] z)
    (hread : ∀ z (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q), z ∈ U →
      f ((extChartAt (𝓡 4) q).symm z) = actualOrdinaryRowScalarTest S q z hz r
        (actualOrdinaryDensityNormalizedTest S q (actualScalarCoefficientTest out psi) z) ∧
      F ((extChartAt (𝓡 4) q).symm z) = actualOrdinaryRowTwoTest S q z0 z hz r
        (actualOrdinaryDensityNormalizedTest S q (actualScalarCoefficientTest out psi) z))
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
    EqOn (actualOrdinaryTransposeScalarKernel S q z0 eta Theta j input)
      (finiteFormalTranspose (actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input)
        (actualOrdinaryLowerScalarMatrix S q z0 r out j input) psi
        (EuclideanSpace.basisFun (Fin 4) ℝ)) U := by
  apply finiteFormalTranspose_eq_of_test_identity U hU
    (actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input)
    (fun d => (actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out j input d).mono hUchart)
    (actualOrdinaryLowerScalarMatrix S q z0 r out j input) psi
    (actualOrdinaryTransposeScalarKernel S q z0 eta Theta j input)
    ((actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out j input).continuousOn.mono hUchart)
    hpsi ((actualOrdinaryTransposeScalarKernel_continuousOn S q z0 eta Theta heta hTheta j input).mono hUchart)
    (EuclideanSpace.basisFun (Fin 4) ℝ)
  intro phi hphi hphic hphis
  let v := fun b z => phi z • actualOrdinaryFrozenArrayUnit S q z0 j input b
  have hv (b : Fin 4) : ContDiff ℝ ∞ (v b) := hphi.smul contDiff_const
  have hgreen := actualOrdinaryReferenceGreen_compact_integral S q (tsupport psi) hc
    (hs.trans hUchart) v eta Theta hv heta hTheta hetas hThetas
  have hpoint (z : Model 4) (hz : z ∈ tsupport psi) :
      actualOrdinaryWeightedPrimal S q v eta Theta z =
        psi z * ((∑ d : Fin 4, actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input d z *
          fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
          actualOrdinaryLowerScalarMatrix S q z0 r out j input z * phi z) := by
    have hzU := hs hz
    have hzC := hUchart hzU
    have hTh : (fun c d => Theta c d z) =
        (fun c d => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![c,d] z) := by
      funext c d
      exact hThetaRead z hzU c d
    rw [actualOrdinaryWeightedPrimal_eq_jet,hetaRead z hzU,hTh,
      actualOrdinaryWeightedJet_normalized_any_array S q z0 z hzC _ f F r
        (actualScalarCoefficientTest out psi) (hread z hzC hzU).1 (hread z hzC hzU).2]
    change inner ℝ (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
      (fun a b => ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
        (fun b y => phi y • actualOrdinaryFrozenArrayUnit S q z0 j input b) a b z) r)
        (psi z • actualCoefficientDual out) = _
    rw [actualCoefficientDual_smul_pairing,actualOrdinaryCoulomb_scalarUnit S q z0 z r j out input phi
      (hphi.differentiable (by simp) z)]
    exact mul_comm _ _
  have hLzero : ∀ z, z ∉ tsupport psi →
      phi z * actualOrdinaryTransposeScalarKernel S q z0 eta Theta j input z = 0 := by
    intro z hz
    rw [actualOrdinaryTransposeScalarKernel,
      actualOrdinaryWeightedTranspose_zero S q _ eta Theta (tsupport psi) hetas hThetas z hz,mul_zero]
  have hRzero : ∀ z, z ∉ tsupport psi →
      psi z * ((∑ d : Fin 4, actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input d z *
        fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
        actualOrdinaryLowerScalarMatrix S q z0 r out j input z * phi z) = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  calc
    _ = ∫ z in tsupport psi, phi z * actualOrdinaryTransposeScalarKernel S q z0 eta Theta j input z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hLzero).symm
    _ = ∫ z in tsupport psi, actualOrdinaryWeightedTranspose S q v eta Theta z := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact (actualOrdinaryWeightedTranspose_scalarUnit S q z0 eta Theta j input phi z).symm
    _ = ∫ z in tsupport psi, actualOrdinaryWeightedPrimal S q v eta Theta z := hgreen.2.2
    _ = ∫ z in tsupport psi, psi z * ((∑ d : Fin 4,
        actualOrdinaryScalarPrincipalCoefficient S q z0 r out j input d z *
          fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
          actualOrdinaryLowerScalarMatrix S q z0 r out j input z * phi z) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hc.isCompact.measurableSet] with z hz
      exact hpoint z hz
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hRzero

#print axioms actualOrdinaryScalarPrincipalCoefficient_contDiffOn
#print axioms actualOrdinaryRowKernel_formalTranspose
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowFormalIdentification
end
