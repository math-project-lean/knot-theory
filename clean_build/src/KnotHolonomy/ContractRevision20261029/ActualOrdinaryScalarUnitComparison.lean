import KnotHolonomy.ContractRevision20261029.ActualOrdinaryLowerRows

/-! Exact smooth scalar-unit comparison for the full original ordinary
Coulomb operator. The derivative row is the SAME actual principal matrix;
the scalar lower matrix retains all reference and Levi-Civita terms. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryScalarUnitComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryFourRowReadout ActualOrdinaryReadoutNaturality ActualOrdinaryCoulombCoefficients
open ActualOrdinaryLowerRows ActualOrdinaryReferenceCoefficients ActualOrdinaryRankTwoGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

theorem ordinaryOneDerivative_scalar_value
    (q : ASDGeometry.Complement S.completion) (phi : Model 4 → ℝ) (z : Model 4)
    (hphi : DifferentiableAt ℝ phi z) (v : Fin 4 → AdjointModel) (a b : Fin 4) :
    ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
      (fun b y => phi y • v b) a b z =
      fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ a) • v b +
        phi z • actualOrdinaryRemainderLinear S q z a b v := by
  have hd : fderiv ℝ (fun y => phi y • v b) z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ a) • v b := by
    simpa only [ContinuousLinearMap.smulRight_apply] using congrArg
      (fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ a)) (hphi.hasFDerivAt.smul_const (v b)).fderiv
  rw [ordinaryOneDerivative,hd,actualOrdinaryRemainderLinear_apply]
  simp only [map_smul,smul_sub,Finset.smul_sum,smul_comm _ (phi z)]
  abel

theorem ordinaryFourJetReadout_one_principal_sum
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) (j r : Fin 4)
    (v : Fin 4 → AdjointModel) :
    ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
      (fun a b => nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b • v a) r =
      ∑ d : Fin 4, actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z • v d := by
  let M (d : Fin 4) : Fin 4 → Fin 4 → AdjointModel := fun a b =>
    ((if a=d then (1 : ℝ) else 0) * nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b) • v d
  have he : (fun a b => nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b • v a) =
      ∑ d : Fin 4, M d := by
    funext a b
    simp only [M,Finset.sum_apply,ite_mul,one_mul,zero_mul,ite_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [he]
  change ordinaryFourJetReadoutLinear S.completion S.metricData.metric q z0 z r (∑ d : Fin 4, M d) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact ordinaryFourJetReadout_principal_vector S.completion S.metricData.metric q z0 z j d r (v d)

theorem actualOrdinaryCoulomb_scalarUnit_vector
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) (r j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (phi : Model 4 → ℝ)
    (hphi : DifferentiableAt ℝ phi z) :
    ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
      (fun a b => ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
        (fun b y => phi y • actualOrdinaryFrozenArrayUnit S q z0 j input b) a b z) r =
      (∑ d : Fin 4, actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z •
        (fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d) • ASDDomains.coefficientBasis input)) +
      phi z • actualOrdinaryLowerRowLinear S q z0 z r (actualOrdinaryFrozenArrayUnit S q z0 j input) := by
  let v := actualOrdinaryFrozenArrayUnit S q z0 j input
  have he : (fun a b => ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
        (fun b y => phi y • v b) a b z) =
      (fun a b => nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b •
        (fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ a) • ASDDomains.coefficientBasis input)) +
        phi z • (fun a b => actualOrdinaryRemainderLinear S q z a b v) := by
    funext a b
    rw [ordinaryOneDerivative_scalar_value S q phi z hphi v a b]
    change fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ a) •
        (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b • ASDDomains.coefficientBasis input) +
        phi z • actualOrdinaryRemainderLinear S q z a b v =
      nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b •
        (fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ a) • ASDDomains.coefficientBasis input) +
        phi z • actualOrdinaryRemainderLinear S q z a b v
    rw [smul_comm (fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ a))
      (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b)]
  rw [he,ordinaryFourJetReadout_add,ordinaryFourJetReadout_smul,
    ordinaryFourJetReadout_one_principal_sum]
  rfl

theorem actualOrdinaryCoulomb_scalarUnit
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) (r j : Fin 4)
    (out input : Fin ASDDomains.coefficientDimension) (phi : Model 4 → ℝ)
    (hphi : DifferentiableAt ℝ phi z) :
    ASDDomains.coefficientBasis.repr
      (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
          (fun b y => phi y • actualOrdinaryFrozenArrayUnit S q z0 j input b) a b z) r) out =
      (∑ d : Fin 4,
        (if input=out then actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z else 0) *
          fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
        actualOrdinaryLowerScalarMatrix S q z0 r out j input z * phi z := by
  have hv := congrArg (ASDDomains.coefficientBasis.coord out)
    (actualOrdinaryCoulomb_scalarUnit_vector S q z0 z r j input phi hphi)
  by_cases hio : input=out
  · subst input
    simpa [Module.Basis.coord_apply,actualOrdinaryLowerScalarMatrix,mul_comm] using hv
  · simpa [Module.Basis.coord_apply,actualOrdinaryLowerScalarMatrix,hio,Ne.symm hio,mul_comm] using hv

#print axioms ordinaryOneDerivative_scalar_value
#print axioms actualOrdinaryCoulomb_scalarUnit_vector
#print axioms actualOrdinaryCoulomb_scalarUnit
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryScalarUnitComparison
end
