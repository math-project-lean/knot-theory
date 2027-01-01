import KnotHolonomy.ContractRevision20261029.ActualCoefficientDualTests
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryLowerRows

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the fixed coordinate tests required by the actual core annihilator.
The existing Riesz-dual vectors extract the actual coefficient basis.
The ordinary four-row principal matrices and every reference/LC lower
term are the original ones; no new formal-adjoint operator is defined.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointCoordinateTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualCoefficientDualTests ActualOrdinaryLowerRows ActualOrdinaryNativeCovariant
open ActualOrdinaryReadoutNaturality ActualOrdinaryFourRowReadout ActualOrdinaryCoulombCoefficients
open ActualOrdinaryRankTwoGreen ActualOrdinaryReferenceCoefficients
open ActualOrdinaryRankTwoIntegration

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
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

def actualOrdinaryRieszOneUnit
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 1 → Fin 4 =>
    nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0) •
      actualCoefficientDual out)

theorem actualOrdinaryRieszOneUnit_basis
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (j k : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    actualOrdinaryRieszOneUnit S q z0 j out
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ k) =
      nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j k •
        actualCoefficientDual out :=
  actualModelTensorFromCoefficients_basis _ (fun _ => k)

def actualOrdinaryModelRows
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (r : Fin 4) : AdjointModel :=
  ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
    (fun a b => ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
      (fun j z => T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) a b z) r

theorem actualOrdinaryLowerConstant_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (v : Fin 4 → AdjointModel) :
    ContDiffOn ℝ ∞ (fun z => actualOrdinaryLowerRowLinear S q z0 z r v)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  simp only [actualOrdinaryLowerRowLinear_apply]
  apply ordinaryFourJetReadout_contDiffOn S.completion S.metricData.metric q z0 _
    (fun _ hz => hz.1)
  intro a b
  apply (((actualOrdinaryReferenceCoefficients_contDiffOn S q).clm_apply
    contDiffOn_const).clm_apply contDiffOn_const).sub
  apply ContDiffOn.sum
  intro c _
  exact ((ordinaryChristoffel_contDiffOn S.metricData.metric q c a b).mono
    (fun _ hz => hz.1)).smul contDiffOn_const

theorem actualOrdinaryModelRows_zero_off_support
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∉ tsupport T) (r : Fin 4) :
    actualOrdinaryModelRows S q z0 T z r = 0 := by
  have hv := image_eq_zero_of_notMem_tsupport hz
  have hD (j : Fin 4) : fderiv ℝ
      (fun w => T w (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) z = 0 := by
    have he : (fun w => T w (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) =ᶠ[𝓝 z]
        (fun _ => (0 : AdjointModel)) := by
      filter_upwards [(isClosed_tsupport T).isOpen_compl.mem_nhds hz] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw]
      rfl
    rw [he.fderiv_eq,fderiv_const_apply]
  simp only [actualOrdinaryModelRows,ordinaryOneDerivative,hD,hv,
    ContinuousMultilinearMap.zero_apply,ContinuousLinearMap.zero_apply,map_zero,
    smul_zero,Finset.sum_const_zero,zero_add,sub_zero]
  exact (ordinaryFourJetReadoutLinear S.completion S.metricData.metric q z0 z r).map_zero

/-- The actual compact scalar test yields the transposed principal row
after physical inner pairing; the original lower row remains explicit. -/
theorem actualOrdinaryRieszOneTest_row_pairing
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (z : Model 4) (htest : DifferentiableAt ℝ test z)
    (r : Fin 4) (v : AdjointModel) :
    inner ℝ (actualOrdinaryModelRows S q z0
      (fun w => test w • actualOrdinaryRieszOneUnit S q z0 j out) z r) v =
      (∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) *
            ASDDomains.coefficientBasis.repr v out) +
      test z * inner ℝ
        (actualOrdinaryLowerRowLinear S q z0 z r (fun b =>
          actualOrdinaryRieszOneUnit S q z0 j out
            (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b))) v := by
  let E := actualOrdinaryRieszOneUnit S q z0 j out
  let Q := nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0
  let e := actualCoefficientDual out
  let ev := fun b => E (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)
  let D := fun a b => Q j b • (fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a) • e)
  let R := fun a b => actualOrdinaryRemainderLinear S q z a b ev
  have hv (b : Fin 4) : ev b = Q j b • e :=
    actualOrdinaryRieszOneUnit_basis S q z0 j b out
  have harray : (fun a b => ordinaryOneDerivative S.metricData.metric q
      (actualOrdinaryReferenceCoefficients S q)
      (fun b w => (test w • E) (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) a b z) =
      D + test z • R := by
    funext a b
    simp only [ordinaryOneDerivative,ContinuousMultilinearMap.smul_apply,
      fderiv_smul_const htest,ContinuousLinearMap.smulRight_apply,
      map_smul]
    change (fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a) • ev b) +
      test z • actualOrdinaryReferenceCoefficients S q z
        (EuclideanSpace.basisFun (Fin 4) ℝ a) (ev b) -
      (∑ c : Fin 4, christoffel S.metricData.metric q z c a b • (test z • ev c)) =
      D a b + test z • actualOrdinaryRemainderLinear S q z a b ev
    have hs : (∑ c : Fin 4, christoffel S.metricData.metric q z c a b • (test z • ev c)) =
        test z • (∑ c : Fin 4, christoffel S.metricData.metric q z c a b • ev c) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact smul_comm _ _ _
    have hd : fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a) • ev b = D a b := by
      rw [hv]
      exact smul_comm _ _ _
    rw [hs,actualOrdinaryRemainderLinear_apply,smul_sub,hd]
    abel
  have hp : ordinaryFourJetReadout S.completion S.metricData.metric q z0 z D r =
      ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z •
          (fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) • e) := by
    let Df := fun k d : Fin 4 => if j=k then
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) • e else 0
    have he : D = fun a b => ∑ k : Fin 4, Q k b • Df k a := by
      funext a b
      simp [D,Df]
    rw [he]
    rw [ordinaryFourJetReadout_principal_sum]
    simp only [Df,smul_ite,smul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold actualOrdinaryModelRows
  rw [harray,ordinaryFourJetReadout_add,ordinaryFourJetReadout_smul,hp]
  change inner ℝ ((∑ d : Fin 4,
      actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z •
        (fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d) • e)) +
      test z • actualOrdinaryLowerRowLinear S q z0 z r ev) v = _
  simp only [inner_add_left,sum_inner,real_inner_smul_left]
  have he : inner ℝ e v = ASDDomains.coefficientBasis.repr v out := by
    rw [real_inner_comm]
    exact actualCoefficientDual_pairing out v
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms actualOrdinaryRieszOneUnit_basis
#print axioms actualOrdinaryLowerConstant_contDiffOn
#print axioms actualOrdinaryModelRows_zero_off_support
#print axioms actualOrdinaryRieszOneTest_row_pairing
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointCoordinateTests
end
