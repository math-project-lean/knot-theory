import KnotHolonomy.ContractRevision20261029.ActualOrdinaryEndFrame
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakCovariantTensor
import KnotHolonomy.ContractRevision20261029.ActualNormalTransposePairingOperators

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-! The SAME ordinary native model tensor and its full original B/LC
lower operator.  The literal physical first jet is its ordinary derivative
plus this operator; scalar tests retain every lower term. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantModel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients NativeFixedChartTensorAssembly NativeFirstJetCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open ActualOrdinaryChartCoefficients ActualOrdinaryCurvaturePolynomial ActualOrdinaryLowerRows
open ActualOrdinaryReferenceCoefficients ActualOrdinaryNativeCovariant ActualOrdinaryRankTwoGreen
open ActualOrdinaryRankTwoIntegration ActualOrdinaryWeakCovariantTensor
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualOrdinaryModelTensor {p : ℕ} (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z)

theorem actualOrdinaryModelTensor_basis {p : ℕ} (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (z : Model 4) (index : Fin p → Fin 4) :
    actualOrdinaryModelTensor S q T z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      ordinaryTensorCoefficient S q T index z := rfl

theorem actualOrdinaryModelTensor_contDiffOn {p : ℕ} (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T) :
    ContDiffOn ℝ ∞ (actualOrdinaryModelTensor S q T)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  have h := actualModelTensorFromCoefficients_contDiffOn
    (chartDomain AdjointModel (V := Fiber S.bundle) q)
    (fun z index => ordinaryTensorCoefficient S q T index z)
    (fun index => ordinaryTensorCoefficient_contDiffOn S q T index hT)
  apply h.congr
  intro z hz
  exact (actualModelTensorFromCoefficients_reconstruct (actualOrdinaryModelTensor S q T z)).symm

theorem actualOrdinaryModelTensor_compact_memLp {p : ℕ} (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hT : ∀ index out, MemLp
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q index out) 2 (volume.restrict P)) :
    MemLp (actualOrdinaryModelTensor S q T) 2 (volume.restrict P) := by
  have h : MemLp (fun z => actualModelTensorFromCoefficients
      (fun index => ordinaryTensorCoefficient S q T index z)) 2 (volume.restrict P) := by
    apply memLp_finsetSum
    intro index _
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) AdjointModel
      (actualModelTensorMonomial index)).comp_memLp'
        (actualOrdinaryTensorCoefficient_memLp S q T index P hP hPQ (hT index))
  have he : (fun z => actualModelTensorFromCoefficients
      (fun index => ordinaryTensorCoefficient S q T index z)) = actualOrdinaryModelTensor S q T :=
    funext (fun z => actualModelTensorFromCoefficients_reconstruct (actualOrdinaryModelTensor S q T z))
  rwa [he] at h

def actualOrdinaryRemainderOperator (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (a b : Fin 4) : NormalOneTensor →L[ℝ] AdjointModel :=
  (actualOrdinaryReferenceCoefficients S q z (EuclideanSpace.basisFun (Fin 4) ℝ a)).comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) -
    ∑ c : Fin 4, christoffel S.metricData.metric q z c a b •
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ c)

theorem actualOrdinaryRemainderOperator_apply (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (a b : Fin 4) (T : NormalOneTensor) :
    actualOrdinaryRemainderOperator S q z a b T =
      actualOrdinaryRemainderLinear S q z a b
        (fun c => T (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ c)) := by
  simp [actualOrdinaryRemainderOperator,actualOrdinaryRemainderLinear_apply,ContinuousLinearMap.comp_apply]

def actualOrdinaryLowerTensorOperator (q : ASDGeometry.Complement S.completion)
    (z : Model 4) : NormalOneTensor →L[ℝ] NormalTwoTensor :=
  ∑ index : Fin 2 → Fin 4,
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      (actualModelTensorMonomial index)).comp (actualOrdinaryRemainderOperator S q z (index 0) (index 1))

theorem actualOrdinaryLowerTensorOperator_basis (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (T : NormalOneTensor) (a b : Fin 4) :
    actualOrdinaryLowerTensorOperator S q z T
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      actualOrdinaryRemainderLinear S q z a b
        (fun c => T (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ c)) := by
  have he : ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j)) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  change actualModelTensorFromCoefficients
    (fun index : Fin 2 → Fin 4 => actualOrdinaryRemainderOperator S q z (index 0) (index 1) T)
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j)) = _
  rw [actualModelTensorFromCoefficients_basis,actualOrdinaryRemainderOperator_apply]
  rfl

theorem actualOrdinaryLowerTensorOperator_contDiffOn (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (actualOrdinaryLowerTensorOperator S q)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  apply ContDiffOn.sum
  intro index _
  apply contDiffOn_const.clm_comp
  apply (((actualOrdinaryReferenceCoefficients_contDiffOn S q).clm_apply contDiffOn_const).clm_comp
    contDiffOn_const).sub
  apply ContDiffOn.sum
  intro c _
  exact ((ordinaryChristoffel_contDiffOn S.metricData.metric q c (index 0) (index 1)).mono
    (fun _ hz => hz.1)).smul contDiffOn_const

theorem actualOrdinaryFirstJet_model (q : ASDGeometry.Complement S.completion)
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    actualOrdinaryModelTensor S q
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z =
      (fderiv ℝ (actualOrdinaryModelTensor S q a) z).uncurryLeft+
        actualOrdinaryLowerTensorOperator S q z (actualOrdinaryModelTensor S q a z) := by
  rw [actualFirstJetTensor_eq_nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis a ha]
  have hd := ((actualOrdinaryModelTensor_contDiffOn S q a ha).contDiffAt
    ((nativeWeakChartDomain_isOpen AdjointModel q).mem_nhds hz)).differentiableAt (by simp)
  apply actualModelTensor_ext_basis
  intro index
  have he : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ (index 0),EuclideanSpace.basisFun (Fin 4) ℝ (index 1)] := by
    funext j
    fin_cases j <;> rfl
  have hidx : index = ![index 0,index 1] := by
    funext j
    fin_cases j <;> rfl
  conv_lhs => rw [actualOrdinaryModelTensor_basis,hidx,actualOrdinaryNativeOne_coefficient S q a ha _ _ z hz]
  rw [he,ContinuousMultilinearMap.add_apply,actualOrdinaryLowerTensorOperator_basis]
  have hder := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
    (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (index 1))).hasFDerivAt.comp z hd.hasFDerivAt
  have htail : Fin.tail
      ![EuclideanSpace.basisFun (Fin 4) ℝ (index 0),EuclideanSpace.basisFun (Fin 4) ℝ (index 1)] =
      fun _ : Fin 1 => EuclideanSpace.basisFun (Fin 4) ℝ (index 1) := by
    funext j
    fin_cases j
    rfl
  have hh := congrArg (fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))) hder.fderiv
  change fderiv ℝ (ordinaryTensorCoefficient S q a (fun _ => index 1)) z
    (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) = _ at hh
  simp only [ordinaryOneDerivative,actualOrdinaryRemainderLinear_apply,
    ContinuousLinearMap.uncurryLeft_apply,Matrix.cons_val_zero,htail]
  rw [hh]
  simp only [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.apply_apply,
    actualOrdinaryModelTensor_basis,add_sub_assoc]

#print axioms actualOrdinaryModelTensor_contDiffOn
#print axioms actualOrdinaryModelTensor_compact_memLp
#print axioms actualOrdinaryLowerTensorOperator_contDiffOn
#print axioms actualOrdinaryFirstJet_model
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantModel
end
