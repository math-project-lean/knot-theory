import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceCoefficients
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryScalarGreen

/-! Vector coefficients of the SAME original native covariant tensor.
The reference operator is the original one, and every tensor slot keeps
its original Levi-Civita correction. No new derivative is selected. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryNativeCovariant
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryConnectionOperator
open ActualOrdinaryReferenceCoefficients ActualOrdinaryRankTwoGreen
open ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryNativeCovariant_coefficient {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (d : Fin 4) (index : Fin p → Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryTensorCoefficient S q
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        (Fin.cases d index) z =
      fderiv ℝ (ordinaryTensorCoefficient S q T index) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d) +
      actualOrdinaryReferenceCoefficients S q z (EuclideanSpace.basisFun (Fin 4) ℝ d)
        (ordinaryTensorCoefficient S q T index z) -
      ∑ slot : Fin p, ∑ j : Fin 4, christoffel S.metricData.metric q z j d (index slot) •
        ordinaryTensorCoefficient S q T (Function.update index slot j) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualOrdinaryReferenceCoefficients_basis,actualOrdinaryReferenceMatrix_eq_original S q d z hz]
  let b := ASDDomains.coefficientBasis
  apply b.repr.injective
  ext out
  have hc {k : ℕ} (A : CovariantTensor S.bundle k) (idx : Fin k → Fin 4)
      (l : Fin ASDDomains.coefficientDimension) :
      b.repr (ordinaryTensorCoefficient S q A idx z) l =
        tensorCoefficient AdjointModel b A q idx l z :=
    ordinaryTensorCoefficient_repr S q A idx l z hz
  have hd := ordinaryTensorCoefficient_repr_fderiv S q T index out z
    (EuclideanSpace.basisFun (Fin 4) ℝ d) hT hz
  have hB := ordinaryReferenceOperator_repr S q z hz d
    (ordinaryTensorCoefficient S q T index z) out
  have h := nativeCovariantTensor_coefficient_formula AdjointModel b S.metricData.metric
    S.nativeAdjoint.val T hT q z hz d index out
  simp only [map_add,map_sub,map_sum,map_smul,Finsupp.add_apply,Finsupp.sub_apply,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  dsimp only [b] at hc h ⊢
  rw [hc,← hd,hB]
  simp only [hc]
  exact h

theorem actualOrdinaryNativeOne_coefficient
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (a b : Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryTensorCoefficient S q
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        ![a,b] z =
      ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
        (fun j => ordinaryTensorCoefficient S q T (fun _ => j)) a b z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hidx : (Fin.cases a (fun _ : Fin 1 => b) : Fin 2 → Fin 4) = ![a,b] := by
    funext j
    fin_cases j <;> rfl
  have hu (j : Fin 4) : Function.update (fun _ : Fin 1 => b) 0 j = (fun _ => j) := by
    funext l
    fin_cases l
    simp
  simpa only [hidx,Fin.sum_univ_one,hu,ordinaryOneDerivative] using
    actualOrdinaryNativeCovariant_coefficient S q T hT a (fun _ => b) z hz

theorem actualOrdinaryNativeTwo_coefficient
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 2)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (a b c : Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryTensorCoefficient S q
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        ![a,b,c] z =
      ordinaryTwoDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
        (fun j k => ordinaryTensorCoefficient S q T ![j,k]) a b c z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hidx : (Fin.cases a ![b,c] : Fin 3 → Fin 4) = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  have hu0 (j : Fin 4) : Function.update ![b,c] 0 j = ![j,c] := by
    funext l
    fin_cases l <;> simp
  have hu1 (j : Fin 4) : Function.update ![b,c] 1 j = ![b,j] := by
    funext l
    fin_cases l <;> simp
  have h := actualOrdinaryNativeCovariant_coefficient S q T hT a ![b,c] z hz
  simpa only [hidx,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hu0,hu1,
    ordinaryTwoDerivative,sub_add_eq_sub_sub] using h

#print axioms actualOrdinaryNativeCovariant_coefficient
#print axioms actualOrdinaryNativeOne_coefficient
#print axioms actualOrdinaryNativeTwo_coefficient
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryNativeCovariant
end

