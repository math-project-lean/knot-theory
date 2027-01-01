import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakCovariantTensor

/-! The SAME genuine weak ordinary partials in the one fixed frozen
frame. All transforms are finite constant sums and the actual P0/Q0
inverse is used; no rough field or moving frame is differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryFrozenWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryMaximalL2 ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryFrozenPartial (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4) (z : Model 4) : ℝ :=
  ∑ b : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b j * G b out d z

theorem actualOrdinaryFrozenPartial_memLp (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (hG : ∀ j out d, MemLp (G j out d) 2 volume)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4) :
    MemLp (actualOrdinaryFrozenPartial S q z0 G j out d) 2 volume :=
  memLp_finsetSum _ (fun b _ => (hG b out d).const_mul _)

theorem actualOrdinaryFrozenPartial_weak
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (V : Set (Model 4)) (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (hG : ∀ j out d, MemLp (G j out d) 2 volume)
    (hT : ∀ j out, LocallyL2 V (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out))
    (hweak : ∀ j out d (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ V → (∫ z, G j out d z*test z) =
        -(∫ z, tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)))
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (htc : HasCompactSupport test)
    (hts : tsupport test ⊆ V) :
    (∫ z, actualOrdinaryFrozenPartial S q z0 G j out d z*test z) =
      -(∫ z, actualOrdinaryFrozenScalarValue S q z0 T j out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  have hIG (b : Fin 4) : Integrable (fun z => G b out d z*test z) :=
    (hG b out d).integrable_mul (htest.continuous.memLp_of_hasCompactSupport htc : MemLp test 2 volume)
  have hIT (b : Fin 4) : Integrable (fun z =>
      tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => b) out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
    apply nativeLocalL2_testPairing_integrable V _ (hT b out) (tsupport test) htc hts _
      ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  simp_rw [actualOrdinaryFrozenPartial,actualOrdinaryFrozenScalarValue,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun b _ => (hIG b).const_mul _),
    integral_finsetSum _ (fun b _ => (hIT b).const_mul _)]
  simp_rw [integral_const_mul,hweak _ out d test htest htc hts,mul_neg,Finset.sum_neg_distrib]

theorem actualOrdinaryFrozenPartial_vector
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (j d : Fin 4) (z : Model 4) :
    (∑ out : Fin ASDDomains.coefficientDimension,
      actualOrdinaryFrozenPartial S q z0 G j out d z • ASDDomains.coefficientBasis out) =
      fixedMatrixFrame
        (fun b => ∑ out : Fin ASDDomains.coefficientDimension, G b out d z • ASDDomains.coefficientBasis out)
        (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) j := by
  simp only [actualOrdinaryFrozenPartial,fixedMatrixFrame,Finset.sum_smul,Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

theorem actualOrdinaryFrozenPartial_inverse_vector
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (b d : Fin 4) (z : Model 4) :
    (∑ out : Fin ASDDomains.coefficientDimension, G b out d z • ASDDomains.coefficientBasis out) =
      ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b •
        (∑ out : Fin ASDDomains.coefficientDimension,
          actualOrdinaryFrozenPartial S q z0 G j out d z • ASDDomains.coefficientBasis out) := by
  simp only [actualOrdinaryFrozenPartial_vector]
  exact (fixedMatrixFrame_inverse
    (fun l => ∑ out : Fin ASDDomains.coefficientDimension, G l out d z • ASDDomains.coefficientBasis out)
    (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrame_matrix_inverse S.completion S.metricData.metric q z0 hz0).1 b).symm

#print axioms actualOrdinaryFrozenPartial_weak
#print axioms actualOrdinaryFrozenPartial_inverse_vector
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryFrozenWeakPartials
end
