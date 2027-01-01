import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalWeakIntegral
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalL2
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowFormalIdentification
import KnotHolonomy.ContractRevision20261029.ActualNormalRowSourcePairing

/-! The actual normalized ordinary row test retains the original full
scalar/selfdual maximal source. Its scalar readout is exactly the SAME
locally L2 source already obtained from the original boundary carrier. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowSourcePairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeAdjointChartIsometry NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryPhysicalFourRows
open ActualOrdinaryDualRowTests ActualOrdinaryRowTestModels ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open ActualOrdinaryPhysicalSource ActualOrdinaryMaximalWeakIntegral ActualCoefficientDualTests
open ActualNormalRowSourcePairing ActualPhysicalIntrinsicWeakIdentity
open ActualSupportedEndSuspension ActualSupportedEndSource ActualSelfDualMetricDualPairing ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryFrozenArray_repr
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 1) (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr
      (actualOrdinaryFrozenArray S q z0
        (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z) j) out =
      actualOrdinaryFrozenScalarValue S q z0 T j out z := by
  change (ASDDomains.coefficientBasis.coord out)
    (∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j •
      ordinaryTensorCoefficient S q T (fun _ => i) z) = _
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,
    ordinaryTensorCoefficient_repr S q T _ out z hz,actualOrdinaryFrozenScalarValue]

theorem actualOrdinarySourceFourRows_repr
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (b : CovariantTensor S.bundle 0) (T : CovariantTensor S.bundle 2)
    (B : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (hBT : B.toContinuousMultilinearMap = T ((extChartAt (𝓡 4) q).symm z))
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr
      (actualOrdinarySourceFourRows S q z0 z hz (b ((extChartAt (𝓡 4) q).symm z) Fin.elim0) B r) out =
      actualOrdinaryScalarSourceRows S q z0 b T r out z := by
  let x := (extChartAt (𝓡 4) q).symm z
  let I := chartIsometry S.bundle S.adjoint q x hz.2
  have h0 : ordinaryTensorCoefficient S q b Fin.elim0 z = I (b x Fin.elim0) := by
    rw [ordinaryTensorCoefficient_isometry S q b Fin.elim0 z hz]
    exact congrArg (fun v => I (b x v)) (Subsingleton.elim _ _)
  have h2 (i j : Fin 4) :
      I (B ![ordinaryFrozenPhysicalFrame S q z0 z i,ordinaryFrozenPhysicalFrame S q z0 z j]) =
        ∑ a : Fin 4, ∑ c : Fin 4,
          (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 a i *
            nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 c j) •
            ordinaryTensorCoefficient S q T ![a,c] z := by
    have hp := congrArg I (twoTensor_fixed_coordinates (T x) (chartFrame q z)
      (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) i j)
    simp only [map_sum,map_smul] at hp
    simp only [ordinaryTensorCoefficient_two_isometry S q z hz]
    calc
      _ = I (T x ![ordinaryFrozenPhysicalFrame S q z0 z i,ordinaryFrozenPhysicalFrame S q z0 z j]) := by
        rw [← hBT]
        rfl
      _ = _ := hp
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualOrdinarySourceFourRows,actualOrdinaryScalarSourceRows,Fin.cases_zero,map_neg,
      Finsupp.neg_apply]
    rw [← h0]
    exact congrArg Neg.neg (ordinaryTensorCoefficient_repr S q b Fin.elim0 out z hz)
  · have hk : fourRowLowIndex k = Fin.castLE (by decide : 3 ≤ 6) k := by
      fin_cases k <;> rfl
    change (ASDDomains.coefficientBasis.coord out)
      (I ((2 : ℝ) • B ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)),
        ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond (fourRowLowIndex k))])) = _
    rw [map_smul,h2]
    simp only [map_smul,map_sum,smul_eq_mul,Module.Basis.coord_apply,
      ordinaryTensorCoefficient_repr S q T _ out z hz,actualOrdinaryScalarSourceRows,Fin.cases_succ,hk]

theorem actualOrdinaryEndSource_row
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (psi : Model 4 → ℝ)
    (hf : f ((extChartAt (𝓡 4) q).symm z) = actualOrdinaryRowScalarTest S q z hz r
      (actualOrdinaryDensityNormalizedTest S q (actualScalarCoefficientTest out psi) z))
    (hF : F ((extChartAt (𝓡 4) q).symm z) = actualOrdinaryRowTwoTest S q z0 z hz r
      (actualOrdinaryDensityNormalizedTest S q (actualScalarCoefficientTest out psi) z)) :
    actualOrdinaryEndSource S circle0 side anchor q u w chi chiTime f F z =
      actualOrdinaryScalarSourceRows S q z0
        (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
        (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime)
        r out z * psi z := by
  let x := (extChartAt (𝓡 4) q).symm z
  let b := actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
  let T := actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime
  obtain ⟨B,hBT,hB⟩ := actualSignedEndTwoSource_selfDualAt S hS circle0 side anchor
    u w chi chiTime x hztail
  change B.toContinuousMultilinearMap = T x at hBT
  have hphysical := actualIntrinsicSourcePairing_ordinary S hS circle0 side anchor q z hz hztail
    u w chi chiTime f F
  change _ = actualOrdinaryEndSource S circle0 side anchor q u w chi chiTime f F z at hphysical
  rw [← hphysical]
  unfold actualIntrinsicSourcePairing
  have hmetric := actualEndFrame_twoform_pairing_metric S hS circle0 side anchor x hztail
    (T x) ((F x).toContinuousMultilinearMap)
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap] at hmetric
  rw [hmetric]
  change _ * (inner ℝ (b x Fin.elim0) (f x) +
    ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x j])
      (F x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x j])) = _
  rw [← hBT,hf,hF]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  have hp := actualOrdinaryRowTest_source_pairing S q z0 z hz (b x Fin.elim0) B hB r
    (actualOrdinaryDensityNormalizedTest S q (actualScalarCoefficientTest out psi) z)
  unfold orderedTwoPairing at hp
  rw [hp]
  unfold actualOrdinaryDensityNormalizedTest
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀,one_mul]
  · change inner ℝ (actualOrdinarySourceFourRows S q z0 z hz (b x Fin.elim0) B r)
      (psi z • actualCoefficientDual out) = _
    rw [actualCoefficientDual_smul_pairing,actualOrdinarySourceFourRows_repr S q z0 z hz b T B hBT r out]
  · exact (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz.1)).ne'

#print axioms actualOrdinaryFrozenArray_repr
#print axioms actualOrdinarySourceFourRows_repr
#print axioms actualOrdinaryEndSource_row
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowSourcePairing
end
