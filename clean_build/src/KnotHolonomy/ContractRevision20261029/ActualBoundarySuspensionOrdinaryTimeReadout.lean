import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeGreen

/-! Exact ordinary readout of the physical weak time pairing. The same
literal first jet is contracted with the actual variable time field, then
read by the original fiber chart isometry. The rough suspension is never
differentiated in this dictionary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeAdjointChartIsometry
open NativeFirstJetCurvature NativeWeakCurvatureConstruction NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualOrdinaryChartCoefficients ActualOrdinaryNativeCovariant ActualOrdinaryIntrinsicPairing
open ActualOrdinaryTimeGreen ActualOrdinaryWeakGreenData ActualOrdinaryRankTwoGreen ActualOrdinaryEndFrame
open ActualSupportedEndSuspension ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionNormalTimeReadout
open ActualParallelTimeTestAlgebra

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualPhysicalCovariantTimeTest_ordinary
    (q : ASDGeometry.Complement S.completion) (a : CovariantTensor S.bundle 1)
    (ha : SmoothTensor AdjointModel a) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) (d : Fin 4) :
    ordinaryTensorCoefficient S q (actualPhysicalCovariantTimeTest S circle0 side anchor a) (fun _ => d) z =
      actualOrdinaryModelTimeDerivative S circle0 side anchor q
        (fun y => nativeFixedChartModelTensor AdjointModel q a ((extChartAt (𝓡 4) q).symm y)) d z := by
  let x := (extChartAt (𝓡 4) q).symm z
  let J := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
  let D := nativeFixedChartModelTensor AdjointModel q J x
  let X := actualOrdinaryEndFrame S circle0 side anchor q z 0
  have he : ordinaryTensorCoefficient S q (actualPhysicalCovariantTimeTest S circle0 side anchor a) (fun _ => d) z =
      D ![X,EuclideanSpace.basisFun (Fin 4) ℝ d] := by
    rw [ordinaryTensorCoefficient_isometry S q _ (fun _ => d) z hz,
      actualPhysicalCovariantTimeTest_apply,
      chartIsometry_apply,Trivialization.coe_continuousLinearEquivAt_eq]
    change (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ x
      (J x ![actualParallelEndFrame S.completion nu circle0 side anchor 0 x,chartFrame q z d]) =
      (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ x
        (J x (fun j => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ x
          (![X,EuclideanSpace.basisFun (Fin 4) ℝ d] j)))
    congr 2
    funext j
    fin_cases j
    · exact (actualOrdinaryEndFrame_native_inverse S circle0 side anchor q z hz.1 0).symm
    · exact chartFrame_eq_native_symmL q z hz.1 d
  rw [he,modelTwoTensor_firstSlot_basis]
  unfold actualOrdinaryModelTimeDerivative
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  have hidx : ![EuclideanSpace.basisFun (Fin 4) ℝ b,EuclideanSpace.basisFun (Fin 4) ℝ d] =
      (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![b,d] j)) := by
    funext j
    fin_cases j <;> rfl
  rw [hidx]
  change ordinaryTensorCoefficient S q J ![b,d] z = _
  dsimp only [J]
  rw [actualFirstJetTensor_eq_nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis a ha]
  exact actualOrdinaryNativeOne_coefficient S q a ha b d z hz

theorem actualOrdinaryModelTimeDerivative_congr_germ
    (q : ASDGeometry.Complement S.completion)
    (T U : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (he : T =ᶠ[𝓝 z] U) (d : Fin 4) :
    actualOrdinaryModelTimeDerivative S circle0 side anchor q T d z =
      actualOrdinaryModelTimeDerivative S circle0 side anchor q U d z := by
  have hv (b : Fin 4) : (fun y => T y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) =ᶠ[𝓝 z]
      (fun y => U y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) :=
    he.fun_comp (fun A => A (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b))
  simp only [actualOrdinaryModelTimeDerivative,ordinaryOneDerivative,(hv _).fderiv_eq,he.self_of_nhds]

theorem actualBoundarySuspensionMetricPairing_ordinary (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1) :
    actualBoundarySuspensionMetricPairing S circle0 side anchor u chi a ((extChartAt (𝓡 4) q).symm z) =
      ∑ b : Fin 4, ∑ d : Fin 4, ordinaryInverseMetric S.metricData.metric q z b d *
        inner ℝ (actualOrdinaryOneValue S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) b z)
          (ordinaryTensorCoefficient S q a (fun _ => d) z) := by
  exact (actualBoundarySuspensionMetricPairing_originalFiber S hS circle0 side anchor u chi a _ hztail).trans
    (actualEndFrame_oneform_pairing_ordinary S hS circle0 side anchor q z hz hztail _ a)

theorem actualBoundarySuspensionTimePairing_ordinary_model_germ (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (he : (fun y => nativeFixedChartModelTensor AdjointModel q a ((extChartAt (𝓡 4) q).symm y)) =ᶠ[𝓝 z] T) :
    actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
        (actualPhysicalCovariantTimeTest S circle0 side anchor a) ((extChartAt (𝓡 4) q).symm z) =
      ∑ b : Fin 4, ∑ d : Fin 4, ordinaryInverseMetric S.metricData.metric q z b d *
        inner ℝ (actualOrdinaryOneValue S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) b z)
          (actualOrdinaryModelTimeDerivative S circle0 side anchor q T d z) := by
  rw [actualBoundarySuspensionMetricPairing_ordinary S circle0 side anchor hS q z hz hztail]
  simp only [actualPhysicalCovariantTimeTest_ordinary S circle0 side anchor q a ha z hz,
    actualOrdinaryModelTimeDerivative_congr_germ S circle0 side anchor q _ T z he]

#print axioms actualPhysicalCovariantTimeTest_ordinary
#print axioms actualOrdinaryModelTimeDerivative_congr_germ
#print axioms actualBoundarySuspensionMetricPairing_ordinary
#print axioms actualBoundarySuspensionTimePairing_ordinary_model_germ
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeReadout
end
