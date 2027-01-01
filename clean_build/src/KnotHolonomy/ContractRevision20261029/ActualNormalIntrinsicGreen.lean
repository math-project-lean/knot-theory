import KnotHolonomy.ContractRevision20261029.ActualNormalScalarGreenIntegral
import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

set_option maxRecDepth 8192

/-! Combined scalar and ordered rank-two Green identity in the SAME
normal metric, reference connection and nu*rho density. The comparison
one-form is smooth here; no regularity of a rough maximal unknown is
assumed. Both compact integrands are absolutely integrable. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor NativeNormalCoverLeviCivita
open NativeCoverCoefficientCurvature NativeNormalCoverCovariantTensor NativeNormalChartVolume
open NativeNormalCoverMetricGram NativeNormalCoverMetricRegularity NativeSmoothNormalCoverMetric
open ActualNormalRankTwoGreen ActualNormalRankTwoIntegration ActualNormalCovariantGreen
open ActualNormalCovariantGreenIntegral ActualNormalScalarGreenIntegral ActualNormalCoverDensity
open ActualNormalIntrinsicReadout

theorem sum_four_block_swap {I J A C : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype C]
    (f : I → J → A → C → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ c, f i j a c) = ∑ a, ∑ c, ∑ i, ∑ j, f i j a c := by
  calc
    _ = ∑ i, ∑ a, ∑ c, ∑ j, f i j a c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualReferenceCover_zero_scalarDerivative
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z) (a : Fin 4) :
    actualReferenceCoverCovariantTensor S hS s f z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ a) =
      modelScalarDerivative (referenceCoverCoefficients S hS s) (fun y => f y Fin.elim0) a z := by
  rw [actualReferenceCoverCovariantTensor,actualModelCovariantTensor_basis]
  have he : (fun _ : Fin 0 => EuclideanSpace.basisFun (Fin 4) ℝ a) = Fin.elim0 := Subsingleton.elim _ _
  simp only [actualModelCovariantCoefficient,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,he,
    modelScalarDerivative,tensor_evaluation_fderiv f z hf]

theorem actualNormalInverseMetric_eq (z : Model 4) :
    modelInverseMetric (actualAtlasCoverSmoothMetric S hS s) z =
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹ := by
  rw [modelInverseMetric,actualAtlasCoverSmoothMetric,actualSmoothNormalCoverMetric_chartMetric]

theorem actualNormalInverseMetric_symm (z : Model 4) (i j : Fin 4) :
    modelInverseMetric (actualAtlasCoverSmoothMetric S hS s) z j i =
      modelInverseMetric (actualAtlasCoverSmoothMetric S hS s) z i j := by
  rw [actualNormalInverseMetric_eq]
  have h : (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z).IsSymm := by
    ext a b
    exact actualCoverMetricTensor_symmetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z _ _
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h.inv

def actualNormalIntrinsicPrimalPairing
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹
  (∑ a : Fin 4, ∑ b : Fin 4, H a b *
    inner ℝ (actualReferenceCoverCovariantTensor S hS s A z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) (f z Fin.elim0)) +
    2 * ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, (H a c*H b d) *
      inner ℝ (actualReferenceCoverCovariantTensor S hS s A z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
        (F z ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d])

theorem actualNormalIntrinsicTranspose_eq_green
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z) :
    (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      actualNormalIntrinsicTransposePairing S hS s A f F z =
      -(modelScalarSecondPairing (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
        (oneCoefficient A) (fun y => f y Fin.elim0) z +
        2*actualNormalGreenSecondPairing S hS s A F z) := by
  let H := modelInverseMetric (actualAtlasCoverSmoothMetric S hS s) z
  have h0 : (∑ i : Fin 4, ∑ j : Fin 4, H i j * inner ℝ (oneCoefficient A i z)
      (modelScalarDerivative (referenceCoverCoefficients S hS s) (fun y => f y Fin.elim0) j z)) =
      ∑ a : Fin 4, ∑ b : Fin 4, H a b * inner ℝ (oneCoefficient A b z)
        (modelScalarDerivative (referenceCoverCoefficients S hS s) (fun y => f y Fin.elim0) a z) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun x => x * inner ℝ (oneCoefficient A b z)
      (modelScalarDerivative (referenceCoverCoefficients S hS s) (fun y => f y Fin.elim0) a z))
      (actualNormalInverseMetric_symm S hS s z a b)
  have h2 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, (H i j*H a c)*
      inner ℝ (oneCoefficient A i z) (actualReferenceCoverCovariantTensor S hS s F z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
          EuclideanSpace.basisFun (Fin 4) ℝ j])) =
      ∑ a : Fin 4, ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (H a c*H i j)*
        inner ℝ (oneCoefficient A i z) (actualReferenceCoverCovariantTensor S hS s F z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
            EuclideanSpace.basisFun (Fin 4) ℝ j]) := by
    rw [sum_four_block_swap]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (H i j) (H a c)]
  simp only [actualNormalIntrinsicTransposePairing,← actualNormalInverseMetric_eq S hS s,
    actualReferenceCover_zero_scalarDerivative S hS s f z hf]
  change _ * (-((∑ i : Fin 4, ∑ j : Fin 4, H i j * inner ℝ (oneCoefficient A i z)
      (modelScalarDerivative (referenceCoverCoefficients S hS s) (fun y => f y Fin.elim0) j z)) +
    2*(∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, (H i j*H a c)*
      inner ℝ (oneCoefficient A i z) (actualReferenceCoverCovariantTensor S hS s F z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
          EuclideanSpace.basisFun (Fin 4) ℝ j])))) = _
  rw [h0,h2]
  simp only [modelScalarSecondPairing,actualNormalGreenSecondPairing,modelVolumeDensity,
    actualAtlasCoverSmoothMetric_sqrt_det,H]
  ring

theorem actualNormalIntrinsicPrimal_eq_green
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hA : DifferentiableAt ℝ A z) :
    (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      actualNormalIntrinsicPrimalPairing S hS s A f F z =
      modelScalarFirstPairing (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
        (oneCoefficient A) (fun y => f y Fin.elim0) z +
        2*actualNormalGreenFirstPairing S hS s A F z := by
  have h1 (a b : Fin 4) : actualReferenceCoverCovariantTensor S hS s A z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      modelOneDerivative (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
        (oneCoefficient A) a b z := by
    rw [oneCoefficient_covariantDerivative _ _ A z hA]
    convert actualModelCovariantTensor_basis (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) A z ![a,b] using 1
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [actualNormalIntrinsicPrimalPairing,← actualNormalInverseMetric_eq S hS s,
    modelScalarFirstPairing,actualNormalGreenFirstPairing,modelVolumeDensity,
    actualAtlasCoverSmoothMetric_sqrt_det,h1,twoCoefficient]
  ring

theorem actualNormalIntrinsicGreen_compact_integral
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPcover : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hfs : tsupport f ⊆ P) (hFs : tsupport F ⊆ P) :
    let rho := fun z => (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z
    IntegrableOn (fun z => rho z*actualNormalIntrinsicTransposePairing S hS s A f F z) P ∧
    IntegrableOn (fun z => rho z*actualNormalIntrinsicPrimalPairing S hS s A f F z) P ∧
    (∫ z in P, rho z*actualNormalIntrinsicTransposePairing S hS s A f F z) =
      ∫ z in P, rho z*actualNormalIntrinsicPrimalPairing S hS s A f F z := by
  let g := actualAtlasCoverSmoothMetric S hS s
  let B := referenceCoverCoefficients S hS s
  have hAc (b : Fin 4) : ContDiff ℝ ∞ (oneCoefficient A b) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)).contDiff.comp hA
  have hfc : ContDiff ℝ ∞ (fun z => f z Fin.elim0) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4) AdjointModel Fin.elim0).contDiff.comp hf
  have hfcs : tsupport (fun z => f z Fin.elim0) ⊆ P := by
    apply closure_minimal ?_ hP.isClosed
    intro z hz
    by_contra hzP
    have hf0 := image_eq_zero_of_notMem_tsupport (fun h => hzP (hfs h))
    apply hz
    simp only [hf0,ContinuousMultilinearMap.zero_apply]
  have hs := modelScalarGreen_compact_integral g B P hP
    ((referenceCoverCoefficients_condition S hS s).1.continuousOn.mono hPcover)
    (fun z hz x y v => (referenceCoverCoefficients_condition S hS s).2.1 z (hPcover hz) v x y)
    (oneCoefficient A) (fun y => f y Fin.elim0) hAc hfc hfcs
  have ht := actualNormalCovariantGreen_compact_integral S hS s P hP hPcover A F hA hF hFs
  have hT := funext (fun z => actualNormalIntrinsicTranspose_eq_green S hS s A f F z
    (hf.differentiable (by simp) z))
  have hL := funext (fun z => actualNormalIntrinsicPrimal_eq_green S hS s A f F z
    (hA.differentiable (by simp) z))
  dsimp only
  rw [hT,hL]
  refine ⟨(hs.2.1.add (ht.2.1.const_mul 2)).neg,hs.1.add (ht.1.const_mul 2),?_⟩
  rw [integral_neg,integral_add hs.2.1 (ht.2.1.const_mul 2),integral_const_mul,
    integral_add hs.1 (ht.1.const_mul 2),integral_const_mul,hs.2.2,ht.2.2]
  ring

#print axioms actualReferenceCover_zero_scalarDerivative
#print axioms actualNormalIntrinsicTranspose_eq_green
#print axioms actualNormalIntrinsicGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicGreen
end
