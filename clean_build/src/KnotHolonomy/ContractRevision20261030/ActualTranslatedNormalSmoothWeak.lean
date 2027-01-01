import KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSelfDualRows
import KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreRows
import KnotHolonomy.ContractRevision20261030.FiniteLocalSmoothFormalTranspose

/-!
SOURCE_ONLY: not elaborated, compiled, or kernel checked.

The literal smooth physical core equation is transported to one fixed
normal-cover patch. The exact translated tensor/reference/LC identity
and the actual trace plus twice-self-dual output dictionary give the
existing full-index principal and lower matrices, independent of c.

Only the test is compactly supported off-axis. The tensor need not have
compact support. Smoothness belongs to the original core input used in
the later dense-limit proof, and is not a hypothesis on the low pair.
The full patch may meet the normal axis; no off-axis compactness of the
physical complement is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSmoothWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeCovariantCalculus NativeTensorTraceLast
open NativeModelCovariantTensor NativeNormalCoverCovariantTensor NativeNormalCoverLeviCivita
open NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualFrozenTwoTensorTrace ActualNormalPhysicalFourRowDictionary ActualNormalOneFormJetExpansion
open ActualNormalLowerCoefficientOperators ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualNormalCoulombValueL2 ActualNormalCoulombCoefficients ActualNormalFourSourceL2
open ActualFiniteWeakSourceIdentification ActualFiniteFormalAdjointIdentification
open ActualTranslatedNormalTensorJet
open KnotHolonomy.ContractRevision20261030
open ActualNormalScalarReadoutLinear ActualNormalSmoothCoreRows FiniteLocalSmoothFormalTranspose
open ActualTranslatedNormalSelfDualRows

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualTranslatedNormalCovariant_frozen_coefficients
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) z.val
        ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] =
      ∑ k : Fin 4, ∑ l : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 k i * nativeNormalFrozenFrameMatrix S s z0 l j) •
          actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s)
            (actualTranslatedNormalTensor S side anchor c hc q0 s T) z.val ![k,l] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [← actualTranslatedNormalTensor_covariant_eq S hS side anchor c hc q0 s T z hend ht hT]
  unfold normalFrozenCoverFrame
  rw [twoTensor_fixed_coordinates]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg (fun w : AdjointModel =>
    (nativeNormalFrozenFrameMatrix S s z0 k i * nativeNormalFrozenFrameMatrix S s z0 l j) • w)
  exact actualModelCovariantTensor_basis (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s)
    (actualTranslatedNormalTensor S side anchor c hc q0 s T) z.val ![k,l]

theorem actualTranslatedNormalSmoothReference_row_coefficient
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ASDDomains.coefficientBasis.repr
      (actualNormalTensorSourceRows S s z0
        (actualTranslatedNormalTensor S side anchor c hc q0 s (nativeTensorTraceLast S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
        (actualTranslatedNormalTensor S side anchor c hc q0 s
          (nativeTensorSelfDualOutput S.bundle S.metricData.metric
            (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
        r z.val) out =
      finiteWeakFirstOrderValue
        (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
          actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
        (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
        (fun i => actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
          (actualTranslatedNormalTensor S side anchor c hc q0 s T))
        (fun i k y => fderiv ℝ (actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
          (actualTranslatedNormalTensor S side anchor c hc q0 s T)) y
            (EuclideanSpace.basisFun (Fin 4) ℝ k)) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let a := actualTranslatedNormalTensor S side anchor c hc q0 s T
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  have ha : DifferentiableAt ℝ a z.val :=
    (actualTranslatedNormalTensor_contDiffAt S side anchor c hc q0 s T z hend hT).differentiableAt (by simp)
  have harray :
      (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s D z.val
        ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) =
      (fun i j => ∑ k : Fin 4, ∑ l : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 k i * nativeNormalFrozenFrameMatrix S s z0 l j) •
          actualModelCovariantCoefficient (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s) a z.val ![k,l]) :=
    funext (fun i => funext (fun j =>
      actualTranslatedNormalCovariant_frozen_coefficients S hS side anchor c hc q0 s z0
        T hT z hend ht i j))
  have hrows := actualTranslatedNormalTensorOutput_fourRows S hS side anchor c hc q0 s z hend ht
    z0 hz0 D r
  rw [harray] at hrows
  have hfirst := actualNormalOneForm_fourRows_expansion S s z0 z.val
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) a ha r
  rw [← actualNormalOneFormLowerOperator_apply S hS s z0 z.val r a] at hfirst
  rw [hrows,hfirst]
  change ASDDomains.coefficientBasis.repr (actualNormalModelCoulombRow S hS s z0 r a z.val) out = _
  exact actualNormalModelCoulombRow_scalar S hS s z0 hz0 a z.val ha r out

theorem actualTranslatedNormalSmoothReference_compact_test
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (V : Set (Model 4)) (hV : IsOpen V)
    (hsub : V ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ V → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c)
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ V ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∫ z, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
      actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
        (actualTranslatedNormalTensor S side anchor c hc q0 s T) z *
        finiteFormalTranspose
          (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
          (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
      ∫ z, ASDDomains.coefficientBasis.repr
        (actualNormalTensorSourceRows S s z0
          (actualTranslatedNormalTensor S side anchor c hc q0 s (nativeTensorTraceLast S.metricData.metric
            (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
          (actualTranslatedNormalTensor S side anchor c hc q0 s
            (nativeTensorSelfDualOutput S.bundle S.metricData.metric
              (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
          r z) out * psi z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) := V ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hU : IsOpen U := hV.inter (S.atlas.charts s).offAxis_open
  have hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun _ hz => hsub hz.1
  let a := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2
  let b := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2
  let f := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 (actualTranslatedNormalTensor S side anchor c hc q0 s T)
  have hlocal : ContDiffOn ℝ ∞ (actualTranslatedNormalTensor S side anchor c hc q0 s T) U := by
    intro z hz
    exact (actualTranslatedNormalTensor_contDiffAt S side anchor c hc q0 s T ⟨z,hz.2⟩
      (hend ⟨z,hz.2⟩ hz.1) hT).contDiffWithinAt
  have h := finiteFormalTranspose_localSmooth_test_identity U hU
    a (fun i k =>
      (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 k).mono hUc)
    b f (fun i =>
      (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn.mono hUc)
    (fun i => actualNormalFrozenScalarCoefficient_contDiffOn S s z0 i.1 i.2 _ U hlocal)
    (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hps
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ U
  · rw [actualTranslatedNormalSmoothReference_row_coefficient S hS side anchor c hc q0 s z0 hz0
      T hT ⟨z,hz.2⟩ (hend ⟨z,hz.2⟩ hz.1) (ht ⟨z,hz.2⟩ hz.1) r out]
  · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport (fun hp => hz (hps hp))
    simp only [hp0,mul_zero]

#print axioms actualTranslatedNormalCovariant_frozen_coefficients
#print axioms actualTranslatedNormalSmoothReference_row_coefficient
#print axioms actualTranslatedNormalSmoothReference_compact_test

end KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSmoothWeak
end
