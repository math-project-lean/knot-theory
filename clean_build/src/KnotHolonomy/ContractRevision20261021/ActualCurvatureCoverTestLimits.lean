import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverTestConvergence
import KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureTestLimits

/-! The SAME original core sequence supplies all compact-test limits of
its full-cover curvature and actual cyclic Bianchi source. Every input
is discharged from the original jetMap limit and the fixed original B;
no nonlinear approximation or additional representative is selected. -/
/-! E21 SOURCE CANDIDATE. The full-cover curvature is the SAME actual F
used by physical representation and ASD. Exact cyclic Jacobi cancellation
occurs before the compact-test limit, leaving only linear and L2-times-L2
tests of the SAME zero/first core sequence and the SAME reference B.
No global L4, full F L2 convergence, or new analytic input is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverTestLimits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance e21CoverCurvatureTestMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance e21CoverCurvatureTestBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCore_coverCurvature_testConvergence
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1) (sequence N)) atTop (𝓝 u.val.val)) :
    (∀ (index : Fin 2 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      nativeCompactTestConvergence (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (originalCoreCoverCurvature S hS s (S.order-1) (sequence N)) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (actualCoverCurvature S hS s u) index out)) ∧
    ∀ (i j k : Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      nativeCompactTestConvergence (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
        (fun N => nativeModelCurvatureBianchiSource KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (referenceCoverCoefficients S hS s)
          (originalCoreCoverTensorJet S hS s 1 (S.order-1) (sequence N) 0)
          (originalCoreCoverCurvature S hS s (S.order-1) (sequence N)) i j k out)
        (nativeModelCurvatureBianchiSource KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (referenceCoverCoefficients S hS s) (canonicalCoverTensor S hS s 1 (S.order-1) u.val 0)
          (actualCoverCurvature S hS s u) i j k out) := by
  have hm : 4 ≤ S.order := hS.order_admissible
  simp only [actualCoverCurvature_eq_canonical_polynomial]
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let aN : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
    fun N => originalCoreCoverTensorJet S hS s 1 (S.order-1) (sequence N) 0
  let dN : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
    fun N => originalCoreCoverTensorJet S hS s 1 (S.order-1) (sequence N) 1
  let a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
    canonicalCoverTensor S hS s 1 (S.order-1) u.val 0
  let da : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
    canonicalCoverTensor S hS s 1 (S.order-1) u.val ⟨1,by omega⟩
  let R := recoveredCoverTensor (referenceCoverCoefficients S hS s)
  have hRC (index : Fin 2 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      ContDiffOn ℝ ∞ (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis R index out) U :=
    nativeModelScalarTensorCoefficient_contDiffOn KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U R
      (referenceCoverTensor_contDiffOn S hS s) index out
  have hRLocal (index : Fin 2 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      LocallyL2 U (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis R index out) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _ ((hRC index out).continuousOn.mono hCU)
  have haTest (index : Fin 1 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (aN N) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a index out) :=
    originalCore_canonicalCoverScalar_testConvergence S hS q₀ s 1 (S.order-1) sequence u.val hconv 0 index out
  have hdTest (index : Fin 2 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (dN N) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis da index out) :=
    originalCore_canonicalCoverScalar_testConvergence S hS q₀ s 1 (S.order-1) sequence u.val hconv
      ⟨1,by omega⟩ index out
  have hAA (index : Fin 2 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelTensorCommutator (aN N) (aN N)) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelTensorCommutator a a) index out) := by
    apply nativeModelTensorCommutator_compactTestConvergence KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U aN aN a a
    intro index out index' out'
    exact originalCore_canonicalCoverScalar_product_testConvergence S hS q₀ s 1 (S.order-1)
      sequence u.val hconv 0 0 index out index' out'
  have hF (index : Fin 2 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelWeakCurvature (aN N) (dN N) R) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelWeakCurvature a da R) index out) :=
    nativeModelWeakCurvature_compactTestConvergence KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U
      aN dN a da R hRLocal hdTest hAA index out
  have hAR (index : Fin 3 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelTensorCommutator (aN N) R) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelTensorCommutator a R) index out) := by
    apply nativeModelTensorCommutator_compactTestConvergence KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U aN (fun _ => R) a R
    intro index out index' out'
    have h := nativeCompactTestConvergence_mul_continuousOn (haTest index out)
      (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis R index' out')
      (hRC index' out').continuousOn
    exact nativeCompactTestConvergence_congr h (fun _ _ => mul_comm _ _) (fun _ => mul_comm _ _)
  have hAD (index : Fin 3 → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelTensorCommutator (aN N) (dN N)) index out)
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeModelTensorCommutator a da) index out) := by
    apply nativeModelTensorCommutator_compactTestConvergence KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U aN dN a da
    intro index out index' out'
    exact originalCore_canonicalCoverScalar_product_testConvergence S hS q₀ s 1 (S.order-1)
      sequence u.val hconv 0 ⟨1,by omega⟩ index out index' out'
  refine ⟨hF,?_⟩
  intro i j k out
  exact nativeCompactTestConvergence_neg
    (nativeModelCurvatureLower_cyclic_compactTestConvergence KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis U
      (referenceCoverCoefficients S hS s) (referenceCoverCoefficients_condition S hS s).1
      aN dN a da R hF hAR hAD i j k out)

#print axioms actualCore_coverCurvature_testConvergence
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverTestLimits
