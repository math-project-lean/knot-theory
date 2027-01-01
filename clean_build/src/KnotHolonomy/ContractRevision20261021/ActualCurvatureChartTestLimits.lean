import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartTestConvergence
import KnotHolonomy.ContractRevision20261021.ChartCurvatureCyclicTestConvergence
import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureTensor
import KnotHolonomy.ContractRevision20261020.NativeCurvatureBianchiDistribution

/-! SOURCE CANDIDATE. ONE actual E21 core sequence converges in every
ordinary compact curvature/Bianchi-source test to the SAME canonical
physical F and its SAME reference connection. Jacobi is used before the
limit, so only compact L2-times-L2 products and fixed smooth factors are
needed. No old vector Lp, global L4, or independent F is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureChartTestLimits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.ContractRevision20261021.ActualChartTestConvergence
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance chartCurvatureTestsMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance chartCurvatureTestsBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCore_chartCurvature_testConvergence
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.ConnectionCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint S.order)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
      1 (S.order-1) (sequence N)) atTop (𝓝 u.val.val)) (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let aN := fun N => (sequence N).val.val
    let daN := fun N => nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (sequence N).val.val (sequence N).val.property.1
    let Fref := referenceCurvature S u
    (∀ index out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (fun N => tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun x => (actualWeakCurvature S.bundle (aN N) (daN N) Fref x).toContinuousMultilinearMap) q index out)
      (tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q index out)) ∧
    ∀ i j k out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (fun N => nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (aN N) (actualWeakCurvature S.bundle (aN N) (daN N) Fref) q i j k out)
      (nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (canonicalBackground S hS u.val) (actualCurvature S hS u) q i j k out) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm := hS.order_admissible
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let aN : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun N => (sequence N).val.val
  let daN : ℕ → ASDAdjoint.CovariantTensor S.bundle 2 := fun N =>
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (sequence N).val.val (sequence N).val.property.1
  let a := canonicalBackground S hS u.val
  let da := canonicalDerivative S hS u.val
  let Fref := referenceCurvature S u
  have hR := originalReferenceCurvature_smoothTensor S.bundle S.adjoint S.reference S.nativeAdjoint
    Fref (referenceCurvature_represents S u)
  have hRLocal := nativeSmoothTensorCoefficient_locallyL2 AdjointModel b
    (fun x => (Fref x).toContinuousMultilinearMap) hR q
  have haTest (index : Fin 1 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U (fun N => tensorCoefficient AdjointModel b (aN N) q index out)
        (tensorCoefficient AdjointModel b a q index out) :=
    originalCore_canonical_scalar_testConvergence S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 (S.order-1)
      sequence u.val hconv 0 q index out
  have hdTest (index : Fin 2 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U (fun N => tensorCoefficient AdjointModel b (daN N) q index out)
        (tensorCoefficient AdjointModel b da q index out) :=
    originalCore_canonical_scalar_testConvergence S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 (S.order-1)
      sequence u.val hconv ⟨1, by omega⟩ q index out
  have hAA (index : Fin 2 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => tensorCoefficient AdjointModel b (nativeTensorCommutator S.bundle (aN N) (aN N)) q index out)
        (tensorCoefficient AdjointModel b (nativeTensorCommutator S.bundle a a) q index out) := by
    apply actualTensorCommutator_compactTestConvergence S.bundle S.adjoint b aN aN a a q
    intro index out index' out'
    exact originalCore_canonical_scalar_product_testConvergence S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 (S.order-1)
      sequence u.val hconv 0 0 q index out index' out'
  have hF (index : Fin 2 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :=
    actualWeakCurvature_compactTestConvergence S.bundle S.adjoint b aN daN a da Fref q
      hRLocal hdTest hAA index out
  have hAR (index : Fin 3 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => tensorCoefficient AdjointModel b (nativeTensorCommutator S.bundle (aN N)
          (fun x => (Fref x).toContinuousMultilinearMap)) q index out)
        (tensorCoefficient AdjointModel b (nativeTensorCommutator S.bundle a
          (fun x => (Fref x).toContinuousMultilinearMap)) q index out) := by
    apply actualTensorCommutator_compactTestConvergence S.bundle S.adjoint b aN
      (fun _ x => (Fref x).toContinuousMultilinearMap) a
      (fun x => (Fref x).toContinuousMultilinearMap) q
    intro index out index' out'
    have h := nativeCompactTestConvergence_mul_continuousOn (haTest index out)
      (tensorCoefficient AdjointModel b (fun x => (Fref x).toContinuousMultilinearMap) q index' out')
      (nativeSmoothTensorCoefficient_contDiffOn AdjointModel b
        (fun x => (Fref x).toContinuousMultilinearMap) hR q index' out').continuousOn
    exact nativeCompactTestConvergence_congr h (fun _ _ => mul_comm _ _) (fun _ => mul_comm _ _)
  have hAD (index : Fin 3 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      nativeCompactTestConvergence U
        (fun N => tensorCoefficient AdjointModel b (nativeTensorCommutator S.bundle (aN N) (daN N)) q index out)
        (tensorCoefficient AdjointModel b (nativeTensorCommutator S.bundle a da) q index out) := by
    apply actualTensorCommutator_compactTestConvergence S.bundle S.adjoint b aN daN a da q
    intro index out index' out'
    exact originalCore_canonical_scalar_product_testConvergence S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 (S.order-1)
      sequence u.val hconv 0 ⟨1, by omega⟩ q index out index' out'
  refine ⟨hF, ?_⟩
  intro i j k out
  exact nativeCompactTestConvergence_neg
    (actualCurvature_lowerCyclic_compactTestConvergence S.bundle S.adjoint S.reference S.nativeAdjoint b
      aN daN a da Fref q hF hAR hAD i j k out)

#print axioms actualCore_chartCurvature_testConvergence
end KnotHolonomy.ContractRevision20261021.ActualCurvatureChartTestLimits
