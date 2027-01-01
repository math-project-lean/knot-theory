import KnotHolonomy.ContractRevision20261021.ActualCurvatureChartTestLimits
import KnotHolonomy.ContractRevision20261020.NativeSmoothBianchiTests
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreFirstTensor
import KnotHolonomy.ContractRevision20261020.NativeCompactBianchiLimits

/-! SOURCE CANDIDATE. The SAME canonical physical E21 curvature obeys
all genuine ordinary-chart Bianchi tests. ONE original nonlinear graph
sequence is fixed before every chart and test; the SAME represented Fref
supplies every smooth core equation. Only the preceding compact-test
limits are used, never old vector Lp or nonlinear global convergence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureChartBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureChartTestLimits
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance actualChartBianchiMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualChartBianchiBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCurvature_chart_bianchi_test_identity
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (q : ASDGeometry.Complement S.completion) (i j k : Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q →
      -(∫ z, tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q ![j,k] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
        (∫ z, tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q ![i,k] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
        (∫ z, tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q ![i,j] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
        ∫ z, nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (canonicalBackground S hS u.val) (actualCurvature S hS u) q i j k out z * test z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let Fref := referenceCurvature S u
  have hFref := referenceCurvature_represents S u
  obtain ⟨sequence, target, hcurv, htarget, hconv, htconv⟩ :=
    originalCoreGraph_sequence_same_reference S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u Fref hFref
  let aN : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun N => (sequence N).val.val
  let daN : ℕ → ASDAdjoint.CovariantTensor S.bundle 2 := fun N =>
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (sequence N).val.val (sequence N).val.property.1
  let FN := fun N => actualWeakCurvature S.bundle (aN N) (daN N) Fref
  have hweak (N : ℕ) : nativeWeakCurvatureBianchi S.bundle S.adjoint S.reference S.nativeAdjoint b
      (aN N) (FN N) := by
    apply nativeSmoothCurvature_weakBianchi S.bundle S.adjoint S.reference S.nativeAdjoint b
      (aN N) (sequence N).val.property.1 Fref (FN N) hFref
    have hN := hcurv N
    have hjet := nativeActualFirstJetTensor_eq_covariant AdjointModel S.metricData.metric
      S.nativeAdjoint.val
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis
      (sequence N).val.val (sequence N).val.property.1
    rw [hjet] at hN
    exact hN
  intro q i j k out test ht hc hs
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let fN : ℕ → Fin 4 → Fin 4 → Model 4 → ℝ := fun N v w =>
    tensorCoefficient AdjointModel b (fun x => (FN N x).toContinuousMultilinearMap) q ![v,w] out
  let f : Fin 4 → Fin 4 → Model 4 → ℝ := fun v w =>
    tensorCoefficient AdjointModel b (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap)
      q ![v,w] out
  let gN : ℕ → Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun N t v w =>
    nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint b
      (aN N) (FN N) q t v w out
  let g : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint b
      (canonicalBackground S hS u.val) (actualCurvature S hS u) q t v w out
  have htests := actualCore_chartCurvature_testConvergence S hS u sequence hconv q
  apply nativeCompactTestConvergence_bianchi_limit U fN f gN g
    (fun v w => htests.1 ![v,w] out) (fun t v w => htests.2 t v w out)
    ?_ i j k test ht hc hs
  intro N t v w test' ht' hc' hs'
  exact nativeWeakCurvatureBianchi_cyclic_test S.bundle S.adjoint S.reference S.nativeAdjoint b
    (aN N) (FN N) (hweak N) q t v w out test' ht' hc' hs'

#print axioms actualCurvature_chart_bianchi_test_identity
end KnotHolonomy.ContractRevision20261021.ActualCurvatureChartBianchi
