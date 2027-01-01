import KnotHolonomy.ContractRevision20261021.OriginalCoreCoverBianchiTests
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverTestLimits
import KnotHolonomy.ContractRevision20261020.NativeCompactBianchiLimits

/-!
SOURCE CANDIDATE. The SAME actual E21 curvature satisfies genuine compact
Bianchi tests on the FULL normal source. One original graph sequence and
one represented reference curvature supply every smooth core identity;
the already fixed actual F and its cyclic source are the test limits.
No independent curvature representative, reverse density, old vector Lp,
or analytic input assumption is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverTestLimits
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCoverCurvature_bianchi_test_identity
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j k : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ)
    (htest : ContDiff ℝ ∞ test) (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    let f := actualCoverCurvature S hS s u;
    -(∫ z, nativeModelScalarTensorCoefficient
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis f ![j,k] out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
      (∫ z, nativeModelScalarTensorCoefficient
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis f ![i,k] out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
      (∫ z, nativeModelScalarTensorCoefficient
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis f ![i,j] out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
      ∫ z, actualCoverBianchiSource S hS s u i j k out z * test z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) :=
    ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let Fref := referenceCurvature S u
  have hFref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents
      S.bundle S.reference.val.val Fref := referenceCurvature_represents S u
  obtain ⟨sequence, target, hcurv, htarget, hconv, htconv⟩ :=
    originalCoreGraph_sequence_same_reference S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u Fref hFref
  let fN : ℕ → Fin 4 → Fin 4 → Model 4 → ℝ := fun N v w =>
    nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (originalCoreCoverCurvature S hS s (S.order - 1) (sequence N)) ![v,w] out
  let f : Fin 4 → Fin 4 → Model 4 → ℝ := fun v w =>
    nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (actualCoverCurvature S hS s u) ![v,w] out
  let gN : ℕ → Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun N t v w =>
    nativeModelCurvatureBianchiSource KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (referenceCoverCoefficients S hS s)
      (originalCoreCoverTensorJet S hS s 1 (S.order - 1) (sequence N) 0)
      (originalCoreCoverCurvature S hS s (S.order - 1) (sequence N)) t v w out
  let g : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    actualCoverBianchiSource S hS s u t v w out
  have htests := actualCore_coverCurvature_testConvergence S hS q₀ s u sequence hconv
  apply nativeCompactTestConvergence_bianchi_limit U fN f gN g
    (fun v w => htests.1 ![v,w] out) (fun t v w => htests.2 t v w out)
    ?_ i j k test htest hsupp hsub
  intro N t v w test' ht hc hs
  exact originalCoreCoverCurvature_bianchi_test_identity S hS q₀ s (S.order - 1) (sequence N)
    Fref hFref (hcurv N) KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    t v w out test' ht hc hs

#print axioms actualCoverCurvature_bianchi_test_identity
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchi
