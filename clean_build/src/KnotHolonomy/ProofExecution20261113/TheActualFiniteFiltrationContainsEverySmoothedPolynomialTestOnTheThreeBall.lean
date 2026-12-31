import KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering

namespace KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall

universe u

theorem one_uniform_polynomial_kernel_sends_every_compact_density_to_the_actual_degree_filtration :
  let E := EuclideanSpace ℝ (Fin 3)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    ∀ (K : Set E), IsCompact K → ∀ k : E → ℝ, Continuous k → ∀ δ : ℝ, 0 < δ →
      ∃ q : E → ℝ, (∃ m, q ∈ P m) ∧ Continuous q ∧
        (∀ y ∈ K, ‖q y - k y‖ < δ) ∧
        ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
          ∃ n, (fun x : E => ∫ y : E, q y * f (x - y)) ∈ P n := by
  intro E P K hK k hk δ hδ
  obtain ⟨q, hq, hconv⟩ :=
    each_continuous_kernel_has_a_uniform_polynomial_approximation_with_genuine_polynomial_convolutions
      K hK k hk δ hδ
  have polynomial_mem (g : MvPolynomial (Fin 3) ℝ) :
      ∃ n, (fun x : E => MvPolynomial.eval (fun i => x i) g) ∈ P n :=
    (the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
      0).2.2.2.2.2.2 g
  let kernel : E → ℝ := fun x => MvPolynomial.eval (fun i => x i) q
  obtain ⟨m, hm⟩ := polynomial_mem q
  have hkernel : Continuous kernel :=
    ((the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
      0).2.2.2.1 m kernel hm).continuous
  refine ⟨kernel, ⟨m, hm⟩, hkernel, hq, ?_⟩
  intro f hf hcf
  obtain ⟨g, hg⟩ := hconv f hf hcf
  obtain ⟨n, hn⟩ := polynomial_mem g
  have hep :
      (fun x : E => ∫ y : E, kernel y * f (x - y)) =
        (fun x : E => MvPolynomial.eval (fun i => x i) g) := by
    funext x
    let integrand : E → ℝ := fun z => kernel z * f (x - z)
    calc
      (∫ y : E, kernel y * f (x - y)) = ∫ y : E, integrand (x - y) :=
        (integral_sub_left_eq_self integrand volume x).symm
      _ = ∫ y : E, kernel (x - y) * f y := by simp only [integrand, sub_sub_cancel]
      _ = _ := (hg x).symm
  exact ⟨n, hep.symm ▸ hn⟩

end KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
