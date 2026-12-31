import KnotHolonomy.ProofExecution20261113.FiniteSymmetricSmallGaugeCorrectionsContinueAcrossEveryConnectedParameterInterval
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound
import KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart
import KnotHolonomy.ProofExecution20261113.TheCoulombBranchIsOpenWithTheExactProjectionAndEveryFiniteFrameSymmetry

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
open KnotHolonomy.ProofExecution20261113.FiniteSymmetricSmallGaugeCorrectionsContinueAcrossEveryConnectedParameterInterval
open KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound
open KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart
open KnotHolonomy.ProofExecution20261113.TheCoulombBranchIsOpenWithTheExactProjectionAndEveryFiniteFrameSymmetry

namespace KnotHolonomy.ProofExecution20261113.TheBilateralGaugeActionAdmitsTheOriginalConnectedPathMethodWithOneUniformOpenRadius

universe u

theorem the_bilateral_implicit_correction_propagates_the_actual_small_coulomb_solutions_along_the_connected_path :
  ∀ (E V G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
      (D : G →L[ℝ] V) (L R : G →L[ℝ] V →L[ℝ] V) (g : E → G),
      (∀ x, P (P x) = P x) → (∀ a, S (J a) = a) →
      D (g 0) = 0 → (∀ v, L (g 0) v = v) → (∀ v, R (g 0) v = v) →
      ContDiffAt ℝ 1 g 0 → (∀ x, S (D (fderiv ℝ g 0 x)) = P x) →
      let act := fun (x : G) (a : E) => S (R x (L x (J a) - D x))
      let T := fun (a v : E) => act (g v) a
      ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r →
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → E →L[ℝ] E) (D₀ : Set E) (G₀ : Set G),
          (∀ x ∈ G₀, ∀ a ∈ D₀, act x a ∈ D₀) →
          (∀ x ∈ G₀, ∀ y ∈ G₀, ∃ z ∈ G₀, ∀ a ∈ D₀, act z a = act x (act y a)) →
          (∀ᶠ v in 𝓝 (0 : E), P v = v → (∀ γ, U γ v = v) → g v ∈ G₀) →
          (∀ᶠ v in 𝓝 (0 : E), ∀ a ∈ D₀, ∀ γ,
            P (T a v) = 0 → P v = v → P (T a (U γ v)) = 0 ∧ P (U γ v) = U γ v) →
          let sol := fun (a : E) x => x ∈ G₀ ∧ P (act x a) = 0 ∧ ‖act x a‖ ≤ δ
          IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x} →
          ∀ (I₀ : Set ℝ) (A : ℝ → E) (h : ℝ → ℝ), IsPreconnected I₀ → Continuous A →
            (∀ t, A t ∈ D₀) →
            (∀ t ∈ I₀, ∀ x, sol (A t) x → ‖act x (A t)‖ ≤ h t ∧ h t < δ) →
            (∃ t ∈ I₀, ∃ x, sol (A t) x) →
            (∀ t ∈ I₀, ∃ x, sol (A t) x ∧ ‖act x (A t)‖ ≤ h t ∧ ‖act x (A t)‖ < δ) ∧
            ∀ t ∈ I₀, ∀ x, sol (A t) x →
              ∃ ξ : ℝ → E, ξ t = 0 ∧ ContinuousAt ξ t ∧
                ∀ᶠ s in 𝓝 t, g (ξ s) ∈ G₀ ∧ (∀ γ, U γ (ξ s) = ξ s) ∧
                  P (T (act x (A s)) (ξ s)) = 0 ∧ ‖T (act x (A s)) (ξ s)‖ < δ ∧
                  ‖ξ s‖ ≤ (2 * ‖P‖ + 1) * ‖act x (A s) - act x (A t)‖ ∧
                  ∃ z, sol (A s) z ∧ act z (A s) = T (act x (A s)) (ξ s) := by
  intro E V G _ _ _ _ _ _ _ P J S D L R g hP hSJ hD hL hR hg hDerivative act T
  have hAct : ∀ x, Continuous (act x) := by
    intro x
    have hLeft : Continuous (fun a : E => L x (J a)) :=
      (L x).continuous.comp J.continuous
    have hSubtract : Continuous (fun a : E => L x (J a) - D x) :=
      hLeft.sub continuous_const
    have hRight : Continuous (fun a : E => R x (L x (J a) - D x)) :=
      (R x).continuous.comp hSubtract
    exact S.continuous.comp hRight
  obtain ⟨r, hr, hLocal⟩ :=
    the_actual_nearby_corrections_have_zero_neumann_part_and_fix_each_continuous_isotropy_action
      E V G P J S D L R g hP hSJ hD hL hR hg hDerivative
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr
  exact the_closed_small_solution_projection_extends_by_the_same_equivariant_correction_on_the_whole_interval
    E G P g act hAct δ hδ (hLocal δ hδ hδr)

end KnotHolonomy.ProofExecution20261113.TheBilateralGaugeActionAdmitsTheOriginalConnectedPathMethodWithOneUniformOpenRadius
