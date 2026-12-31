import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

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
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering

namespace KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private theorem spatial_derivative_component (a : Space → Space)
    (ha : Differentiable ℝ a) (p : Space) (i : Fin 3) :
    ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ a p (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
      fderiv ℝ (fun q => a q i) p (EuclideanSpace.single i (1 : ℝ)) := by
  let coord : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hComp := coord.hasFDerivAt.comp p (ha p).hasFDerivAt
  have hDeriv : fderiv ℝ (fun q => a q i) p = coord.comp (fderiv ℝ a p) :=
    hComp.fderiv
  rw [hDeriv, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

theorem the_true_residual_keeps_both_neumann_tests_in_the_same_finite_degree_trial_space :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    ∀ (n : ℕ), Submodule.FG (P (n+2)) ∧
      (∀ f ∈ P (n+2), ContDiff ℝ ∞ f) ∧
      ∀ (b : E → E), (∀ i, (fun p => b p i) ∈ P (n+1)) →
      ∀ f ∈ P (n+2), let a := fun p => b p - grad f p
        (∀ i, (fun p => a p i) ∈ P (n+1)) ∧ ContDiff ℝ ∞ a ∧
        div a ∈ P n ∧
        (fun p => (1 - ‖p‖^2) * div a p) ∈ P (n+2) ∧
        (fun p => ⟪p, a p⟫_ℝ) ∈ P (n+2) := by
  dsimp only
  intro n
  let P : ℕ → Submodule ℝ (Space → ℝ) :=
    Nat.rec (motive := fun _ => Submodule ℝ (Space → ℝ))
      (Submodule.span ℝ ({1} : Set (Space → ℝ)))
      (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (Space → ℝ) (fun p : Space => p i)))
  let d := fun (i : Fin 3) (f : Space → ℝ) (p : Space) =>
    fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ))
  obtain ⟨hFinite, hMono, _, hSmooth, hCoord, hLower, _⟩ :=
    the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
      (n + 2)
  refine ⟨hFinite, hSmooth (n + 2), ?_⟩
  intro b hb f hf
  let a : Space → Space := fun p => b p - WithLp.toLp 2 (fun i : Fin 3 => d i f p)
  let div : (Space → Space) → Space → ℝ := fun G p =>
    ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ G p (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
  change (∀ i, (fun p => a p i) ∈ P (n + 1)) ∧ ContDiff ℝ ∞ a ∧
    div a ∈ P n ∧ (fun p => (1 - ‖p‖ ^ 2) * div a p) ∈ P (n + 2) ∧
    (fun p => ⟪p, a p⟫_ℝ) ∈ P (n + 2)
  have hResidual (i : Fin 3) : (fun p => a p i) ∈ P (n + 1) := by
    have hGrad : d i f ∈ P (n + 1) := hLower (n + 1) f hf i
    change (fun p => b p i) - d i f ∈ P (n + 1)
    exact (P (n + 1)).sub_mem (hb i) hGrad
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_piLp 2).2 (fun i => hSmooth (n + 1) _ (hResidual i))
  let derivativeRow (i : Fin 3) : Space → ℝ := d i (fun q => a q i)
  have hRow (i : Fin 3) : derivativeRow i ∈ P n :=
    hLower n _ (hResidual i) i
  have hDivEq : div a = ∑ i : Fin 3, derivativeRow i := by
    funext p
    change (∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
      fderiv ℝ a p (EuclideanSpace.single i (1 : ℝ))⟫_ℝ) = (∑ i, derivativeRow i) p
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      spatial_derivative_component a (ha.differentiable (by simp)) p i
  have hDiv : div a ∈ P n := by
    rw [hDivEq]
    exact (P n).sum_mem fun i _ => hRow i
  refine ⟨hResidual, ha, hDiv, ?_, ?_⟩
  · let squareRow (i : Fin 3) : Space → ℝ := fun p => p i * (p i * div a p)
    have hSquare (i : Fin 3) : squareRow i ∈ P (n + 2) :=
      hCoord (n + 1) _ (hCoord n _ hDiv i) i
    have hSquareSum : (∑ i : Fin 3, squareRow i) ∈ P (n + 2) :=
      (P (n + 2)).sum_mem fun i _ => hSquare i
    have hWeighted : (fun p => (1 - ‖p‖ ^ 2) * div a p) =
        div a - ∑ i : Fin 3, squareRow i := by
      funext p
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Pi.sub_apply, Finset.sum_apply, squareRow,
        sub_mul, one_mul, Finset.sum_mul, pow_two, mul_assoc]
    rw [hWeighted]
    have hInclude : n ≤ n + 2 := by omega
    exact (P (n + 2)).sub_mem (hMono hInclude hDiv) hSquareSum
  · let radialRow (i : Fin 3) : Space → ℝ := fun p => p i * a p i
    have hInner : (fun p => ⟪p, a p⟫_ℝ) = ∑ i : Fin 3, radialRow i := by
      funext p
      simp only [PiLp.inner_apply, Finset.sum_apply, radialRow,
        RCLike.inner_apply', RCLike.conj_to_real]
    rw [hInner]
    exact (P (n + 2)).sum_mem fun i _ => hCoord (n + 1) _ (hResidual i) i

end KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
