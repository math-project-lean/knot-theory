import KnotHolonomy.ProofExecution20261113.OneActualPolynomialSequenceApproximatesAllValueAndDerivativeSlotsInTheTrueFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
import KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
import KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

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
open KnotHolonomy.ProofExecution20261113.OneActualPolynomialSequenceApproximatesAllValueAndDerivativeSlotsInTheTrueFirstJet
open KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
open KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
open KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

namespace KnotHolonomy.ProofExecution20261113.TheWholeSmoothFreeBoundaryFirstJetSpaceHasTheOriginalPolynomialJetClosure

universe u

theorem the_full_free_boundary_smooth_jet_closure_equals_the_original_polynomial_closure_and_contains_each_true_jet :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
    let A := {z : H | ∃ b ∈ S, ⇑z =ᵐ[μ] jet b}
    let D := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    ∀ b : E → E, ContDiff ℝ 1 b →
      MemLp (jet b) 2 μ ∧ A ⊆ D ∧ closure A = closure D ∧
      ∀ z : H, (⇑z =ᵐ[μ] jet b) → z ∈ closure A ∧
        ∃ (m : ℕ → ℕ) (g : ℕ → E → E) (w : ℕ → H), StrictMono m ∧
          (∀ j, (∀ i, (fun p => g j p i) ∈ P (m j + 1)) ∧ w j ∈ A ∧
            (⇑(w j) =ᵐ[μ] jet (g j))) ∧
          TendstoUniformlyOn g b atTop (Metric.closedBall (0 : E) 1) ∧
          TendstoUniformlyOn (fun j => fderiv ℝ (g j)) (fderiv ℝ b) atTop
            (Metric.closedBall (0 : E) 1) ∧
          Tendsto w atTop (𝓝 z) := by
  dsimp only
  intro b hb
  let E := EuclideanSpace ℝ (Fin 3)
  let axes := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  let V := PiLp 2 (fun _ : Fin 4 => E)
  let jet := fun (f : E → E) (p : E) =>
    (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
      (f p) (fun i => fderiv ℝ f p (axes i))) : V)
  let μ := (volume : Measure E).restrict (Metric.ball (0 : E) 1)
  let H := Lp V 2 μ
  let P : ℕ → Submodule ℝ (E → ℝ) :=
    Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
      (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
  let A : Set H := {z | ∃ f : E → E, (∃ n : ℕ, ∀ i, (fun p => f p i) ∈ P (n + 1)) ∧
    ⇑z =ᵐ[μ] jet f}
  let D : Set H := {z | ∃ f : E → E, ContDiff ℝ 1 f ∧ ⇑z =ᵐ[μ] jet f}
  obtain ⟨_, hmono, _, hSmooth, _, _, _⟩ :=
    the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives 0
  obtain ⟨hMem, _, _⟩ :=
    the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value 1 (by norm_num)
  have hAD : A ⊆ D := by
    rintro z ⟨f, ⟨n, hn⟩, hz⟩
    have hCoord (i : Fin 3) : ContDiff ℝ 1 (fun p : E => f p i) :=
      (hSmooth (n + 1) _ (hn i)).of_le (by simp)
    have hf : ContDiff ℝ 1 f := by
      change ContDiff ℝ 1 (fun p : E => (WithLp.toLp 2 (fun i : Fin 3 => f p i) : E))
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr hCoord)
    exact ⟨f, hf, hz⟩
  have hSeq (f : E → E) (hf : ContDiff ℝ 1 f) (z : H) (hz : ⇑z =ᵐ[μ] jet f) :=
    the_same_degree_filtered_vector_polynomials_control_uniform_derivatives_and_the_true_hilbert_jet_distance
      hmono
      (fun f hf ε hε =>
        the_exact_three_ball_polynomial_filtration_approximates_each_scalar_value_and_frechet_derivative_uniformly
          f hf ε hε)
      f hf z hz
  have hFromSequence (f : E → E) (hf : ContDiff ℝ 1 f) (z : H) (hz : ⇑z =ᵐ[μ] jet f) :
      z ∈ closure A ∧
        ∃ (m : ℕ → ℕ) (g : ℕ → E → E) (w : ℕ → H), StrictMono m ∧
          (∀ j, (∀ i, (fun p => g j p i) ∈ P (m j + 1)) ∧ w j ∈ A ∧
            (⇑(w j) =ᵐ[μ] jet (g j))) ∧
          TendstoUniformlyOn g f atTop (Metric.closedBall (0 : E) 1) ∧
          TendstoUniformlyOn (fun j => fderiv ℝ (g j)) (fderiv ℝ f) atTop
            (Metric.closedBall (0 : E) 1) ∧ Tendsto w atTop (𝓝 z) := by
    obtain ⟨m, g, w, hm, hp, hValue, hDiff, hLim⟩ := hSeq f hf z hz
    have hw (j : ℕ) : w j ∈ A :=
      ⟨g j, ⟨m j, (hp j).1⟩, (hp j).2.2.2⟩
    exact ⟨mem_closure_of_tendsto hLim (Eventually.of_forall hw),
      m, g, w, hm, fun j => ⟨(hp j).1, hw j, (hp j).2.2.2⟩, hValue, hDiff, hLim⟩
  have hDA : D ⊆ closure A := by
    rintro z ⟨f, hf, hz⟩
    exact (hFromSequence f hf z hz).1
  have hClosure : closure A = closure D :=
    Subset.antisymm (closure_mono hAD) (closure_minimal hDA isClosed_closure)
  exact ⟨hMem b hb, hAD, hClosure, hFromSequence b hb⟩

end KnotHolonomy.ProofExecution20261113.TheWholeSmoothFreeBoundaryFirstJetSpaceHasTheOriginalPolynomialJetClosure
