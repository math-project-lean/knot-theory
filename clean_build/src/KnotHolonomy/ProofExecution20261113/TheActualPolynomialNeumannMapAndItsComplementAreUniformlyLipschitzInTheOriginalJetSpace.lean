import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds
import KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
import KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
import KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish
import KnotHolonomy.ProofExecution20261113.PolynomialThreeBallNeumannProjectionRecoversTheOriginalDivergenceAndNormalTrace
import KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
import KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound
import KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
import KnotHolonomy.ProofExecution20261113.OnePolynomialNeumannChoiceHasUniformDifferenceEstimatesAcrossAllDegrees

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
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds
open KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
open KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
open KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish
open KnotHolonomy.ProofExecution20261113.PolynomialThreeBallNeumannProjectionRecoversTheOriginalDivergenceAndNormalTrace
open KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
open KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound
open KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
open KnotHolonomy.ProofExecution20261113.OnePolynomialNeumannChoiceHasUniformDifferenceEstimatesAcrossAllDegrees

namespace KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannMapAndItsComplementAreUniformlyLipschitzInTheOriginalJetSpace

universe u


private theorem norm_le_sqrt_mul_of_sq_le {X : Type*} [NormedAddCommGroup X]
    (x y : X) {C : ℝ} (hC : 0 ≤ C) (h : ‖x‖ ^ 2 ≤ C * ‖y‖ ^ 2) :
    ‖x‖ ≤ Real.sqrt C * ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hC]
  exact h

theorem the_actual_polynomial_neumann_assignment_has_one_lipschitz_jet_and_one_lipschitz_remainder :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    ∃ (T : ↥S → (E → ℝ)) (U L : ↥S → H),
      (∀ b : ↥S, let f := T b
        let a := fun p => b.val p - grad f p
        ContDiff ℝ ∞ b.val ∧ ContDiff ℝ ∞ f ∧ (∃ n, f ∈ P n) ∧
        ContDiff ℝ ∞ (grad f) ∧ ContDiff ℝ ∞ a ∧
        (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
        (∀ p : E, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) ∧
        (⇑(U b) =ᵐ[μ] jet b.val) ∧ (⇑(L b) =ᵐ[μ] jet (grad f))) ∧
      (∀ b c : ↥S, ‖L b - L c‖ ≤ Real.sqrt 6 * ‖U b - U c‖ ∧
        ‖(U b - L b) - (U c - L c)‖ ≤ Real.sqrt 2 * ‖U b - U c‖) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  let B := Metric.ball (0 : E) 1
  let grad := fun (f : E → ℝ) (p : E) =>
    (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (e i)) : E)
  let P : ℕ → Submodule ℝ (E → ℝ) :=
    Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
      (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
  let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
  let V := PiLp 2 (fun _ : Fin 4 => E)
  let jet := fun (b : E → E) (p : E) =>
    (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
      (b p) (fun i => fderiv ℝ b p (e i))) : V)
  let μ := (volume : Measure E).restrict B
  let H := Lp V 2 μ
  let J := fun (b : E → E) => ∫ p in B, ‖b p‖ ^ 2 + ∑ i, ‖fderiv ℝ b p (e i)‖ ^ 2

  obtain ⟨T, hT, hBound⟩ :=
    a_single_polynomial_neumann_choice_is_uniformly_stable_across_all_trials_and_degrees
  have hbSmooth (b : ↥S) : ContDiff ℝ ∞ b.val := by
    obtain ⟨n, hn⟩ := b.property
    have hScalar (i : Fin 3) : ContDiff ℝ ∞ (fun p : E => b.val p i) :=
      (the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
        n).2.2.2.1 (n+1) _ (hn i)
    change ContDiff ℝ ∞ (fun p : E => (WithLp.toLp 2 (fun i : Fin 3 => b.val p i) : E))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hScalar)
  let G := fun b : ↥S => grad (T b)
  let A := fun (b : ↥S) (p : E) => b.val p - G b p
  have hgSmooth (b : ↥S) : ContDiff ℝ ∞ (G b) := by
    have hDerivative : ContDiff ℝ ∞ (fderiv ℝ (T b)) :=
      (hT b).1.fderiv_right (by simp)
    change ContDiff ℝ ∞ (fun p : E =>
      (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ (T b) p (e i)) : E))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => hDerivative.clm_apply contDiff_const)
  obtain ⟨hMem, hJets, _⟩ :=
    the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
      1 (by norm_num)
  have hB₁ (b : ↥S) : ContDiff ℝ 1 b.val := (hbSmooth b).of_le (by simp)
  have hG₁ (b : ↥S) : ContDiff ℝ 1 (G b) := (hgSmooth b).of_le (by simp)
  have hA₁ (b : ↥S) : ContDiff ℝ 1 (A b) := (hB₁ b).sub (hG₁ b)
  let U : ↥S → H := fun b => (hMem b.val (hB₁ b)).toLp (jet b.val)
  let L : ↥S → H := fun b => (hMem (G b) (hG₁ b)).toLp (jet (G b))
  have hU (b : ↥S) : ⇑(U b) =ᵐ[μ] jet b.val := (hMem b.val (hB₁ b)).coeFn_toLp
  have hL (b : ↥S) : ⇑(L b) =ᵐ[μ] jet (G b) := (hMem (G b) (hG₁ b)).coeFn_toLp
  have hA (b : ↥S) : ⇑(U b - L b) =ᵐ[μ] jet (A b) := by
    have h := (hJets b.val (G b) (hB₁ b) (hG₁ b) (U b) (L b) (hU b) (hL b)).2.2 (-1)
    simpa only [A, neg_one_smul, sub_eq_add_neg] using h

  refine ⟨T, U, L, ?_, ?_⟩
  · intro b
    obtain ⟨hf, hPolynomial, ha, hDiv, hNormal⟩ := hT b
    exact ⟨hbSmooth b, hf, hPolynomial, hgSmooth b, ha, hDiv, hNormal, hU b, hL b⟩
  · intro b c
    let v := fun p : E => b.val p - c.val p
    let g := fun p : E => G b p - G c p
    have hv : ‖U b - U c‖ ^ 2 = J v :=
      (hJets b.val c.val (hB₁ b) (hB₁ c) _ _ (hU b) (hU c)).1
    have hg : ‖L b - L c‖ ^ 2 = J g :=
      (hJets (G b) (G c) (hG₁ b) (hG₁ c) _ _ (hL b) (hL c)).1
    have hResidualPointwise : (fun p => A b p - A c p) = fun p => v p - g p := by
      funext p
      change (b.val p - G b p) - (c.val p - G c p) =
        (b.val p - c.val p) - (G b p - G c p)
      abel
    have ha : ‖(U b - L b) - (U c - L c)‖ ^ 2 = J (fun p => v p - g p) := by
      rw [← hResidualPointwise]
      exact (hJets (A b) (A c) (hA₁ b) (hA₁ c) _ _ (hA b) (hA c)).1
    obtain ⟨_, hResidual, hGradient⟩ := hBound b c
    change J (fun p => v p - g p) ≤ 2 * J v at hResidual
    change J g ≤ 6 * J v at hGradient
    rw [← ha, ← hv] at hResidual
    rw [← hg, ← hv] at hGradient
    exact ⟨norm_le_sqrt_mul_of_sq_le _ _ (by norm_num) hGradient,
      norm_le_sqrt_mul_of_sq_le _ _ (by norm_num) hResidual⟩

end KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannMapAndItsComplementAreUniformlyLipschitzInTheOriginalJetSpace
