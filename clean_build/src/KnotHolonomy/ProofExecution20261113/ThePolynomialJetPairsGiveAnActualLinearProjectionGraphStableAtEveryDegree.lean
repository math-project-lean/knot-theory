import KnotHolonomy.ProofExecution20261113.TheTrueNormalResidualMakesTheNeumannGradientLinearAndFixesEveryGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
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
import KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannMapAndItsComplementAreUniformlyLipschitzInTheOriginalJetSpace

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
open KnotHolonomy.ProofExecution20261113.TheTrueNormalResidualMakesTheNeumannGradientLinearAndFixesEveryGradient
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
open KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannMapAndItsComplementAreUniformlyLipschitzInTheOriginalJetSpace

namespace KnotHolonomy.ProofExecution20261113.ThePolynomialJetPairsGiveAnActualLinearProjectionGraphStableAtEveryDegree

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private abbrev ball : Set Space := Metric.ball 0 1
private abbrev gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))
private abbrev levels : ℕ → Submodule ℝ (Space → ℝ) :=
  Nat.rec (Submodule.span ℝ ({1} : Set (Space → ℝ)))
    (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (Space → ℝ) (fun x : Space => x i)))
private abbrev polynomialFields : Set (Space → Space) :=
  {b | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ levels (n+1)}
private abbrev Slot := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev firstJet (b : Space → Space) (p : Space) : Slot :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))
private abbrev ballVolume := (volume : Measure Space).restrict ball
private abbrev JetLp := Lp Slot 2 ballVolume

private theorem combination_mem (hMono : Monotone levels)
    {b c : Space → Space} (hb : b ∈ polynomialFields) (hc : c ∈ polynomialFields) (t : ℝ) :
    (fun p => b p + t • c p) ∈ polynomialFields := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨n, hn⟩ := hc
  refine ⟨max m n, ?_⟩
  intro i
  have hbI := hMono (Nat.succ_le_succ (le_max_left m n)) (hm i)
  have hcI := hMono (Nat.succ_le_succ (le_max_right m n)) (hn i)
  change (fun p => b p i) + t • (fun p => c p i) ∈ levels (max m n + 1)
  exact (levels (max m n + 1)).add_mem hbI ((levels (max m n + 1)).smul_mem t hcI)

private theorem gradient_mem (hMono : Monotone levels)
    (hDerivative : ∀ n f, f ∈ levels (n+1) → ∀ i : Fin 3,
      (fun p => fderiv ℝ f p (axis i)) ∈ levels n)
    {f : Space → ℝ} (hf : ∃ n, f ∈ levels n) :
    gradient f ∈ polynomialFields := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  intro i
  change (fun p => fderiv ℝ f p (axis i)) ∈ levels (n + 1)
  exact hMono (Nat.le_succ n) (hDerivative n f (hMono (Nat.le_succ n) hn) i)


theorem the_actual_polynomial_jet_assignment_is_closed_under_linear_combinations_and_reproduces_its_image :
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
        ‖(U b - L b) - (U c - L c)‖ ≤ Real.sqrt 2 * ‖U b - U c‖) ∧
      (∀ b c : ↥S, ∀ t : ℝ, ∃ d : ↥S, d.val = (fun p => b.val p + t • c.val p) ∧
        U d = U b + t • U c ∧ L d = L b + t • L c) ∧
      (∀ b : ↥S, ∃ c : ↥S, c.val = grad (T b) ∧ U c = L b ∧ L c = L b) ∧
      (∀ b : ↥S, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p in B, fderiv ℝ u p (b.val p - grad (T b) p)) = 0) := by
  dsimp only
  obtain ⟨T, U, L, hRep, hBound⟩ :=
    the_actual_polynomial_neumann_assignment_has_one_lipschitz_jet_and_one_lipschitz_remainder
  dsimp only at hRep
  have hResidual (b : ↥polynomialFields) :
      ContDiff ℝ ∞ (T b) ∧ ContDiff ℝ ∞ (gradient (T b)) ∧
      ContDiff ℝ ∞ (fun p => b.val p - gradient (T b) p) ∧
      (∀ p ∈ Metric.closedBall (0 : Space) 1,
        (∑ i, ⟪axis i, fderiv ℝ (fun q => b.val q - gradient (T b) q) p (axis i)⟫_ℝ) = 0) ∧
      (∀ p : Space, ‖p‖ = 1 → ⟪p, b.val p - gradient (T b) p⟫_ℝ = 0) := by
    obtain ⟨_, hf, _, hg, ha, hd, hn, _, _⟩ := hRep b
    exact ⟨hf, hg, ha, hd, hn⟩
  obtain ⟨hOrthogonal, hLinear, hFixed⟩ :=
    the_normal_solenoidal_residual_tests_every_gradient_and_forces_linearity_and_reproduction
      T hResidual (fun F hF =>
        (the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux F hF).2)
  have hFiltration :=
    the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives 0
  have hMono : Monotone levels := hFiltration.2.1
  have hDerivative : ∀ n f, f ∈ levels (n+1) → ∀ i : Fin 3,
      (fun p => fderiv ℝ f p (axis i)) ∈ levels n := hFiltration.2.2.2.2.2.1
  obtain ⟨_, hJetLaw, hJetLocal⟩ :=
    the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value 1 one_pos
  have hEqual {b c : Space → Space} {z w : JetLp}
      (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
      (hz : ⇑z =ᵐ[ballVolume] firstJet b) (hw : ⇑w =ᵐ[ballVolume] firstJet c)
      (hbc : ∀ p ∈ ball, b p = c p) : z = w := by
    apply Lp.ext
    exact hz.trans ((hJetLocal b c (hb.of_le (by simp)) (hc.of_le (by simp)) hbc).trans hw.symm)
  refine ⟨T, U, L, hRep, hBound, ?_, ?_, hOrthogonal⟩
  · intro b c t
    let v := fun p : Space => b.val p + t • c.val p
    let d : ↥polynomialFields := ⟨v, combination_mem hMono b.property c.property t⟩
    have hInput : ∀ p ∈ ball, d.val p = b.val p + t • c.val p := fun _ _ => rfl
    have hOutput := hLinear b c d t hInput
    obtain ⟨hb, _, _, hbg, _, _, _, hbU, hbL⟩ := hRep b
    obtain ⟨hc, _, _, hcg, _, _, _, hcU, hcL⟩ := hRep c
    obtain ⟨hd, _, _, hdg, _, _, _, hdU, hdL⟩ := hRep d
    have hInputJet : ⇑(U b + t • U c) =ᵐ[ballVolume] firstJet v :=
      (hJetLaw b.val c.val (hb.of_le (by simp)) (hc.of_le (by simp))
        (U b) (U c) hbU hcU).2.2 t
    have hOutputJet : ⇑(L b + t • L c) =ᵐ[ballVolume]
        firstJet (fun p => gradient (T b) p + t • gradient (T c) p) :=
      (hJetLaw (gradient (T b)) (gradient (T c)) (hbg.of_le (by simp)) (hcg.of_le (by simp))
        (L b) (L c) hbL hcL).2.2 t
    refine ⟨d, rfl, ?_, ?_⟩
    · exact hEqual hd (hb.add (hc.const_smul t)) hdU hInputJet hInput
    · exact hEqual hdg (hbg.add (hcg.const_smul t)) hdL hOutputJet hOutput
  · intro b
    obtain ⟨_, hb, hbPoly, hbg, _, _, _, _, hbL⟩ := hRep b
    let c : ↥polynomialFields := ⟨gradient (T b), gradient_mem hMono hDerivative hbPoly⟩
    have hcValue : c.val = gradient (T b) := rfl
    have hPoint : ∀ p ∈ ball, c.val p = gradient (T b) p := fun _ _ => rfl
    have hReproduces := hFixed c (T b) hb hPoint
    obtain ⟨hc, _, _, hcg, _, _, _, hcU, hcL⟩ := hRep c
    refine ⟨c, hcValue, hEqual hc hbg hcU hbL hPoint, ?_⟩
    apply hEqual hcg hbg hcL hbL
    intro p hp
    exact (hReproduces p hp).trans (hPoint p hp)

end KnotHolonomy.ProofExecution20261113.ThePolynomialJetPairsGiveAnActualLinearProjectionGraphStableAtEveryDegree

