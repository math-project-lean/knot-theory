import KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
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

namespace KnotHolonomy.ProofExecution20261113.OnePolynomialNeumannChoiceHasUniformDifferenceEstimatesAcrossAllDegrees

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)
private abbrev ball : Set Space := Metric.ball (0 : Space) 1
private abbrev closedBall : Set Space := Metric.closedBall (0 : Space) 1

private def grad (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private def div (a : Space → Space) (p : Space) : ℝ :=
  ∑ i, ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ

private abbrev P : ℕ → Submodule ℝ (Space → ℝ) :=
  Nat.rec (motive := fun _ => Submodule ℝ (Space → ℝ)) (Submodule.span ℝ ({1} : Set (Space → ℝ)))
    (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (Space → ℝ) (fun x : Space => x i)))

private abbrev S : Set (Space → Space) :=
  {b | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}

private theorem grad_sub (f h : Space → ℝ)
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    grad (fun p => f p - h p) = fun p => grad f p - grad h p := by
  funext p
  ext i
  change fderiv ℝ (fun q => f q - h q) p (axis i) =
    fderiv ℝ f p (axis i) - fderiv ℝ h p (axis i)
  have hD : fderiv ℝ (fun q => f q - h q) p = fderiv ℝ f p - fderiv ℝ h p :=
    ((hf p).hasFDerivAt.sub (hh p).hasFDerivAt).fderiv
  rw [hD, sub_apply]

private theorem div_sub (a b : Space → Space)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (p : Space) :
    div (fun q => a q - b q) p = div a p - div b p := by
  have hD : fderiv ℝ (fun q => a q - b q) p = fderiv ℝ a p - fderiv ℝ b p :=
    ((ha p).hasFDerivAt.sub (hb p).hasFDerivAt).fderiv
  simp only [div, hD, sub_apply, inner_sub_right, Finset.sum_sub_distrib]

private theorem orthogonal_to_normal_zero_field {f : Space → ℝ} {r : Space → Space}
    (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hdiv : ∀ p ∈ ball, div r p = 0)
    (hn : ∀ p : Space, ‖p‖ = 1 → ⟪p, r p⟫_ℝ = 0) :
    (∫ p in ball, fderiv ℝ f p (r p)) = 0 := by
  let G := fun p => f p • r p
  have hG : ContDiff ℝ 1 G := hf.smul hr
  have hflux : (∫ p in ball, div G p) = 0 :=
    (the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux G hG).2
      (fun p hp => by simp [G, inner_smul_right, hn p hp])
  have hprod (p : Space) (hp : p ∈ ball) : div G p = fderiv ℝ f p (r p) := by
    let D := fderiv ℝ f p
    have hD (v : Space) : fderiv ℝ G p v =
        f p • fderiv ℝ r p v + D v • r p := by
      have h := (hf.differentiable one_ne_zero p).hasFDerivAt.smul
        (hr.differentiable one_ne_zero p).hasFDerivAt
      change HasFDerivAt G _ p at h
      rw [h.fderiv]
      simp [D, add_comm]
    have hrepr : (∑ i : Fin 3, r p i • axis i) = r p := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (r p)
    calc
      div G p = f p * div r p + ∑ i : Fin 3, D (axis i) * (r p i) := by
        calc
          _ = (∑ i : Fin 3, f p * ⟪axis i, fderiv ℝ r p (axis i)⟫_ℝ) +
              ∑ i : Fin 3, D (axis i) * (r p i) := by
            unfold div
            simp [hD, inner_add_right, inner_smul_right, Finset.sum_add_distrib,
              axis, EuclideanSpace.inner_single_left]
          _ = _ := by rw [div, Finset.mul_sum]
      _ = D (∑ i : Fin 3, r p i • axis i) := by
        rw [hdiv p hp, mul_zero, zero_add, map_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul, mul_comm])
      _ = _ := congrArg D hrepr
  exact (integral_congr_ae ((ae_restrict_mem measurableSet_ball).mono hprod)).symm.trans hflux

theorem a_single_polynomial_neumann_choice_is_uniformly_stable_across_all_trials_and_degrees :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let jets := fun (a : E → E) (p : E) =>
      ∑ i, ‖fderiv ℝ a p (e i)‖ ^ 2
    let skew := fun (a : E → E) (p : E) (i j : Fin 3) =>
      ⟪e j, fderiv ℝ a p (e i)⟫_ℝ - ⟪e i, fderiv ℝ a p (e j)⟫_ℝ
    let energy := fun (a : E → E) (p : E) =>
      (div a p)^2 + (1 / 2 : ℝ) * ∑ i, ∑ j, (skew a p i j)^2
    let J := fun (b : E → E) => ∫ p in B, ‖b p‖^2 + jets b p
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
    ∃ T : ↥S → (E → ℝ),
      (∀ b : ↥S, let f := T b
        let a := fun p => b.val p - grad f p
        ContDiff ℝ ∞ f ∧ (∃ n, f ∈ P n) ∧ ContDiff ℝ ∞ a ∧
        (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
        (∀ p : E, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0)) ∧
      ∀ b c : ↥S, let v := fun p => b.val p - c.val p
        let g := fun p => grad (T b) p - grad (T c) p
        (∫ p in B, ‖v p‖^2) =
          (∫ p in B, ‖v p - g p‖^2) + (∫ p in B, ‖g p‖^2) ∧
        J (fun p => v p - g p) ≤ 2 * J v ∧ J g ≤ 6 * J v := by
  intro E e divergence B d gradient jets skew energy
  dsimp only
  let degree (b : ↥S) : ℕ := Classical.choose b.property
  have hdegree (b : ↥S) (i : Fin 3) : (fun p => b.val p i) ∈ P (degree b + 1) :=
    Classical.choose_spec b.property i
  let solve (b : ↥S) :=
    the_true_three_ball_polynomial_projection_solves_both_neumann_conditions_at_every_degree
      (degree b) b.val (hdegree b)
  let T (b : ↥S) : Space → ℝ := (solve b).choose
  let residual (b : ↥S) := fun p => b.val p - grad (T b) p
  have hChoice (b : ↥S) : ContDiff ℝ ∞ b.val ∧ ContDiff ℝ ∞ (T b) ∧ (∃ n, T b ∈ P n) ∧
      ContDiff ℝ ∞ (residual b) ∧ (∀ p ∈ closedBall, div (residual b) p = 0) ∧
      (∀ p : Space, ‖p‖ = 1 → ⟪p, residual b p⟫_ℝ = 0) := by
    have hs := (solve b).choose_spec
    have hSmooth :=
      (the_true_residual_keeps_both_neumann_tests_in_the_same_finite_degree_trial_space (degree b)).2.1
    have hstep : P (degree b + 1) ≤ P (degree b + 2) := by
      change P (degree b + 1) ≤ P (degree b + 1) ⊔ _
      exact le_sup_left
    have hb : ContDiff ℝ ∞ b.val :=
      (contDiff_piLp 2).2 (fun i => hSmooth _ (hstep (hdegree b i)))
    exact ⟨hb, hSmooth _ hs.1, ⟨degree b + 2, hs.1⟩, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  refine ⟨T, fun b => (hChoice b).2, ?_⟩
  intro b c
  let v := fun p => b.val p - c.val p
  let f := fun p => T b p - T c p
  let g := fun p => grad (T b) p - grad (T c) p
  let r := fun p => residual b p - residual c p
  obtain ⟨hb, hTb, _, hrb, hdivb, hnb⟩ := hChoice b
  obtain ⟨hc, hTc, _, hrc, hdivc, hnc⟩ := hChoice c
  have hf : ContDiff ℝ ∞ f := hTb.sub hTc
  have hv : ContDiff ℝ 2 v := (hb.sub hc).of_le (by simp)
  have hrSmooth : ContDiff ℝ ∞ r := hrb.sub hrc
  have hr : ContDiff ℝ 2 r := hrSmooth.of_le (by simp)
  have hg : grad f = g := grad_sub _ _ (hTb.differentiable (by simp)) (hTc.differentiable (by simp))
  have hres : (fun p => v p - g p) = r := by
    funext p
    dsimp [v, g, r, residual]
    abel
  have hdiv : ∀ p ∈ ball, div r p = 0 := by
    intro p hp
    have hpc := Metric.ball_subset_closedBall hp
    change div (fun q => residual b q - residual c q) p = 0
    rw [div_sub _ _ (hrb.differentiable (by simp)) (hrc.differentiable (by simp)),
      hdivb p hpc, hdivc p hpc, sub_zero]
  have hn (p : Space) (hp : ‖p‖ = 1) : ⟪p, r p⟫_ℝ = 0 := by
    simp only [r, inner_sub_right, hnb p hp, hnc p hp, sub_zero]
  have horth := orthogonal_to_normal_zero_field (hf.of_le (by simp)) (hrSmooth.of_le (by simp)) hdiv hn
  have hcurl := the_absolute_boundary_on_the_true_three_ball_controls_the_full_first_jet_by_div_and_curl
    r hr hn
  have hcurlBound : (∫ p in ball, jets r p) ≤ (∫ p in ball, energy r p) := hcurl.2.2.1
  have hres' : (fun p => v p - grad f p) = r := by rw [hg, hres]
  rw [← hres'] at hdiv horth hcurlBound
  have hsplit := the_true_gradient_part_is_curl_free_and_the_neumann_splitting_controls_both_first_jets
    v f hv hf hdiv horth hcurlBound
  let J := fun (a : Space → Space) => ∫ p in ball, ‖a p‖ ^ 2 +
    ∑ i : Fin 3, ‖fderiv ℝ a p (axis i)‖ ^ 2
  have hbounds := hsplit.2.2
  change ((∫ p in ball, ‖v p‖ ^ 2) =
    (∫ p in ball, ‖v p - grad f p‖ ^ 2) + (∫ p in ball, ‖grad f p‖ ^ 2)) ∧
    J (fun p => v p - grad f p) ≤ 2 * J v ∧ J (grad f) ≤ 6 * J v at hbounds
  rw [hg] at hbounds
  exact hbounds

end KnotHolonomy.ProofExecution20261113.OnePolynomialNeumannChoiceHasUniformDifferenceEstimatesAcrossAllDegrees
