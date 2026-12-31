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

namespace KnotHolonomy.ProofExecution20261113.TheCoulombCurvatureMapOnASmallClosedBallHasAQuantitativeInverseAndStrictInteriorLimits

universe u


section QuadraticEstimate

variable {U V₀ : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]

/-- Select both radii before estimating the map on the smaller ball. -/
private theorem chooseRadii (q r K : ℝ) (hq : 0 ≤ q) (hr : 0 < r) (hK : 0 ≤ K) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 2 * q * δ ≤ 1 / 2 ∧
      2 * K * ε < δ / 2 := by
  have hqDen : 0 < 4 * (1 + q) := by positivity
  have hKDen : 0 < 8 * (1 + K) := by positivity
  let δ := min r (1 / (4 * (1 + q)))
  have hδ : 0 < δ := lt_min hr (div_pos one_pos hqDen)
  let ε := δ / (8 * (1 + K))
  have hε : 0 < ε := div_pos hδ hKDen
  refine ⟨δ, ε, hδ, min_le_left _ _, hε, ?_, ?_⟩
  · have hδmul : δ * (4 * (1 + q)) ≤ 1 :=
      (le_div_iff₀ hqDen).mp (min_le_right _ _)
    linarith only [hδmul, hδ]
  · have hεmul : ε * (8 * (1 + K)) = δ :=
      div_mul_cancel₀ δ hKDen.ne'
    have hbound : 2 * K * ε ≤ 2 * (1 + K) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    calc
      2 * K * ε ≤ 2 * (1 + K) * ε := hbound
      _ = δ / 4 := by linarith only [hεmul]
      _ < δ / 2 := by linarith only [hδ]

/-- Changing the two arguments separately gives a bound that needs no symmetry of Q. -/
private theorem quadraticDifference
    (Q : U →L[ℝ] U →L[ℝ] V₀) (δ : ℝ)
    (x y : U) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
    ‖Q x x - Q y y‖ ≤ (2 * ‖Q‖ * δ) * ‖x - y‖ := by
  have hsplit : Q x x - Q y y = Q (x - y) x + Q y (x - y) := by
    rw [Q.map_sub, sub_apply, (Q y).map_sub]
    abel
  have hfirst : ‖Q (x - y) x‖ ≤ ‖Q‖ * ‖x - y‖ * δ :=
    calc
      ‖Q (x - y) x‖ ≤ ‖Q (x - y)‖ * ‖x‖ := (Q (x - y)).le_opNorm x
      _ ≤ (‖Q‖ * ‖x - y‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (Q.le_opNorm (x - y)) (norm_nonneg x)
      _ ≤ (‖Q‖ * ‖x - y‖) * δ :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg (norm_nonneg Q) (norm_nonneg (x - y)))
  have hsecond : ‖Q y (x - y)‖ ≤ ‖Q‖ * δ * ‖x - y‖ :=
    calc
      ‖Q y (x - y)‖ ≤ ‖Q y‖ * ‖x - y‖ := (Q y).le_opNorm (x - y)
      _ ≤ (‖Q‖ * ‖y‖) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (Q.le_opNorm y) (norm_nonneg (x - y))
      _ ≤ (‖Q‖ * δ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy (norm_nonneg Q)) (norm_nonneg (x - y))
  calc
    ‖Q x x - Q y y‖ = ‖Q (x - y) x + Q y (x - y)‖ := congrArg norm hsplit
    _ ≤ ‖Q (x - y) x‖ + ‖Q y (x - y)‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖x - y‖ * δ + ‖Q‖ * δ * ‖x - y‖ := add_le_add hfirst hsecond
    _ = (2 * ‖Q‖ * δ) * ‖x - y‖ := by ring

private theorem inverseDistance
    (T : Set U) (D : U →L[ℝ] V₀) (Q : U →L[ℝ] U →L[ℝ] V₀)
    (hD : ∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ ≤ ‖D x - D y‖)
    (δ : ℝ) (hδ : 2 * ‖Q‖ * δ ≤ 1 / 2)
    (x y : U) (hx : x ∈ T ∩ Metric.closedBall 0 δ)
    (hy : y ∈ T ∩ Metric.closedBall 0 δ) :
    ‖x - y‖ ≤ 2 * ‖(D x + Q x x) - (D y + Q y y)‖ := by
  have hxnorm : ‖x‖ ≤ δ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hynorm : ‖y‖ ≤ δ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy.2
  have hquad : ‖Q x x - Q y y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    (quadraticDifference Q δ x y hxnorm hynorm).trans
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hlinear :
      D x - D y = ((D x + Q x x) - (D y + Q y y)) - (Q x x - Q y y) := by
    abel
  have hcompare :
      ‖x - y‖ ≤ ‖(D x + Q x x) - (D y + Q y y)‖ + (1 / 2 : ℝ) * ‖x - y‖ :=
    calc
      ‖x - y‖ ≤ ‖D x - D y‖ := hD x hx.1 y hy.1
      _ ≤ ‖(D x + Q x x) - (D y + Q y y)‖ + ‖Q x x - Q y y‖ := by
        rw [hlinear]
        exact norm_sub_le _ _
      _ ≤ ‖(D x + Q x x) - (D y + Q y y)‖ + (1 / 2 : ℝ) * ‖x - y‖ :=
        add_le_add_right hquad _
  linarith only [hcompare]

end QuadraticEstimate

/-- An image limit determines the strong limit in the same closed set. -/
private theorem liftImageLimit {U V₀ : Type u}
    [NormedAddCommGroup U] [CompleteSpace U] [NormedAddCommGroup V₀]
    (S : Set U) (F : U → V₀) (hS : IsClosed S) (hF : Continuous F)
    (hDistance : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 2 * ‖F x - F y‖)
    (x : ℕ → U) (y : V₀) (hx : ∀ n, x n ∈ S)
    (hy : Tendsto (fun n => F (x n)) atTop (𝓝 y)) :
    ∃ z ∈ S, Tendsto x atTop (𝓝 z) ∧ F z = y ∧
      (∀ w ∈ S, F w = y → w = z) ∧
      ∀ n, ‖x n - z‖ ≤ 2 * ‖F (x n) - y‖ := by
  have hCauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro a ha
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hy.cauchySeq (a / 2) (div_pos ha (by norm_num))
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    calc
      ‖x m - x n‖ ≤ 2 * ‖F (x m) - F (x n)‖ := hDistance _ (hx m) _ (hx n)
      _ < a := by linarith only [hmn]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hzS : z ∈ S := hS.mem_of_tendsto hz (Eventually.of_forall hx)
  have hzy : F z = y := tendsto_nhds_unique (hF.continuousAt.tendsto.comp hz) hy
  refine ⟨z, hzS, hz, hzy, ?_, ?_⟩
  · intro w hw hwy
    have hwz := hDistance w hw z hzS
    rw [hwy, hzy, sub_self, norm_zero, mul_zero] at hwz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hwz (norm_nonneg _)))
  · intro n
    rw [← hzy]
    exact hDistance (x n) (hx n) z hzS


theorem the_small_quadratic_perturbation_of_a_coercive_linear_map_preserves_distances_and_closes_with_strict_margin :
  ∀ (U V₀ : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀],
    ∀ (T : Set U) (D : U →L[ℝ] V₀) (Q : U →L[ℝ] U →L[ℝ] V₀),
      IsClosed T → (0 : U) ∈ T →
      (∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ ≤ ‖D x - D y‖) →
      let F := fun x => D x + Q x x
      ∀ (r K : ℝ), 0 < r → 0 ≤ K →
      ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 2 * ‖Q‖ * δ ≤ 1 / 2 ∧
        2 * K * ε < δ / 2 ∧
        let A := T ∩ Metric.closedBall (0 : U) δ
        (∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧
        (∀ x ∈ A, ‖x‖ ≤ 2 * ‖F x‖ ∧
          (∀ η : ℝ, η ≤ ε → ‖F x‖ ≤ K * η → ‖x‖ ≤ 2 * K * η ∧ ‖x‖ < δ / 2)) ∧
        IsClosed (F '' A) ∧
        ∀ (x : ℕ → U) (y : V₀), (∀ n, x n ∈ A) → Tendsto (fun n => F (x n)) atTop (𝓝 y) →
          ∃ z ∈ A, Tendsto x atTop (𝓝 z) ∧ F z = y ∧
            (∀ w ∈ A, F w = y → w = z) ∧
            (∀ n, ‖x n - z‖ ≤ 2 * ‖F (x n) - y‖) ∧
            (∀ η : ℝ, η ≤ ε → ‖y‖ ≤ K * η → ‖z‖ ≤ 2 * K * η ∧ ‖z‖ < δ / 2) := by
  intro U V₀ _ _ _ _ _ T D Q hT h0 hD F r K hr hK
  obtain ⟨δ, ε, hδ, hδr, hε, hqquad, hmargin⟩ :=
    chooseRadii ‖Q‖ r K (norm_nonneg Q) hr hK
  refine ⟨δ, ε, hδ, hδr, hε, hqquad, hmargin, ?_⟩
  let S := T ∩ Metric.closedBall (0 : U) δ
  have hS : IsClosed S := hT.inter Metric.isClosed_closedBall
  have hS0 : (0 : U) ∈ S := ⟨h0, Metric.mem_closedBall_self hδ.le⟩
  have hF0 : F 0 = 0 := by simp [F]
  have hF : Continuous F :=
    D.continuous.add (Q.continuous.clm_apply continuous_id)
  have hdist : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 2 * ‖F x - F y‖ :=
    fun x hx y hy => inverseDistance T D Q hD δ hqquad x y hx hy
  have hsize : ∀ x ∈ S, ‖x‖ ≤ 2 * ‖F x‖ := by
    intro x hx
    simpa only [hF0, sub_zero] using hdist x hx 0 hS0
  have hsmall :
      ∀ x ∈ S, ∀ η : ℝ, η ≤ ε → ‖F x‖ ≤ K * η →
        ‖x‖ ≤ 2 * K * η ∧ ‖x‖ < δ / 2 := by
    intro x hx η hη hFη
    have hbound : ‖x‖ ≤ 2 * K * η := by
      calc
        ‖x‖ ≤ 2 * ‖F x‖ := hsize x hx
        _ ≤ 2 * (K * η) := mul_le_mul_of_nonneg_left hFη (by norm_num)
        _ = 2 * K * η := by ring
    have hKη : 2 * K * η ≤ 2 * K * ε :=
      mul_le_mul_of_nonneg_left hη (mul_nonneg (by norm_num) hK)
    exact ⟨hbound, (hbound.trans hKη).trans_lt hmargin⟩
  have hClosedImage : IsClosed (F '' S) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hy
    choose x hx hfx using hv
    have hlim : Tendsto (fun n => F (x n)) atTop (𝓝 y) := by
      have heq : (fun n => F (x n)) = v := funext hfx
      rwa [heq]
    obtain ⟨z, hz, _, hzy, _, _⟩ := liftImageLimit S F hS hF hdist x y hx hlim
    exact ⟨z, hz, hzy⟩
  change (∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧ _
  refine ⟨hdist, fun x hx => ⟨hsize x hx, hsmall x hx⟩, hClosedImage, ?_⟩
  intro x y hx hy
  obtain ⟨z, hz, hzlim, hzy, hUnique, hRate⟩ := liftImageLimit S F hS hF hdist x y hx hy
  refine ⟨z, hz, hzlim, hzy, hUnique, hRate, ?_⟩
  intro η hη hcurv
  exact hsmall z hz η hη (hzy.symm ▸ hcurv)

end KnotHolonomy.ProofExecution20261113.TheCoulombCurvatureMapOnASmallClosedBallHasAQuantitativeInverseAndStrictInteriorLimits

