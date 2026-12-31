import KnotHolonomy.ProofExecution20261113.OriginalAllConstantLocalTestsUseOneComparisonOfTheActualSolidTorusTransports
import KnotHolonomy.ProofExecution20261113.OriginalAlignedFiniteHolonomyIncrementsControlTheActualPhysicalDerivativePairings
import KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalTestsAndAlmostEverywhereBoundsControlTheSameAlignedSpatialVelocity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open KnotHolonomy.Dots.Development.FlatCorrespondence
open B2825NativeVolterraTimeMassBounds
open scoped unitInterval
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxRecDepth 30000
set_option maxHeartbeats 64000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame
open OriginalTwoConstantConjugateDirectionsHaveNearbyIncrementsOnTheirActualNonzeroSet
open B2822ExplicitDiskSecondRow
open OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
set_option maxHeartbeats 110000000
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
open OriginalAllConstantLocalTestsUseOneComparisonOfTheActualSolidTorusTransports OriginalAlignedFiniteHolonomyIncrementsControlTheActualPhysicalDerivativePairings OriginalLocalPhysicalTestsAndAlmostEverywhereBoundsControlTheSameAlignedSpatialVelocity
open private adjointDirection adjointDirection_apply adjointDirection_inv_cancel
  adjoint_test_support tracePairing_adjoint directionDifference tracePairing_difference from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance

namespace KnotHolonomy.ProofExecution20261113.OriginalEachAlignedActualSingleGradientIsCauchyAtTheTestPointOfTheEnd

private theorem pulled_test {K : Representative} (ν : ℕ)
    (L : SU2) (W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) :
    let g : SmoothGauge K := ⟨fun _ => L, contMDiff_const⟩
    let D := adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g) W
    HasCompactSupport (testNormSquare ν D) ∧
    (∀ x u, D.val x u = star (L : Matrix2) * W.val x u * (L : Matrix2)) ∧
    ∀ (F : SmoothConnection K) (x : Complement K),
      tracePairingDensity ν (adjointDirection g F) W x =
        tracePairingDensity ν F D x := by
  intro g D
  refine ⟨?_,?_,?_⟩
  · change IsCompact (tsupport (testNormSquare ν (adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g) W)))
    rw [adjoint_test_support]
    exact hW
  · intro x u
    rw [show D = adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g) W from rfl, adjointDirection_apply]
    change ((L⁻¹ : SU2) : Matrix2) * W.val x u * (((L⁻¹)⁻¹ : SU2) : Matrix2) = _
    rw [inv_inv]
    rfl
  · intro F x
    have ht := tracePairing_adjoint ν g F D x
    have hc : adjointDirection g D = W := adjointDirection_inv_cancel g W
    rw [hc] at ht
    exact ht

private theorem difference_test {K : Representative} {ν : ℕ}
    {P : WeightedFamily K} (V : SmoothGradientOutput ν P) (p : Perturbation)
    (A B W : SmoothConnection K) (L M : SU2)
    (hW : HasCompactSupport (testNormSquare ν W)) :
    let g : SmoothGauge K := ⟨fun _ => L, contMDiff_const⟩
    let f : SmoothGauge K := ⟨fun _ => M, contMDiff_const⟩
    let D := adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g) W
    let E := adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv f) W
    let H := directionDifference (adjointDirection g (V.gradient p A))
      (adjointDirection f (V.gradient p B))
    let μ := patchedConeMeasure K (ν : ℝ)
    Integrable (tracePairingDensity ν H W) μ ∧
    (∫ x, tracePairingDensity ν H W x ∂μ) =
      (∫ x, tracePairingDensity ν (V.gradient p A) D x ∂μ) -
        (∫ x, tracePairingDensity ν (V.gradient p B) E x ∂μ) := by
  intro g f D E H μ
  obtain ⟨hD,_,hL⟩ := pulled_test ν L W hW
  obtain ⟨hE,_,hM⟩ := pulled_test ν M W hW
  have ha := V.integrable p A D hD
  have hb := V.integrable p B E hE
  have he : tracePairingDensity ν H W =
      fun x => tracePairingDensity ν (V.gradient p A) D x -
        tracePairingDensity ν (V.gradient p B) E x := by
    funext x
    unfold H
    rw [tracePairing_difference]
    exact congrArg₂ (fun a b : ℝ => a - b) (hL (V.gradient p A) x) (hM (V.gradient p B) x)
  rw [he]
  exact ⟨ha.sub hb, integral_sub ha hb⟩

private theorem local_velocity {K : Representative} {ν : ℕ} (hν : 0 < (ν : ℝ))
    (y : Complement K) (v : TangentSpace (𝓡 3) y) :
    let μ := patchedConeMeasure K (ν : ℝ)
    ∃ R : ℝ, 0 < R ∧ ∀ (L M : SU2) (F H : SmoothConnection K) (d : ℝ), 0 ≤ d →
      let g : SmoothGauge K := ⟨fun _ => L, contMDiff_const⟩
      let f : SmoothGauge K := ⟨fun _ => M, contMDiff_const⟩
      let B := directionDifference (adjointDirection g F) (adjointDirection f H)
      (∃ O ∈ 𝓝 y, ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
        (∀ x ∉ O, ∀ u : TangentSpace (𝓡 3) x, W.val x u = 0) →
        Integrable (tracePairingDensity ν B W) μ ∧
        |∫ x, tracePairingDensity ν B W x ∂μ| ≤
          d * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ)) →
      ‖(L : Matrix2) * F.val y v * star (L : Matrix2) -
        (M : Matrix2) * H.val y v * star (M : Matrix2)‖ ≤ R * d := by
  intro μ
  obtain ⟨R,hR,hpoint⟩ :=
    the_same_velocity_constant_controls_aligned_evaluations_from_physical_rows_and_local_tests
      K ν hν y v
  refine ⟨R,hR,?_⟩
  intro L M F H d hd g f B htests
  have hx := (hpoint B d hd).2 htests 1
  change ‖(1 : Matrix2) * B.val y v * star (1 : Matrix2)‖ ≤ R * d at hx
  rw [one_mul, star_one, mul_one] at hx
  change ‖(adjointDirection g F).val y v - (adjointDirection f H).val y v‖ ≤ R * d at hx
  rw [adjointDirection_apply, adjointDirection_apply] at hx
  exact hx

private theorem small_parameter (R S ε : ℝ) (hR : 0 < R) (hS : 0 ≤ S) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ R * (S * δ * 64) < ε := by
  let B := R * S * 64 + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  refine ⟨δ,hδ,?_⟩
  calc
    R * (S * δ * 64) = B * δ - δ := by unfold B; ring
    _ < B * δ := sub_lt_self _ hδ
    _ = ε := mul_div_cancel₀ _ hB.ne'

theorem one_actual_generator_has_all_its_aligned_spatial_limits_at_the_same_test_point :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (P : WeightedFamily K) (k : ℕ),
    let g := P.generator k
    ∀ (A : ℕ → SmoothConnection K) (y : Complement K) (G : ℕ → Complement K → SU2)
      (C : ℕ → Fin g.arity → ℂ → ℝ → Matrix2),
      let γ := g.tori.curve
      let I₀ := Icc (0 : ℝ) 1
      (∀ n, ContinuousAt (fun p => (G n p : Matrix2)) y) →
      (∀ n i z s, ‖z‖ ≤ 1 → s ∈ I₀ →
        let q := γ i z s
        let v := realCurveTangent (𝓡 3) (γ i z) s
        HasDerivWithinAt (fun t => (G n (γ i z t) : Matrix2))
          ((G n q : Matrix2) * (A n).val q v - C n i z s * (G n q : Matrix2)) I₀ s) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i z s,
        ‖z‖ ≤ 1 → s ∈ I₀ → ‖C m i z s - C n i z s‖ < ε) →
      ∀ (V : SmoothGradientOutput ν P) (v : TangentSpace (𝓡 3) y),
        let p : Perturbation := lp.single 1 k (P.weight k)
        CauchySeq (fun n => (G n y : Matrix2) *
          (V.gradient p (A n)).val y v * star (G n y : Matrix2)) := by
  intro K ν hν P k g A y G C γ I₀ hcont hd hc V v p
  obtain ⟨S,hS,hpair⟩ :=
    two_actual_single_generator_tests_are_close_for_aligned_holonomies_and_their_right_increments
      K ν hν P k
  obtain ⟨R,hR,hpoint⟩ := local_velocity hν y v
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := small_parameter R S ε hR hS hε
  obtain ⟨N,hN⟩ :=
    uniformly_cauchy_gauge_coefficients_control_all_actual_test_increments_in_a_neighborhood
      K g A y G C hcont hd hc δ hδ
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  obtain ⟨O,hO,hinc⟩ := hN m hm n hn
  let L := G m y
  let M := G n y
  let F := V.gradient p (A m)
  let H := V.gradient p (A n)
  let d := S * δ * 64
  have hd₀ : 0 ≤ d := by unfold d; positivity
  apply lt_of_le_of_lt _ hsmall
  apply hpoint L M F H d hd₀
  refine ⟨O,hO,?_⟩
  intro W hW hw
  let l : SmoothGauge K := ⟨fun _ => L, contMDiff_const⟩
  let r : SmoothGauge K := ⟨fun _ => M, contMDiff_const⟩
  let D := adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv l) W
  let E := adjointDirection (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv r) W
  obtain ⟨hD,hdD,_⟩ := pulled_test ν L W hW
  obtain ⟨hE,hdE,_⟩ := pulled_test ν M W hW
  have hin := hinc W D E hw hdD hdE
  have hbound := hpair V (A m) (A n) W D E δ 64 hδ.le (by norm_num) hW hD hE hin
  obtain ⟨hi,he⟩ := difference_test V p (A m) (A n) W L M hW
  refine ⟨hi,?_⟩
  change |∫ x, tracePairingDensity ν
      (directionDifference (adjointDirection l F) (adjointDirection r H)) W x
      ∂patchedConeMeasure K (ν : ℝ)| ≤ _
  exact (congrArg (fun a : ℝ => |a|) he).le.trans hbound

end KnotHolonomy.ProofExecution20261113.OriginalEachAlignedActualSingleGradientIsCauchyAtTheTestPointOfTheEnd
