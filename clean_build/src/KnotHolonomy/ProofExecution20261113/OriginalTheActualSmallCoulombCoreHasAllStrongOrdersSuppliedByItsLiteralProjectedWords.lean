import KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric
import KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000

open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
set_option maxHeartbeats 164000000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
set_option maxHeartbeats 209000000
set_option maxRecDepth 70000
open OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric OriginalBoundedSignedColorFieldsWithStrongProjectedForcingGainTheSameFirstInteriorDerivatives
set_option maxHeartbeats 234000000
open OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence
open private continuous_color_encoding bounded_zeroth_jets projected_representative_equation from
  KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets
set_option maxHeartbeats 235000000
set_option maxRecDepth 63000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords

private theorem test_pairing_as_inner
    {μ : Measure E4} (z : Lp C 2 μ) (v : E4 → C) (hv : MemLp v 2 μ) :
    (∫ x, inner ℝ (z x) (v x) ∂μ) =
      inner ℝ z (hv.toLp v) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  change (hv.toLp v) x = v x at hx
  rw [hx]

private theorem convergence_against_fixed_test
    {μ : Measure E4} (z : ℕ → Lp C 2 μ) (y : Lp C 2 μ)
    (hz : Tendsto z atTop (𝓝 y))
    (v : E4 → C) (hv : MemLp v 2 μ) :
    Tendsto (fun n => ∫ x, inner ℝ (z n x) (v x) ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (y x) (v x) ∂μ)) := by
  have hconst : Tendsto (fun _ : ℕ => hv.toLp v) atTop (𝓝 (hv.toLp v)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun n => inner ℝ (z n) (hv.toLp v))
      atTop (𝓝 (inner ℝ y (hv.toLp v))) :=
    hz.inner hconst
  rw [test_pairing_as_inner y v hv]
  refine hlim.congr fun n => ?_
  exact (test_pairing_as_inner (z n) v hv).symm

-- Pass each test identity to the limit with the original directional
-- derivative of the test. No pointwise choice for the limiting slots is used.
private theorem closed_ordered_test_identities
    (P : Set E4) (k : ℕ) (z : ℕ → Slots P) (q : Slots P)
    (hz : ∀ n, OrderedWeakJets P (k+1) (z n))
    (hlim : ∀ w : List (Fin 4), w.length ≤ k+1 →
      Tendsto (fun n => z n w) atTop (𝓝 (q w))) :
    OrderedWeakJets P (k+1) q := by
  intro w i hi v hv hvc hvP
  let μ := (volume : Measure E4).restrict P
  let d : E4 := EuclideanSpace.single i (1 : ℝ)
  let dv : E4 → C := fun x => fderiv ℝ v x d
  have hv₂ : MemLp v 2 μ :=
    hv.continuous.memLp_of_hasCompactSupport hvc
  have hdv : Continuous dv :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdvc : HasCompactSupport dv :=
    HasCompactSupport.fderiv_apply ℝ hvc d
  have hdv₂ : MemLp dv 2 μ :=
    hdv.memLp_of_hasCompactSupport hdvc
  have hlength : (i :: w).length ≤ k+1 := by
    rw [List.length_cons]
    exact hi
  have hleft := convergence_against_fixed_test
    (μ := μ) (fun n => z n (i :: w)) (q (i :: w))
    (hlim (i :: w) hlength) v hv₂
  have hright := convergence_against_fixed_test
    (μ := μ) (fun n => z n w) (q w) (hlim w hi.le) dv hdv₂
  have hident (n : ℕ) :
      (∫ x, inner ℝ (z n (i :: w) x) (v x) ∂μ) =
      -(∫ x, inner ℝ (z n w x) (dv x) ∂μ) :=
    hz n w i hi v hv hvc hvP
  have hleft' : Tendsto
      (fun n => -(∫ x, inner ℝ (z n w x) (dv x) ∂μ))
      atTop (𝓝 (∫ x, inner ℝ (q (i :: w) x) (v x) ∂μ)) :=
    hleft.congr hident
  exact tendsto_nhds_unique hleft' hright.neg

-- A single evaluation is continuous in all four compact representatives.
-- The point stays fixed in the subtype throughout this argument.
private theorem encoded_point_limit
    (K : Set E4)
    (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V))
    (hw : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i)))
    (enc : (Fin 4 → V) → C) (henc : Continuous enc) (x : K) :
    Tendsto (fun n => enc (fun i => W n i x)) atTop
      (𝓝 (enc (fun i => w i x))) := by
  let Y := Fin 4 → (↥K →ᵇ V)
  let read : Y → Fin 4 → V := fun f i => f i x
  have hread : Continuous read := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun f : Y => f i) := _root_.continuous_apply i
    have hx : Continuous (fun _ : Y => x) := continuous_const
    exact hi.eval hx
  have hlim : Tendsto W atTop (𝓝 w) := tendsto_pi_nhds.mpr hw
  have hencoded : Continuous (fun f : Y => enc (read f)) :=
    henc.comp hread
  exact (hencoded.tendsto w).comp hlim

-- Strong convergence fixes the L² class. Compare a pointwise convergent
-- subsequence with the given continuous limit to identify its zeroth read.
private theorem strong_zeroth_slot_reads_the_compact_limit
    (K D : Set E4) (hDK : D ⊆ K)
    (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V))
    (hw : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i)))
    (enc : (Fin 4 → V) → C) (henc : Continuous enc)
    (F : ℕ → E4 → Fin 4 → V) (v : ℕ → Slots D) (q : Slots D)
    (hW : ∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K,
      ∀ hz : z ∈ K, W n i ⟨z,hz⟩ = F n z i)
    (hv : ∀ n, (fun z => v n [] z) =ᵐ[(volume : Measure E4).restrict D]
      fun z => enc (F n z))
    (hlim : Tendsto (fun n => v n []) atTop (𝓝 (q []))) :
    ∀ᵐ z ∂(volume : Measure E4).restrict D, ∀ hz : z ∈ K,
      q [] z = enc (fun i => w i ⟨z,hz⟩) := by
  let muD := (volume : Measure E4).restrict D
  have hmeasure : TendstoInMeasure muD (fun n z => v n [] z) atTop
      (fun z => q [] z) :=
    tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨τ, hτ, hpoint⟩ := hmeasure.exists_seq_tendsto_ae
  have hrep : ∀ᵐ z ∂muD, ∀ n i, ∀ hz : z ∈ K,
      W n i ⟨z,hz⟩ = F n z i := by
    apply ae_restrict_of_ae_restrict_of_subset hDK
    exact ae_all_iff.mpr (fun n => ae_all_iff.mpr (hW n))
  have hzero : ∀ᵐ z ∂muD, ∀ n, v n [] z = enc (F n z) :=
    ae_all_iff.mpr hv
  filter_upwards [hpoint, hrep, hzero] with z hpointz hrepz hzeroz
  intro hz
  let x : K := ⟨z,hz⟩
  have hfield (n : ℕ) : F n z = (fun i => W n i x) := by
    funext i
    exact (hrepz n i hz).symm
  have heval (n : ℕ) : v n [] z = enc (fun i => W n i x) :=
    (hzeroz n).trans (congrArg enc (hfield n))
  have hsub : Tendsto (fun n => enc (fun i => W (τ n) i x)) atTop
      (𝓝 (enc (fun i => w i x))) :=
    (encoded_point_limit K W w hw enc henc x).comp hτ.tendsto_atTop
  have hsub' : Tendsto (fun n => v (τ n) [] z) atTop
      (𝓝 (enc (fun i => w i x))) :=
    hsub.congr (fun n => (heval (τ n)).symm)
  exact tendsto_nhds_unique hpointz hsub'

theorem the_true_projected_words_on_every_inner_ball_yield_one_more_strong_order_of_the_same_coulomb_field :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ (r : ℝ), 0 < r → r < 1 / 8 →
    Metric.closedBall (0 : E4) r ⊆ Ball →
    Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ContDiffOn ℝ ∞ h (Metric.ball 0 r) →
    (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
    (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
      W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
    (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
    ∀ (y : E4) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
    let O := Metric.ball y r₁
    let muO := (volume : Measure E4).restrict O
    ∀ (k : ℕ) (p : ℕ → Slots O),
      (∀ n, OrderedWeakJets O k (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) →
      (∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l)) →
    ∀ r₂ : ℝ, 0 < r₂ → r₂ < r₁ →
    let D := Metric.ball y r₂
    let muD := (volume : Measure E4).restrict D
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D (k+1) q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      ∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l)) := by
  intro b
  obtain ⟨θ, hθ, hsmall, hgain⟩ :=
    bounded_pointwise_color_convergence_and_the_actual_projected_orders_force_one_more_strong_interior_order
  refine ⟨θ, hθ, hsmall, ?_⟩
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ P h VA VJ ξ enc R a da htr hselected
    r _hr hr₈ hball hbox hsmooth hinv K₀ s W w hW hw
    y r₁ hr₁ hinside O muO k p hp hcauchy r₂ hr₂ hlt D muD

  -- The inverse-metric hypothesis is on the closed core. Restrict it to
  -- the open one, and keep the closure of O inside the smooth region.
  let core := Metric.ball (0 : E4) r
  have hcore : IsOpen core := Metric.isOpen_ball
  have hclosed : core ⊆ Metric.closedBall (0 : E4) r :=
    Metric.ball_subset_closedBall
  have hperiod : core ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} :=
    hclosed.trans hbox
  have hgram : ∀ z ∈ core, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ := by
    intro z hz
    exact hinv z (hclosed hz)
  have hcoreBall : core ⊆ Ball := hclosed.trans hball
  have hunit : Metric.closedBall y r₁ ⊆ Metric.ball (0 : E4) 1 :=
    hinside.trans hcoreBall
  have hOcore : O ⊆ core := Metric.ball_subset_closedBall.trans hinside
  have hOBall : O ⊆ Ball := hOcore.trans hcoreBall
  have hDO : D ⊆ O := Metric.ball_subset_ball hlt.le
  have hOK : O ⊆ K₀ := by
    have hsmallCore : Metric.closedBall (0 : E4) r ⊆ K₀ :=
      Metric.closedBall_subset_closedBall hr₈.le
    exact hOcore.trans (hclosed.trans hsmallCore)
  have hDK : D ⊆ K₀ := hDO.trans hOK

  -- Use a single pair of corrections and a single choice of ordered slots
  -- for the full family. Only after that choice do we evaluate at s n.
  obtain ⟨B, T, hB, hT, hfamily⟩ :=
    the_chosen_original_gauges_solve_the_signed_system_with_their_exact_rescaled_projection_and_weak_derivatives
      m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ b htr hselected
  have hBc : ContDiffOn ℝ ∞ B core := hB.mono hcoreBall
  have hTc : ContDiffOn ℝ ∞ T core := hT.mono hcoreBall
  obtain ⟨jets, hjets⟩ := hfamily O hOBall
  let u : ℕ → Slots O := fun n => jets (s n)
  have hu : ∀ n, OrderedWeakJets O 1 (u n) := fun n => (hjets (s n)).1
  have hzero : ∀ n, (fun z => u n [] z) =ᵐ[muO] a (s n) :=
    fun n => (hjets (s n)).2.1
  have hone : ∀ n j, (fun z => u n [j] z) =ᵐ[muO] da (s n) j :=
    fun n => (hjets (s n)).2.2.1
  have hsys : ∀ n,
      (fun z => ∑ j : Fin 4, signedPrincipal (h z) 1 j (u n [j] z)) =ᵐ[muO]
        fun z => R (s n) z + B z (u n [] z) + T z (u n [] z) (u n [] z) :=
    fun n => (hjets (s n)).2.2.2
  have heq := projected_representative_equation O h u (fun n => R (s n))
    (fun n => p n []) B T (fun n => (hp n).2) hsys

  -- The compact representatives supply precisely the zeroth read used in
  -- the quadratic term, with no replacement of the gauge or its projection.
  have hK : IsCompact K₀ := isCompact_closedBall _ _
  have henc : Continuous enc := continuous_color_encoding b
  let F := fun (n : ℕ) (z : E4) (i : Fin 4) => (as_ (s n) i).val.1 z
  have hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂muO,
      (∀ n, ‖u n [] z‖ ≤ M) ∧ CauchySeq (fun n => u n [] z) :=
    bounded_zeroth_jets K₀ O hK hOK W w hw enc henc F u hW hzero

  -- Apply the gain once, before choosing any word or test function.
  have hpjets : ∀ n, OrderedWeakJets O k (p n) := fun n => (hp n).1
  obtain ⟨v, hv, hread, q, hlimit⟩ :=
    hgain core h 1 hcore hperiod (Or.inl rfl) hsmooth hgram
      y r₁ hr₁ hinside hunit k u p B T hBc hTc hu hpjets heq
      hbounded hcauchy r₂ hr₂ hlt

  -- The original first derivatives are preserved by restriction, even
  -- at k = 0. No extraction is needed to identify these reads.
  have hvzero : ∀ n, (fun z => v n [] z) =ᵐ[muD] a (s n) := by
    intro n
    refine (hread n [] (by decide)).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset hDO (hzero n)
  have hvone : ∀ n j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j := by
    intro n j
    refine (hread n [j] (by simp)).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset hDO (hone n j)
  have hq : OrderedWeakJets D (k+1) q :=
    closed_ordered_test_identities D k v q hv (fun l hl => (hlimit l hl).2)
  have hlimzero : Tendsto (fun n => v n []) atTop (𝓝 (q [])) :=
    (hlimit [] (Nat.zero_le _)).2
  refine ⟨v, q, ?_, hq, ?_, hlimit⟩
  · intro n
    exact ⟨hv n, hvzero n, hvone n⟩
  · exact strong_zeroth_slot_reads_the_compact_limit K₀ D hDK W w hw
      enc henc F v q hW hvzero hlimzero

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
