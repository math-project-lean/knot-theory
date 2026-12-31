import KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric
import KnotHolonomy.ProofExecution20261113.OriginalBoundedSignedColorFieldsWithStrongProjectedForcingGainTheSameFirstInteriorDerivatives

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

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets

private theorem continuous_color_encoding
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    Continuous (fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)) := by
  let coords := fun (F : Fin 4 → V) (p : Fin 3 × Fin 4) => colorRead b p.1 (F p.2)
  have hcoords : Continuous coords := by
    apply continuous_pi
    intro p
    exact (colorRead b p.1).continuous.comp (_root_.continuous_apply p.2)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 4 => ℝ)).comp hcoords

-- Include the limit in the compact set of representative fields. Evaluating
-- all four fields jointly on this set times K gives one bound independent of
-- both the point and the term of the sequence.
private theorem compact_encoded_family
    (K : Set E4) (hK : IsCompact K)
    (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V))
    (hw : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i)))
    (enc : (Fin 4 → V) → C) (henc : Continuous enc) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : K,
      (∀ n, ‖enc (fun i => W n i z)‖ ≤ M) ∧
      CauchySeq (fun n => enc (fun i => W n i z)) := by
  let Y := Fin 4 → (↥K →ᵇ V)
  let read : Y × ↥K → Fin 4 → V := fun p i => p.1 i p.2
  have hread : Continuous read := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun p : Y × ↥K => p.1 i) :=
      (_root_.continuous_apply i).comp continuous_fst
    exact hi.eval continuous_snd
  let out : Y × ↥K → C := fun p => enc (read p)
  have hout : Continuous out := henc.comp hread
  have hlim : Tendsto W atTop (𝓝 w) := tendsto_pi_nhds.mpr hw
  have hfields : IsCompact (insert w (Set.range W)) := hlim.isCompact_insert_range
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hprod : IsCompact ((insert w (Set.range W)) ×ˢ (Set.univ : Set ↥K)) :=
    hfields.prod isCompact_univ
  obtain ⟨M, hM⟩ := hprod.exists_bound_of_continuousOn hout.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro z
  constructor
  · intro n
    have hmem : W n ∈ insert w (Set.range W) :=
      Set.mem_insert_of_mem _ (Set.mem_range_self n)
    have hbound : ‖out (W n, z)‖ ≤ M := hM (W n, z) ⟨hmem, Set.mem_univ z⟩
    exact hbound.trans (le_max_left _ _)
  · have hpair : Tendsto (fun n => (W n, z)) atTop (𝓝 (w, z)) :=
      hlim.prodMk_nhds tendsto_const_nhds
    have ht : Tendsto (fun n => out (W n, z)) atTop (𝓝 (out (w, z))) :=
      (hout.tendsto (w, z)).comp hpair
    exact ht.cauchySeq

-- Intersect the countably many full-measure sets before evaluating a
-- sequence. The representatives here are on K and the jets are on O.
private theorem bounded_zeroth_jets
    (K O : Set E4) (hK : IsCompact K) (hOK : O ⊆ K)
    (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V))
    (hw : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i)))
    (enc : (Fin 4 → V) → C) (henc : Continuous enc)
    (F : ℕ → E4 → Fin 4 → V) (u : ℕ → Slots O)
    (hW : ∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K,
      ∀ hz : z ∈ K, W n i ⟨z,hz⟩ = F n z i)
    (hu : ∀ n, (fun z => u n [] z) =ᵐ[(volume : Measure E4).restrict O]
      fun z => enc (F n z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂(volume : Measure E4).restrict O,
      (∀ n, ‖u n [] z‖ ≤ M) ∧ CauchySeq (fun n => u n [] z) := by
  obtain ⟨M, hM, hseq⟩ := compact_encoded_family K hK W w hw enc henc
  refine ⟨M, hM, ?_⟩
  let muO := (volume : Measure E4).restrict O
  have hmem : ∀ᵐ z ∂muO, z ∈ K :=
    ae_restrict_of_ae_restrict_of_subset hOK (ae_restrict_mem hK.measurableSet)
  have hrep : ∀ᵐ z ∂muO, ∀ n i, ∀ hz : z ∈ K, W n i ⟨z,hz⟩ = F n z i := by
    apply ae_restrict_of_ae_restrict_of_subset hOK
    exact ae_all_iff.mpr (fun n => ae_all_iff.mpr (hW n))
  have hzero : ∀ᵐ z ∂muO, ∀ n, u n [] z = enc (F n z) := ae_all_iff.mpr hu
  filter_upwards [hmem, hrep, hzero] with z hz hrepz hzeroz
  let x : K := ⟨z, hz⟩
  have hfield : ∀ n, F n z = (fun i => W n i x) := by
    intro n
    funext i
    exact (hrepz n i hz).symm
  have heval : ∀ n, u n [] z = enc (fun i => W n i x) := by
    intro n
    exact (hzeroz n).trans (congrArg enc (hfield n))
  constructor
  · intro n
    rw [heval n]
    exact (hseq x).1 n
  · have heq : (fun n => u n [] z) = (fun n => enc (fun i => W n i x)) :=
      funext heval
    rw [heq]
    exact (hseq x).2

private theorem projected_representative_equation
    (O : Set E4) (h : MetricField) (u : ℕ → Slots O)
    (R : ℕ → E4 → C) (p : ℕ → Lp C 2 ((volume : Measure E4).restrict O))
    (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (hp : ∀ n, (fun z => p n z) =ᵐ[(volume : Measure E4).restrict O] R n)
    (hsys : ∀ n, (fun z => ∑ j : Fin 4, signedPrincipal (h z) 1 j (u n [j] z))
      =ᵐ[(volume : Measure E4).restrict O]
        fun z => R n z + B z (u n [] z) + T z (u n [] z) (u n [] z)) :
    ∀ n, (fun z => ∑ j : Fin 4, signedPrincipal (h z) 1 j (u n [j] z))
      =ᵐ[(volume : Measure E4).restrict O]
        fun z => p n z + B z (u n [] z) + T z (u n [] z) (u n [] z) := by
  intro n
  refine (hsys n).trans ?_
  filter_upwards [hp n] with z hz
  exact congrArg (fun y : C => y + B z (u n [] z) + T z (u n [] z) (u n [] z)) hz.symm

private theorem restricted_jet_reads
    (O D : Set E4) (hDO : D ⊆ O)
    (u : ℕ → Slots O) (v : ℕ → Slots D)
    (a : ℕ → E4 → C) (da : ℕ → Fin 4 → E4 → C)
    (hzero : ∀ n, (fun z => u n [] z) =ᵐ[(volume : Measure E4).restrict O] a n)
    (hone : ∀ n j, (fun z => u n [j] z) =ᵐ[(volume : Measure E4).restrict O] da n j)
    (hjet : ∀ n, OrderedWeakJets D 1 (v n))
    (hread : ∀ n, ∀ l : List (Fin 4), l.length ≤ 1 →
      (fun z => v n l z) =ᵐ[(volume : Measure E4).restrict D] fun z => u n l z) :
    ∀ n, OrderedWeakJets D 1 (v n) ∧
      ((fun z => v n [] z) =ᵐ[(volume : Measure E4).restrict D] a n) ∧
      (∀ j, (fun z => v n [j] z) =ᵐ[(volume : Measure E4).restrict D] da n j) := by
  intro n
  refine ⟨hjet n, ?_, ?_⟩
  · refine (hread n [] (by decide)).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset hDO (hzero n)
  · intro j
    refine (hread n [j] (by simp)).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset hDO (hone n j)

theorem the_chosen_physical_subsequence_has_strong_first_color_jets_whenever_its_actual_projection_converges :
  ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X)
    (b : OrthonormalBasis (Fin 3) ℝ V),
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
    ∀ O D : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ Metric.ball 0 r →
    IsOpen D → closure D ⊆ O →
    let muO := (volume : Measure E4).restrict O
    let muD := (volume : Measure E4).restrict D
    ∀ p : ℕ → Lp C 2 muO, (∀ n, (fun z => p n z) =ᵐ[muO] R (s n)) →
    CauchySeq p →
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D 1 (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D 1 q ∧ ∀ l : List (Fin 4), l.length ≤ 1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l)) := by
  obtain ⟨θ, hθ, hsmall, hgain⟩ :=
    bounded_pointwise_color_limits_and_the_strong_projected_term_give_the_actual_first_order_interior_convergence
  refine ⟨θ, hθ, hsmall, ?_⟩
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b P h VA VJ ξ enc R a da htr hselected
    r _hr hr₈ hball hbox hsmooth hinv K₀ s W w hW hw
    O D hO hcompact hcl hD hinner muO muD p hp hcauchy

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
  have hclBall : closure O ⊆ Ball := hcl.trans (hclosed.trans hball)
  have hOBall : O ⊆ Ball := subset_closure.trans hclBall
  have hDO : D ⊆ O := subset_closure.trans hinner
  have hOK : O ⊆ K₀ := by
    have hsmallCore : Metric.closedBall (0 : E4) r ⊆ K₀ :=
      Metric.closedBall_subset_closedBall hr₈.le
    exact subset_closure.trans (hcl.trans (hclosed.trans hsmallCore))

  -- Use a single pair of corrections and a single choice of ordered slots
  -- for the full family. Only after that choice do we evaluate at s n.
  obtain ⟨B, T, hB, hT, hfamily⟩ :=
    the_chosen_original_gauges_solve_the_signed_system_with_their_exact_rescaled_projection_and_weak_derivatives
      m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ b htr hselected
  have hBc : ContinuousOn B (closure O) := hB.continuousOn.mono hclBall
  have hTc : ContinuousOn T (closure O) := hT.continuousOn.mono hclBall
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
    p B T hp hsys

  -- The compact representatives supply precisely the zeroth read used in
  -- the quadratic term, with no replacement of the gauge or its projection.
  have hK : IsCompact K₀ := isCompact_closedBall _ _
  have henc : Continuous enc := continuous_color_encoding b
  let F := fun (n : ℕ) (z : E4) (i : Fin 4) => (as_ (s n) i).val.1 z
  have hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂muO,
      (∀ n, ‖u n [] z‖ ≤ M) ∧ CauchySeq (fun n => u n [] z) :=
    bounded_zeroth_jets K₀ O hK hOK W w hw enc henc F u hW hzero
  obtain ⟨v, hv, hread, q, hq, hlimit⟩ :=
    hgain core O D h 1 hcore hperiod (Or.inl rfl) hsmooth hgram
      hO hcompact hcl hD hinner u p B T hu heq hBc hTc hbounded hcauchy
  refine ⟨v, q, ?_, hq, hlimit⟩
  exact restricted_jet_reads O D hDO u v (fun n => a (s n)) (fun n => da (s n))
    hzero hone hv hread

end KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets
