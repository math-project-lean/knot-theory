import KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor
import KnotHolonomy.ProofExecution20261113.OriginalActualWeakFrameComparisonsHaveFourStrongOrdersAtEveryCommonPhysicalLift
import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V Ball ClosedBall Sphere μ σ MetricField)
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
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 38000000
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover
open scoped BoundedContinuousFunction
open scoped Classical Pointwise
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalWeakCurvatureYieldsOneCountableCoverWithItsActualGaugesAndAllLiftedSubcores OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle
set_option maxRecDepth 26000
set_option maxHeartbeats 54000000
open OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames
open OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
open OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts
set_option maxHeartbeats 68000000
set_option maxRecDepth 32000
open OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift OriginalActiveChartReadingsGiveAUniqueNormalizedComparisonAtEachAnchor
open OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods
set_option maxHeartbeats 85000000
open OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor OriginalActualWeakFrameComparisonsHaveFourStrongOrdersAtEveryCommonPhysicalLift OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (onAmbient MatrixRep)
open scoped BoundedContinuousFunction Classical
set_option maxHeartbeats 1260000000
set_option maxRecDepth 188000
set_option synthInstance.maxHeartbeats 8700000
set_option synthInstance.maxSize 8500
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCountableEdgeChoiceHasAllPhysicalThirdOrderAndStrongFourthOrderComparisons

universe u

theorem the_actual_twelve_third_order_slots_on_both_sides_supply_every_finite_family_of_strong_transition_edges :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (A : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → Fin 4 → E4 → V)
    (M : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃L[ℝ] E4)
    (t : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℝ)
    (a : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → Fin 4 → E4 → V)
    (φ : ℕ → ℕ) (b₀ : OrthonormalBasis (Fin 3) ℝ V),
    SameCompactFrameComparisons S (fun i : ↥D₀ => i.val)
      (fun i => A i.val) (fun i => M i.val) (fun i => t i.val) (fun i => α i.val)
      (fun i => a i.val) (fun i => U₁ i.val) φ (fun i => O i.val) →
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    let enc := fun f : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => b₀.repr (f p.2) p.1) :
       OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra.C)
    ∀ (W : ↥D₀ → ℕ → Fin 4 → (↥B →ᵇ V)) (p : ↥D₀ → Fin 4 → (↥B →ᵇ V)),
      (∀ i n j, ∀ᵐ z ∂(volume : Measure E4).restrict B,
         ∀ hz : z ∈ B, W i n j ⟨z,hz⟩ = a i.val (φ n) j z) →
      (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      (∀ (i : ↥D₀), ∀ y ∈ B₂, proj i.val (α i.val y) ∈ closure (O i.val) →
        ∀ (ρ : ℕ → ℕ), StrictMono ρ →
        ∃ R : ℝ, 0 < R ∧ Metric.closedBall y R ⊆ B ∧
          let D := Metric.ball y R
          ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D 3 (v n) ∧
            ((fun z => v n [] z) =ᵐ[(volume : Measure E4).restrict D]
              fun z => enc (fun j => a i.val (φ (σ (ρ n))) j z))) ∧
          ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => v n l)) →
      ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (φ ∘ σ ∘ r) ∧
        ∀ r₁ : ℕ → ℕ, StrictMono r₁ →
          SameStrongCoreEdges S D₀ α O U₁ (φ ∘ σ ∘ r ∘ r₁)
            (fun i n j z => matrixRead (if hz : z ∈ B then W i (σ (r (r₁ n))) j ⟨z,hz⟩ else 0)) := by
  intro Knot disk ν omega S D₀ α O U₁ A M t a φ b₀ hcompact G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P I C χ proj B₂ B enc W p hW hp σ hσ slots
  obtain ⟨R, _, hR, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hB : B ⊆ Metric.ball (0 : E4) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hsmall : B₂ ⊆ B := Metric.ball_subset_closedBall
  -- The choice of windows and the extraction precede both finite tests and reindexing.
  refine Exists.elim hcompact (fun Λ atlas => ?_)
  let I₁ := ↥Λ
  let src := fun i : I₁ => i.val.1.1
  let dst := fun i : I₁ => i.val.1.2
  let F := fun i : I₁ => i.val.2.1.1
  let τ := fun i : I₁ => i.val.2.1.2.1
  let c₀ := fun i : I₁ => i.val.2.1.2.2
  let Ω := fun i : I₁ => Metric.ball i.val.2.2.1 (2 * i.val.2.2.2)
  let K := fun i : I₁ => Metric.closedBall i.val.2.2.1 i.val.2.2.2
  let _ : Countable ↥Λ := atlas.1.to_subtype
  have hOriented := atlas.2.1
  have finiteAndFrames := atlas.2.2.2.2
  have hObs := finiteAndFrames.2.1
  have hGeom := finiteAndFrames.2.2.1
  have frameRows := finiteAndFrames.2.2.2
  refine Exists.elim frameRows.2.2.2 (fun hKO fields => ?_)
  refine Exists.elim fields (fun u₀ dstFields => ?_)
  refine Exists.elim dstFields (fun v₀ srcLimits => ?_)
  refine Exists.elim srcLimits (fun p₀ dstLimits => ?_)
  refine Exists.elim dstLimits (fun q₀ values => ?_)
  refine Exists.elim values.2.2.2.2 (fun T₁ lifts => ?_)
  refine Exists.elim lifts (fun Ψ gauged => ?_)
  have hTransport := gauged.1
  refine Exists.elim (gauged.2.2 σ hσ) (fun r limits => ?_)
  refine Exists.elim limits (fun L selected => ?_)
  have hProducts := selected.2.2.2.1
  have hFinite := selected.2.2.2.2.1
  refine ⟨r, selected.1, selected.2.1, ?_⟩
  intro r₁ hr₁
  unfold SameStrongCoreEdges
  intro G'
  let := G'.ambientT2
  let := G'.ambientCharts
  let := G'.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P'
  let _ : MeasurableSpace P' := borel _
  intro I' C' χ' T proj' readFrame B₂' obs q U Reads S₀ ε hε
  obtain ⟨E₀, _, hcover, hlate⟩ := hFinite S₀
  obtain ⟨N, hN⟩ := hlate ε hε
  refine ⟨N, ?_⟩
  intro i hi x hx hxi
  constructor
  · intro l hl j
    let ρ := r ∘ r₁ ∘ l
    have hρ : StrictMono ρ := selected.1.comp (hr₁.comp hl)
    obtain ⟨δ, hδ, hsub, v, hv, hc⟩ := slots i x hx hxi ρ hρ
    have read := the_actual_bounded_continuous_coulomb_fields_and_every_continuous_read_keep_all_original_words
      b₀ 3 x B (a i.val ∘ φ ∘ σ ∘ ρ) (W i ∘ σ ∘ ρ) (p i)
      (fun n => hW i (σ (ρ n)))
      (fun k => (hp i k).comp (hσ.comp hρ).tendsto_atTop)
      δ hδ hsub hB v hv hc
    have hread := read.2 R j
    simp only [hR] at hread
    exact hread
  intro j hj hij hxj
  obtain ⟨e, he, hs, ht, hxe, hy, hxy⟩ :=
    hcover i hi j hj hij x hx ⟨hxi,hxj⟩
  subst i
  subst j
  have hyj : q (dst e).val (F e x) ∈ closure (O (dst e).val) := by
    exact Eq.mp (congrArg (fun w => w ∈ closure (O (dst e).val)) hxy) hxj
  obtain ⟨hF, hI, ho, hsrc, hdst, hτ, hc, _⟩ := hGeom e
  let H := fun n => onAmbient ((L e).rep n)
  let D := fun z => (τ e z).toContinuousLinearEquiv.toContinuousLinearMap
  have hstrong : StrongWithRowsAt 3 x H := by
    refine (the_true_weak_transition_and_the_two_actual_color_slot_families_already_supply_every_strong_row
      b₀ 3 B hB R (F e) (Ω e) (K e) D (c₀ e)
      (a (src e).val ∘ φ ∘ σ ∘ r) (a (dst e).val ∘ φ ∘ σ ∘ r)
      (W (src e) ∘ σ ∘ r) (W (dst e) ∘ σ ∘ r) _ _ (L e) x
      hF hI ho (fun _ hz => hsmall (hsrc hz).1) (fun _ hz => (hsrc hz).2)
      (hdst.trans hsmall) (hKO e) hxe hτ hc
      ⟨fun n => hW (src e) (σ (r n)),
        ⟨p (src e), fun k => (hp (src e) k).comp (hσ.comp selected.1).tendsto_atTop⟩,
        slots (src e) x hx hxi r selected.1⟩
      ⟨fun n => hW (dst e) (σ (r n)),
        ⟨p (dst e), fun k => (hp (dst e) k).comp (hσ.comp selected.1).tendsto_atTop⟩,
        slots (dst e) (F e x) hy hyj r selected.1⟩
      (selected.2.2.1 e).1 (fun n => gauged.2.1 e (σ (r n))) ?_).1
    intro n k
    apply Filter.Eventually.of_forall
    intro z
    rw [hR, hR]; rfl
  refine ⟨interior (K e), fun n => H (r₁ n), isOpen_interior, hxe,
    (the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition
      3 x (hB (hsmall hx))).1 H hstrong r₁ (.inr hr₁.tendsto_atTop), ?_, ?_⟩
  · intro z hz m hm n hn
    have hzK : z ∈ K e := interior_subset hz
    have hval (l) : H l z = (L e).rep l ⟨z,hzK⟩ := dite_eq_left hzK
    change ‖H (r₁ m) z * star (H (r₁ n) z) - 1‖ ≤ ε
    rw [hval, hval]
    exact (hN (r₁ m) (hm.trans (hr₁.id_le m)) (r₁ n) (hn.trans (hr₁.id_le n))
      e he ⟨z,hzK⟩ hz).1.le
  intro m _ n _
  have hprod := hProducts e (r₁ m) (r₁ n)
  have hw := ae_restrict_of_ae_restrict_of_subset
    (show interior (K e) ⊆ K e from interior_subset) hprod.2.2.2.2.2
  filter_upwards [hw, ae_restrict_mem isOpen_interior.measurableSet] with z hwz hz
  intro g hg
  have hzK : z ∈ K e := interior_subset hz
  have hzO := hKO e hzK
  have hzF := (hsrc (subset_closure hzO)).2
  have hzB := hdst (Set.mem_image_of_mem (F e) (subset_closure hzO))
  have hT := hTransport e
  have hmul := hT.2.2 z hzO
  have hg' := hg (F e z) hzB ((hOriented e).2.2 z hzF).symm
    (τ e z) (T₁ e z) (Ψ e z) (hObs e z hzO) (hT.2.1 z) hmul.1 hmul.2
  have hval (l) : H l z = (L e).rep l ⟨z,hzK⟩ := dite_eq_left hzK
  change H (r₁ m) z * star (H (r₁ n) z) = _
  rw [hval, hval, hg']
  exact (hwz hzK).1.trans (hprod.1 z hzO)

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCountableEdgeChoiceHasAllPhysicalThirdOrderAndStrongFourthOrderComparisons
