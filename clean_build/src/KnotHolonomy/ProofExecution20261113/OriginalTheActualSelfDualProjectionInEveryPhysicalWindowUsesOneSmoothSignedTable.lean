import KnotHolonomy.ProofExecution20261113.OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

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
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxRecDepth 49000
set_option maxHeartbeats 131000000
set_option synthInstance.maxSize 4096
open OriginalOneActualOrientationReadsThePhysicalProjectionEverywhereOnBothKindsOfWindows
open OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames
open private physical_hodge_coeff_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
set_option maxHeartbeats 672000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 4800000
set_option synthInstance.maxSize 6900
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualProjectionInEveryPhysicalWindowUsesOneSmoothSignedTable

universe u

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open ASDGeometry (pairFirst pairSecond)

private theorem swap_slots {X : Type*} {W : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (T : X [⋀^Fin 2]→L[ℝ] W) (x y : X) : T ![y,x] = -T ![x,y] := by
  have h : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ T.toAlternatingMap.map_swap ![x,y] (by decide : (0 : Fin 2) ≠ 1)

private theorem signed_slot (k l : Fin 4) :
    ∃ (p : Fin 6) (c : ℝ), ∀ f : Fin 4 → Fin 4 → V, (∀ i j, f i j = -f j i) →
      f k l = c • nativePairRead f p := by
  have h : k = l ∨ (∃ p, pairFirst p = k ∧ pairSecond p = l) ∨
      (∃ p, pairFirst p = l ∧ pairSecond p = k) := by
    fin_cases k <;> fin_cases l <;> decide
  rcases h with hkl | ⟨p,rfl,rfl⟩ | ⟨p,rfl,rfl⟩
  · subst l
    refine ⟨0, 0, ?_⟩
    intro f hf
    rw [zero_smul]
    have h2 : (2 : ℝ) • f k k = 0 := by
      rw [two_smul]
      nth_rw 1 [hf k k]
      simp
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · exact ⟨p, 1, fun f _ => (one_smul ℝ _).symm⟩
  · refine ⟨p, -1, ?_⟩
    intro f hf
    rw [neg_one_smul]
    exact hf _ _

private theorem identity_slots (f : Fin 4 → Fin 4 → V) :
    (fun k l : Fin 4 => ∑ a : Fin 4, ∑ b : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) a k *
      (1 : Matrix (Fin 4) (Fin 4) ℝ) b l) • f a b) = f := by
  funext k l
  simp [Matrix.one_apply, mul_ite, ite_smul]

private theorem expand_projection (g : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (f : PairValues) (p : Fin 6) :
    ε • positiveProjectedPair g f p + ((1 - ε) / 2) • f p =
      ∑ j : Fin 6, ((if j = p then (1 / 2 : ℝ) else 0) +
        (ε / 2) * _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g p j) • f j := by
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul, ← Finset.smul_sum]
  unfold positiveProjectedPair
  simp only [smul_add, smul_smul]
  rw [add_right_comm, ← add_smul]
  rw [show ε * (1 / 2 : ℝ) + (1 - ε) / 2 = 1 / 2 by ring,
      show ε * (1 / 2 : ℝ) = ε / 2 by ring]

theorem the_same_six_smooth_coefficients_read_every_actual_projected_gauged_pair_even_at_the_axis :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let dom := Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      (fun s => atCover S s) i
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    ∀ (X : Set (Model 4)) (α : Model 4 → Model 4),
      ContDiffOn ℝ ∞ α X → MapsTo α X (Metric.ball ctr R) →
      ∀ k l : Fin 4, ∃ b : Fin 6 → Model 4 → ℝ,
        (∀ j, ContDiffOn ℝ ∞ (b j) X) ∧
        ∀ z ∈ X, ∀ (Y : ASDClosedGraph.TwoForm E) (u : SU2),
          actualAd u (read (ASDClosedGraph.selfDualPart E S.metricData.metric Y) (α z) k l) =
            ∑ j : Fin 6, b j z • actualAd u (nativePairRead (read Y (α z)) j) := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read hInput X α hα hmap k l
  have hdata : ContDiffOn ℝ ∞ g (Metric.ball ctr R) ∧
      (∀ z ∈ Metric.ball ctr R, (g z).PosDef) ∧
      (∀ z ∈ Metric.ball ctr R, z ∉ dom → ∀ Y j t, read Y z j t = 0) ∧
      (∀ z ∈ dom, ∀ Y j t, read Y z j t = -read Y z t j) := by
    cases i with
    | inl a =>
      obtain ⟨r, sign, gram, ref, u, du, Fref, hr, hU, _, _, hp, hs, _, _, _, _,
        hRadius, _, hg, _, _⟩ := hInput
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hg, hRadius]
        apply contDiffOn_pi.mpr
        intro j
        apply contDiffOn_pi.mpr
        intro t
        exact (hs j t).mono (fun z hz => (hU (Metric.ball_subset_closedBall hz)).1)
      · rw [hg]
        exact fun z _ => hp z
      · intro z hz hn
        rw [hRadius] at hz
        exact (hn (hU (Metric.ball_subset_closedBall hz))).elim
      · intro z hz Y j t
        dsimp only [read, Sum.elim]
        rw [swap_slots (Y _) (chartFrame a z t) (chartFrame a z j), map_neg]
    | inr s =>
      obtain ⟨r, hr, _, _, hU, sign, rows, derivatives, _, _, hRadius, _, hg, _, _⟩ := hInput
      let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hg]
        apply contDiffOn_pi.mpr
        intro j
        apply contDiffOn_pi.mpr
        intro t
        let e := S4StereographicMetric.basis
        have he : (fun z => CovariantSobolev.metricGram gC z j t) = (fun z => gC.tensor z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e j))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e t))) := by
          funext z
          exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j t)
            (cover_gram_is_metric_gram gC z)).symm
        change ContDiffOn ℝ ∞ (fun z => CovariantSobolev.metricGram gC z j t) _
        rw [he]
        exact (original_cover_metric_pairing_smooth gC (e j) (e t)).contDiffOn
      · rw [hg]
        exact fun z _ => CFCMetricReadout.metricGram_posDef gC z
      · intro z _ hn Y j t
        have hn' : z ∉ atCover S s := hn
        dsimp only [read, Sum.elim]
        rw [dite_eq_right hn']
      · intro z hz Y j t
        have hz' : z ∈ atCover S s := hz
        dsimp only [read, Sum.elim]
        rw [dite_eq_left hz', dite_eq_left hz']
        dsimp only [actualOrdered]
        rw [swap_slots (Y _) _ _, map_neg]
  obtain ⟨hs,hp,hzero,hswap⟩ := hdata
  have hP : (fun a j : Fin 4 =>
      ((ContinuousLinearEquiv.refl ℝ (Model 4)) (S4StereographicMetric.basis j)).ofLp a) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    funext a j
    simp [S4StereographicMetric.basis, PiLp.single_apply, Matrix.one_apply]
  obtain ⟨ε, _, hproj⟩ :=
    on_the_original_physical_window_the_true_self_dual_part_is_the_same_signed_projection_in_the_given_frame
      S x F hG i R σ₀ g A D (ContinuousLinearEquiv.refl ℝ (Model 4)) hInput
      (by rw [hP, Matrix.det_one]; exact one_ne_zero)
  obtain ⟨p,c,hslot⟩ := signed_slot k l
  refine ⟨fun j z => c * ((if j = p then (1 / 2 : ℝ) else 0) +
      (ε / 2) * _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g (α z)) p j), ?_, ?_⟩
  · intro j
    exact contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul
      ((physical_hodge_coeff_smooth hs hp p j).comp hα hmap)))
  intro z hz Y u
  have hb := hmap hz
  let B := ASDClosedGraph.selfDualPart E S.metricData.metric Y
  by_cases hd : α z ∈ dom
  · have H := hproj Y (α z) (Metric.ball_subset_closedBall hb) hd p
    have hEntry (a j : Fin 4) :
        ((ContinuousLinearEquiv.refl ℝ (Model 4)) (S4StereographicMetric.basis j)).ofLp a =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) a j := congrFun (congrFun hP a) j
    simp only [hP, hEntry, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at H
    rw [identity_slots (read Y (α z)), identity_slots (read B (α z))] at H
    rw [expand_projection] at H
    rw [hslot (read B (α z)) (hswap _ hd B), ← H, Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, mul_smul]
  · simp only [nativePairRead, hzero _ hb hd, map_zero, smul_zero, Finset.sum_const_zero]

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualProjectionInEveryPhysicalWindowUsesOneSmoothSignedTable
