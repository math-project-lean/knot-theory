import KnotHolonomy.ProofExecution20261113.OriginalCenteredCoverGramIntertwinesItsActualDeckRotations
import KnotHolonomy.ProofExecution20261113.OriginalCompletedCoverRowsKeepTheirActualReferenceAndDeckSymmetry
import KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 22000000
open KnotHolonomy.ProofExecution20261113.OriginalCenteredCoverGramIntertwinesItsActualDeckRotations
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCoverRowsKeepTheirActualReferenceAndDeckSymmetry
open KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows

namespace KnotHolonomy.ProofExecution20261113.OriginalCenteredPhysicalRowsRetainOneMetricAndEveryDeckBoundOfTheirSequence

universe u

private theorem single_configuration_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
      let gram := CovariantSobolev.metricGram gC
      ASDGeometry.normalProjection c = 0 → 0 < ν → 0 < R → R < Real.pi →
      Metric.closedBall c R ⊆ U →
      ∀ (K₀ O : Set (Model 4)), IsCompact K₀ → K₀ ⊆ Metric.ball c R → IsOpen O → O ⊆ K₀ →
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm E) (f : Lp ActualReadVector 2 S.measure),
        sameNativeWeakCurvature S x F →
        ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
        ∃ (A : Fin 4 → Model 4 → V) (D : Fin 4 → Fin 4 → Model 4 → V),
          let μ₀ := (volume : Measure (Model 4)).restrict K₀
          let raw := nativeObservedEnergyDensity gram A D
          (
            ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
              (Fref : ASDClosedGraph.TwoForm E)
              (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
              (L : (V →L[ℝ] V) →L[ℝ] V),
              let Γ := originalCoverChristoffelLinear gC
              let r := fun i z => L (BC z (e i))
              let h := originalActualOffAxisCoverTensor E J C 1 a
              let k := originalActualOffAxisCoverTensor E J C 2 da
              let Ar : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
              let Dr : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
                fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                  ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
              ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
                S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a ∧
              CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a da ∧
              ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
              ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref F ∧
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
              Function.LeftInverse L originalModelCommutatorBilinear ∧
              (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
              A = Ar ∧ D = Dr) ∧
          OriginalNativeAffineWeakRows K₀ O A D ∧
          (∀ i, MemLp (A i) 4 μ₀) ∧
          (∀ i j, MemLp (D i j) 2 μ₀) ∧
          (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
            curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
              actualOrdered S s F ⟨z,hz⟩ i j) ∧
          IntegrableOn raw K₀ (volume : Measure (Model 4)) ∧
          (∫ z in K₀, raw z) ≤ (ν : ℝ) * (‖f‖ ^ 2 / 2) ∧
          ∀ m : ℤ, MapsTo (integerDeck ν m) O (Metric.ball c R) → ∀ i : Fin 4,
            A i =ᵐ[(volume : Measure (Model 4)).restrict O] fun z =>
              ∑ j, integerRotationEntry ν m j i • actualAd (integerLift ν C.ell m)⁻¹ (A j (integerDeck ν m z)) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro e hG s R C c U U₀ α B gC gram hc hν hR hπ hU K₀ O hK hKΩ hO hOK
  intro x F f hx hf
  obtain ⟨a,da,Fref,BC,L,ha,hda,href,hid,hBC,hL,hr,hweak,hA,hD,hrow,hi,_,hfull,hdeck⟩ :=
    the_same_completed_cover_rows_retain_their_physical_representatives_energy_and_integer_deck_symmetry
      S hG s R hc hν hR hπ hU K₀ O hK hKΩ hO hOK x F f hx hf
  let Γ := originalCoverChristoffelLinear gC
  let r := fun (i : Fin 4) (z : Model 4) => L (BC z (e i))
  let h := originalActualOffAxisCoverTensor E J C 1 a
  let k := originalActualOffAxisCoverTensor E J C 2 da
  let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
  let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
    fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
      ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
  refine ⟨A,D,?_,hweak,hA,hD,hrow,hi,hfull,hdeck⟩
  exact ⟨a,da,Fref,BC,L,ha,hda,href,hid,hBC,hL,hr,rfl,rfl⟩

private theorem centered_maps_and_gram
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (c : Model 4) (R : ℝ) (O : Set (Model 4))
    (hc : ASDGeometry.normalProjection c = 0)
    (hU : Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
    (hO : O ⊆ Metric.ball c R) (m : ℤ) :
    let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
    let gram := CovariantSobolev.metricGram gC
    let r := fun z => c + integerDeck ν m (z - c)
    MapsTo (integerDeck ν m) O (Metric.ball c R) ∧
      r = integerDeck ν m ∧
      ∀ z ∈ O, ∀ i j : Fin 4,
        gram (r z) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν m i p * gram z p q * integerRotationEntry ν m j q := by
  intro gC gram r
  obtain ⟨_,heq,hball,_,hg⟩ :=
    the_actual_centered_deck_preserves_balls_and_conjugates_the_original_cover_gram_through_the_axis
      S hG s c hc m
  refine ⟨?_,funext heq,?_⟩
  · intro z hz
    rw [← heq z]
    exact (hball R z).mpr (hO hz)
  · intro z hz
    exact (hg z (hU (Metric.ball_subset_closedBall (hO hz)))).2

private theorem pullback_self_dual_bound :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      ASDGeometry.normalProjection c = 0 → 0 < R → Metric.closedBall c R ⊆ U →
      ∀ (K₀ : Set (Model 4)), K₀ ⊆ Metric.ball c R →
      ∀ (H : ASDClosedGraph.TwoForm E) (M : ℝ),
        (∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S H q‖ ≤ M) →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀, ∃ hz : z ∈ U₀,
          ‖readOriginalFullCurvature S H (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ M := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG s R C c U U₀ α B hc hR hU K₀ hKΩ H M hself
  let Ω := Metric.ball c R
  let ρ := actualNormalizedCoverDensity ν B α
  let η := ((volume : Measure (Model 4)).restrict Ω).withDensity (fun z => ENNReal.ofReal (ρ z))
  obtain ⟨_,hρ,hpos,_,q,hq,hmap,hagree⟩ :=
    the_same_original_centered_cover_ball_has_its_actual_full_physical_packet S hG s c R hc hR hU
  have hm : ∀ᵐ y ∂Measure.map q η, ‖readOriginalFullCurvature S H y‖ ≤ M := by
    rw [hmap]
    exact ae_restrict_of_ae hself
  have hη : ∀ᵐ z ∂η, ∃ hz : z ∈ U₀,
      ‖readOriginalFullCurvature S H (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ M := by
    filter_upwards [hagree, ae_of_ae_map hq.aemeasurable hm] with z hz hbound
    obtain ⟨hz,_,heq⟩ := hz
    exact ⟨hz, heq ▸ hbound⟩
  unfold η at hη
  rw [ae_withDensity_iff hρ.continuous.measurable.ennreal_ofReal] at hη
  exact ae_mono (Measure.restrict_mono hKΩ le_rfl)
    (hη.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (hpos z)).ne')

theorem the_actual_centered_cover_supplies_its_deck_invariant_sequence_with_all_original_representatives_and_projection_bounds :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
      let gram := CovariantSobolev.metricGram gC
      ASDGeometry.normalProjection c = 0 → 0 < ν → 0 < R → R < Real.pi →
      Metric.closedBall c R ⊆ U →
      ∀ (K₀ O : Set (Model 4)), IsCompact K₀ → K₀ ⊆ Metric.ball c R → IsOpen O → O ⊆ K₀ →
      c ∈ O →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        ∃ (sgn₀ : ℝ) (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          let μ₀ := (volume : Measure (Model 4)).restrict K₀
          let raw := fun n => nativeObservedEnergyDensity gram (A n) (D n)
          let hctr := fun (m : ℤ) (z : Model 4) => c + integerDeck ν m (z - c)
          (sgn₀ = 1 ∨ sgn₀ = -1) ∧ Measurable gram ∧
          (∀ i j : Fin 4, ContDiff ℝ ∞ (fun z => gram z i j)) ∧ (∀ z, (gram z).PosDef) ∧
          (∀ n : ℕ,
            ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
              (Fref : ASDClosedGraph.TwoForm E)
              (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
              (L : (V →L[ℝ] V) →L[ℝ] V),
              let Γ := originalCoverChristoffelLinear gC
              let r := fun i z => L (BC z (e i))
              let h := originalActualOffAxisCoverTensor E J C 1 a
              let k := originalActualOffAxisCoverTensor E J C 2 da
              let Ar : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
              let Dr : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
                fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                  ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
              ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
                S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a ∧
              CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a da ∧
              ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
              ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref (F n) ∧
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
              Function.LeftInverse L originalModelCommutatorBilinear ∧
              (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
              A n = Ar ∧ D n = Dr) ∧
          (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (D n)) ∧
          (∀ n i, MemLp (A n i) 4 μ₀) ∧
          (∀ n i j, MemLp (D n i j) 2 μ₀) ∧
          (∀ n, ∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
            curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
              actualOrdered S s (F n) ⟨z,hz⟩ i j) ∧
          (∀ (m : ℤ) z, z ∈ O → hctr m z ∈ O → ∀ i j : Fin 4,
            gram (hctr m z) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν m i p * gram z p q * integerRotationEntry ν m j q) ∧
          (∀ n (m : ℤ) i, A n i =ᵐ[(volume : Measure (Model 4)).restrict O] fun z =>
            ∑ j, integerRotationEntry ν m j i • actualAd (integerLift ν C.ell m)⁻¹ (A n j (hctr m z))) ∧
          (∀ n, IntegrableOn (raw n) K₀ (volume : Measure (Model 4))) ∧
          (∀ n, (∫ z in K₀, raw n z) ≤ E₀) ∧
          (∀ L : (Model 4) ≃L[ℝ] (Model 4),
            let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
            let h := fun x : (Model 4) => Pᵀ * (gram (L x) * P)
            0 < sgn₀ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
            ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Model 4)).restrict K₀,
              let F := curvatureRow (fun i => A n i x) (fun i j => D n i j x)
              let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
              ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (gram x * P)) (nativePairRead FL) l‖ ≤ M) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro e hG s R C c U U₀ α B gC gram hc hν hR hπ hU K₀ O hK hKΩ hO hOK
  intro _hcO x F f M E₀ hM _hE _hsmall hx hf hmass hself
  choose A D rows using fun n =>
    single_configuration_rows S hG s R hc hν hR hπ hU K₀ O hK hKΩ hO hOK
      (x n) (F n) (f n) (hx n) (hf n)
  let μ₀ := (volume : Measure (Model 4)).restrict K₀
  let hctr := fun (m : ℤ) (z : Model 4) => c + integerDeck ν m (z - c)
  have rot := centered_maps_and_gram S hG s c R O hc hU (hOK.trans hKΩ)
  have hrow (n : ℕ) : ∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
      curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
        actualOrdered S s (F n) ⟨z,hz⟩ i j :=
    (rows n).2.2.2.2.1
  obtain ⟨σ,hσ,_,orient⟩ :=
    the_same_original_oriented_cover_reads_the_actual_self_dual_part_in_all_positive_coordinates
      S hG s c R hR hU
  obtain ⟨hgm,hgs,hgp,components⟩ :=
    the_original_physical_read_controls_all_cover_components_uniformly_on_compact_windows
      S hG s R hν hR hπ hU
  let H := fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n)
  have hpull (n : ℕ) : ∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀,
      ‖readOriginalFullCurvature S (H n) (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ M := by
    exact pullback_self_dual_bound S hG s R hc hR hU K₀ hKΩ (H n) M (hself n)
  refine ⟨σ,A,D,hσ,hgm,hgs,hgp,(fun n => (rows n).1),
    (fun n => (rows n).2.1), (fun n => (rows n).2.2.1),
    (fun n => (rows n).2.2.2.1), hrow, ?_, ?_,
    (fun n => (rows n).2.2.2.2.2.1), ?_, ?_⟩
  · intro m z hz _
    exact (rot m).2.2 z hz
  · intro n m i
    have heq : hctr m = integerDeck ν m := (rot m).2.1
    have hdeck := (rows n).2.2.2.2.2.2.2 m (rot m).1 i
    rw [← heq] at hdeck
    exact hdeck
  · intro n
    exact (rows n).2.2.2.2.2.2.1.trans (hmass n)
  intro L P h hdet _ _
  obtain ⟨B₀,hB₀,hcomp⟩ := components K₀ P hK
  refine ⟨16 * B₀ * M, by positivity, ?_⟩
  intro n
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hK.measurableSet, hrow n, hpull n] with z hz hpair hbound
  obtain ⟨hoff,hpair⟩ := hpair
  obtain ⟨_,hbound⟩ := hbound
  let w : ↥U₀ := ⟨z,hoff⟩
  have heq : curvatureRow (fun i => A n i z) (fun i j => D n i j z) =
      actualOrdered S s (F n) w := funext fun i => funext fun j => hpair i j
  intro row FL l
  unfold FL row
  rw [heq]
  exact (congrArg (fun v : ASDAdjoint.AdjointModel => ‖v‖) (orient L (F n) w hdet (hKΩ hz) l)).le.trans
    (hcomp (H n) w M hz hbound (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l))

end KnotHolonomy.ProofExecution20261113.OriginalCenteredPhysicalRowsRetainOneMetricAndEveryDeckBoundOfTheirSequence
