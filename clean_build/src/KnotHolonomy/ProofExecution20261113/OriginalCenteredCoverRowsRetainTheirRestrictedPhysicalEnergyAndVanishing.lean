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

namespace KnotHolonomy.ProofExecution20261113.OriginalCenteredCoverRowsRetainTheirRestrictedPhysicalEnergyAndVanishing

universe u

private theorem physical_window_geometry :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let W : Set (ASDGeometry.Complement G) :=
        {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
      IsOpen W ∧
      ∀ p ∈ W, p.val ∈ C.chart.chart '' Metric.ball c R := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro s R C c W
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  have hi : Continuous inc := continuous_subtype_val
  have hopen : IsOpen (C.chart.chart.target ∩ C.chart.chart.symm ⁻¹' Metric.ball c R) :=
    C.chart.chart.isOpen_inter_preimage_symm Metric.isOpen_ball
  refine ⟨hopen.preimage hi, ?_⟩
  intro p hp
  exact ⟨C.chart.chart.symm p.val, Metric.mem_ball.mpr hp.2, C.chart.chart.right_inv hp.1⟩

private theorem smaller_physical_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      0 < R → R < Real.pi → Metric.closedBall c R ⊆ U →
      ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω → Completion.surfaceMap disk s ∈ Ω →
        ∃ r : ℝ, 0 < r ∧ r < R ∧ r < Real.pi ∧ Metric.closedBall c r ⊆ U ∧
          C.chart.chart '' Metric.closedBall c r ⊆ Ω ∧
          {p : ASDGeometry.Complement G | p.val ∈ C.chart.chart.target ∧
            dist (C.chart.chart.symm p.val) c < r} ⊆ {p | p.val ∈ Ω} := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro s R C c U hR hπ hU Ω hΩ hs
  have ht : Completion.surfaceMap disk s ∈ C.chart.chart.target := S.atlas.covers_surface s
  have hc : c ∈ C.chart.chart.source := C.chart.chart.map_target ht
  have hval : C.chart.chart c = Completion.surfaceMap disk s := C.chart.chart.right_inv ht
  have hcenter : C.chart.chart c ∈ Ω := by
    rw [hval]
    exact hs
  have hmem : c ∈ C.chart.chart.source ∩ C.chart.chart ⁻¹' Ω := ⟨hc,hcenter⟩
  obtain ⟨b,hb,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((C.chart.chart.isOpen_inter_preimage hΩ).mem_nhds hmem)
  let r := min b (R / 2)
  have hr : 0 < r := lt_min hb (half_pos hR)
  have hlt : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hsmall : Metric.closedBall c r ⊆ U :=
    (Metric.closedBall_subset_closedBall hlt.le).trans hU
  have himage : C.chart.chart '' Metric.closedBall c r ⊆ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hsub (Metric.closedBall_subset_closedBall (min_le_left b (R / 2)) hz)).2
  refine ⟨r,hr,hlt,hlt.trans hπ,hsmall,himage,?_⟩
  intro p hp
  have hball := (physical_window_geometry S s r).2 p hp
  exact himage (Set.image_mono Metric.ball_subset_closedBall hball)

private theorem pullback_self_dual_bound :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let _α := S.metricData.normalConnections s
      let _B := S.metricData.surfaceMetrics s
      let W : Set (ASDGeometry.Complement G) :=
        {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
      ASDGeometry.normalProjection c = 0 → 0 < R → Metric.closedBall c R ⊆ U →
      ∀ (K₀ : Set (Model 4)), K₀ ⊆ Metric.ball c R →
      ∀ (H : ASDClosedGraph.TwoForm E),
        (∀ᵐ q ∂S.measure, q ∈ W → readOriginalFullCurvature S H q = 0) →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀, ∃ hz : z ∈ U₀,
          ‖readOriginalFullCurvature S H (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ 0 := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG s R C c U U₀ α B W hc hR hU K₀ hKΩ H hself
  let Ω := Metric.ball c R
  let ρ := actualNormalizedCoverDensity ν B α
  let η := ((volume : Measure (Model 4)).restrict Ω).withDensity (fun z => ENNReal.ofReal (ρ z))
  obtain ⟨_,hρ,hpos,hW,q,hq,hmap,hagree⟩ :=
    the_same_original_centered_cover_ball_has_its_actual_full_physical_packet S hG s c R hc hR hU
  have hm : ∀ᵐ y ∂Measure.map q η, ‖readOriginalFullCurvature S H y‖ ≤ 0 := by
    rw [hmap]
    have hzero : ∀ᵐ y ∂S.measure.restrict W, readOriginalFullCurvature S H y = 0 :=
      (ae_restrict_iff' hW).2 hself
    filter_upwards [hzero] with y hy
    simpa only [hy, norm_zero] using (le_refl (0 : ℝ))
  have hη : ∀ᵐ z ∂η, ∃ hz : z ∈ U₀,
      ‖readOriginalFullCurvature S H (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ 0 := by
    filter_upwards [hagree, ae_of_ae_map hq.aemeasurable hm] with z hz hbound
    obtain ⟨hz,_,heq⟩ := hz
    exact ⟨hz, heq ▸ hbound⟩
  unfold η at hη
  rw [ae_withDensity_iff hρ.continuous.measurable.ennreal_ofReal] at hη
  exact ae_mono (Measure.restrict_mono hKΩ le_rfl)
    (hη.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (hpos z)).ne')

theorem the_actual_centered_rows_retain_the_restricted_physical_energy_and_vanishing_on_the_same_window :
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
      let W : Set (ASDGeometry.Complement G) :=
        {p | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
      ASDGeometry.normalProjection c = 0 → 0 < ν → 0 < R → R < Real.pi →
      Metric.closedBall c R ⊆ U →
      ∀ (K₀ O : Set (Model 4)), IsCompact K₀ → K₀ ⊆ Metric.ball c R → IsOpen O → O ⊆ K₀ →
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm E) (f : Lp ActualReadVector 2 S.measure),
        sameNativeWeakCurvature S x F →
        ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
        (∀ᵐ q ∂S.measure, q ∈ W → readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric F) q = 0) →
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
          (∫ z in K₀, raw z) ≤ (ν : ℝ) * (∫ q in W, ‖f q‖ ^ 2 / 2 ∂S.measure) ∧
          (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀,
            ‖readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric F)
              (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ 0) ∧
          (IsOpen W ∧ (∀ p ∈ W, p.val ∈ C.chart.chart '' Metric.ball c R) ∧
            ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω → Completion.surfaceMap disk s ∈ Ω →
              ∃ r : ℝ, 0 < r ∧ r < R ∧ r < Real.pi ∧ Metric.closedBall c r ⊆ U ∧
                C.chart.chart '' Metric.closedBall c r ⊆ Ω ∧
                {p : ASDGeometry.Complement G | p.val ∈ C.chart.chart.target ∧
                  dist (C.chart.chart.symm p.val) c < r} ⊆ {p | p.val ∈ Ω}) ∧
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
  intro e hG s R C c U U₀ α B gC gram W hc hν hR hπ hU K₀ O hK hKΩ hO hOK x F f hx hf hself
  obtain ⟨a,da,Fref,BC,L,ha,hda,href,hid,hBC,hL,hr,hweak,hA,hD,hrow,hi,hlocal,_hfull,hdeck⟩ :=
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
  obtain ⟨hopen,himage⟩ := physical_window_geometry S s R
  have hsmall := smaller_physical_window S s R hR hπ hU
  have hpull := pullback_self_dual_bound S hG s R hc hR hU K₀ hKΩ
    (ASDClosedGraph.selfDualPart E S.metricData.metric F) hself
  refine ⟨A,D,?_,hweak,hA,hD,hrow,hi,hlocal,hpull,⟨hopen,himage,hsmall⟩,hdeck⟩
  exact ⟨a,da,Fref,BC,L,ha,hda,href,hid,hBC,hL,hr,rfl,rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalCenteredCoverRowsRetainTheirRestrictedPhysicalEnergyAndVanishing
