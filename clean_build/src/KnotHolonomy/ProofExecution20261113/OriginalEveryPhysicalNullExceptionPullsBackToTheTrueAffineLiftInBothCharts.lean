import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1290000000
set_option maxRecDepth 157000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts

universe u

private theorem affine_ac (b : Model 4) (L : Model 4 ≃L[ℝ] Model 4) :
    Measure.map (fun z => b + L z) (volume : Measure (Model 4)) ≪ volume := by
  change Measure.map (actualAffineCoordinateEquiv b L) volume ≪ volume
  rw [same_affine_coordinate_pushes_volume_by_its_original_determinant]
  exact Measure.smul_absolutelyContinuous

private theorem pull_patch (f : Model 4 → Model 4) (W K O : Set (Model 4))
    (T : Model 4 → Prop) (hf : Continuous f)
    (hac : Measure.map f volume ≪ volume)
    (hw : IsOpen W) (hk : IsCompact K) (hkw : K ⊆ W)
    (ho : MapsTo f O K)
    (ht : ∀ᵐ v ∂(volume.restrict W).restrict K, T v) :
    ∀ᵐ z ∂volume.restrict O, T (f z) := by
  have h := (ae_restrict_iff' hw.measurableSet).mp
    ((ae_restrict_iff' hk.measurableSet).mp ht)
  have h' : ∀ᵐ z ∂volume, f z ∈ W → f z ∈ K → T (f z) :=
    ae_of_ae_map hf.measurable.aemeasurable (hac.ae_le h)
  apply ae_restrict_of_ae_restrict_of_subset (show O ⊆ f ⁻¹' K from ho)
  apply (ae_restrict_iff' (hk.measurableSet.preimage hf.measurable)).mpr
  filter_upwards [h'] with z hz
  exact fun hmem => hz (hkw hmem) hmem

theorem every_actual_physical_full_measure_property_holds_on_both_normalized_lifts_with_the_literal_full_cover_points :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let V := Model 4
    let m := fun W : Set V => (volume : Measure V).restrict W
    let B := Metric.closedBall (0 : V) 1
    ∀ (Q : P → Prop), (∀ᵐ p ∂S.measure, Q p) →
    (∀ (a : P) (R : ℝ) (L : V ≃L[ℝ] V) (O : Set V),
      let χ := extChartAt (𝓡 4) a
      let α := fun z => χ a + L z
      Metric.closedBall (χ a) R ⊆ χ.target → α '' B ⊆ Metric.ball (χ a) R → O ⊆ B →
      ∀ᵐ z ∂m O, Q (χ.symm (α z))) ∧
    ∀ (s : Completion.Surface disk) (b : V) (R : ℝ) (L : V ≃L[ℝ] V) (O : Set V),
      let C := (S.atlas.charts s).chart
      let α := fun z => b + L z
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      ASDGeometry.normalProjection b = 0 → 0 < R →
      Metric.closedBall b R ⊆ ASDGeometry.uniformizingSource G ν C →
      α '' B ⊆ Metric.ball b R → O ⊆ B →
      ∀ᵐ z ∂m O, ∃ h : α z ∈ D, Q (ASDAdjoint.coverPoint ν C ⟨α z,h⟩) := by
  intro Knot disk ν omega S hg G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  intro P
  let : MeasurableSpace P := borel _
  let : BorelSpace P := ⟨rfl⟩
  intro V m B Q hQ
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨hord, haxis⟩ :=
    the_actual_ordinary_and_full_axis_volume_laws_bound_each_base_patch_by_the_flat_measure_of_all_its_lifts S hg
  constructor
  · intro a R L O χ α ht hi ho
    let W := Metric.ball (0 : Model 4) R
    let K := L '' B
    have hk : IsCompact K := hB.image L.continuous
    have hkw : K ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      have hx : dist (χ a + L z) (χ a) < R := Metric.mem_ball.mp (hi ⟨z, hz, rfl⟩)
      change dist (L z) (0 : Model 4) < R
      rw [dist_zero_right]
      rw [dist_eq_norm, add_sub_cancel_left] at hx
      exact hx
    have hw : ∀ v ∈ W, χ a + v ∈ χ.target := by
      intro v hv
      apply ht
      apply Metric.ball_subset_closedBall
      apply Metric.mem_ball.mpr
      change dist v (0 : Model 4) < R at hv
      rw [dist_zero_right] at hv
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hv
    obtain ⟨hq, hac, _⟩ := hord a W K ∅ Metric.isOpen_ball hw hk hkw
      MeasurableSet.empty (empty_subset _) (fun _ _ h => False.elim h)
    have hl : Measure.map L (volume : Measure V) ≪ volume := by
      simpa only [zero_add] using affine_ac 0 L
    exact pull_patch L W K O (fun v => Q (χ.symm (χ a + v))) L.continuous hl
      Metric.isOpen_ball hk hkw (fun z hz => ⟨z, ho hz, rfl⟩)
      (ae_of_ae_map hq (hac.ae_le hQ))
  · intro s b R L O C α D hb hr hu hi ho
    let W := Metric.ball b R
    let K := α '' B
    have ha : Continuous α := continuous_const.add L.continuous
    have hk : IsCompact K := hB.image ha
    obtain ⟨q, _, he, hc⟩ := haxis s b R hb hr hu
    obtain ⟨hq, hac, _⟩ := hc K ∅ hk hi MeasurableSet.empty
      (fun _ h => False.elim h) (fun _ _ _ h => False.elim h)
    refine pull_patch α W K O
      (fun v => ∃ h : v ∈ D, Q (ASDAdjoint.coverPoint ν C ⟨v,h⟩))
      ha (affine_ac b L) Metric.isOpen_ball hk hi (fun z hz => ⟨z, ho hz, rfl⟩) ?_
    filter_upwards [ae_of_ae_map hq (hac.ae_le hQ), ae_restrict_of_ae (s := K) he] with v hv heq
    obtain ⟨hd, heq⟩ := heq
    exact ⟨hd, heq ▸ hv⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
