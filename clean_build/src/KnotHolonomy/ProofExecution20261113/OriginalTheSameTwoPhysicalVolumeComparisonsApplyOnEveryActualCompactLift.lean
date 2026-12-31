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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoPhysicalVolumeComparisonsApplyOnEveryActualCompactLift

universe u

theorem the_ordinary_and_branched_lifts_of_the_same_compact_base_set_supply_their_physical_comparison :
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
    let Compare := fun (W K : Set V) (A : Set P) (q : V → P) =>
      let h := (m W).restrict K
      AEMeasurable q h ∧ Measure.map q h ≪ S.measure ∧
        ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ S.measure.restrict A ≤ c • Measure.map q h
    let M := Completion.Ambient disk
    (∀ (a : P) (R : ℝ) (α : V ≃ₜ V) (Z : Set M),
      let χ := extChartAt (𝓡 4) a
      let proj := fun z => (χ.symm z).val
      let Y := (α ⁻¹' χ.target) ∩ (proj ∘ α) ⁻¹' Z
      let A := (Subtype.val : P → M) ⁻¹' Z
      let W := Metric.ball (0 : V) R
      let θ := fun z => χ a + z
      let q := fun z => χ.symm (θ z)
      let K := (fun z => α z - χ a) '' Y
      Metric.closedBall (χ a) R ⊆ χ.target →
      IsCompact Z → IsCompact Y → (proj ∘ α) '' Y = Z →
      α '' Y ⊆ Metric.ball (χ a) R →
      MeasurableSet A ∧ IsCompact K ∧ K ⊆ W ∧ Compare W K A q) ∧
    ∀ (s : Completion.Surface disk) (b : V) (R : ℝ) (α : V ≃ₜ V) (Z : Set M),
      let C := (S.atlas.charts s).chart
      let W := Metric.ball b R
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let U := ASDGeometry.uniformizingSource G ν C
      let proj := ASDGeometry.uniformizingMap G ν C
      let Y := (α ⁻¹' U) ∩ (proj ∘ α) ⁻¹' Z
      let A := (Subtype.val : P → M) ⁻¹' Z
      let K := α '' Y
      ASDGeometry.normalProjection b = 0 → 0 < R →
      Metric.closedBall b R ⊆ U →
      IsCompact Z → IsCompact Y → (proj ∘ α) '' Y = Z → K ⊆ W →
      MeasurableSet A ∧ IsCompact K ∧
        ∃ q : V → P, Measurable q ∧
          (∀ᵐ z ∂m W, ∃ h : z ∈ D, q z = ASDAdjoint.coverPoint ν C ⟨z,h⟩) ∧
          Compare W K A q := by
  intro Knot disk ν omega S hg G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  intro P
  let : MeasurableSpace P := borel _
  let : BorelSpace P := ⟨rfl⟩
  intro V m Compare M
  have hbase (Z : Set M) (hz : IsCompact Z) :
      @MeasurableSet P (borel P) ((Subtype.val : P → M) ⁻¹' Z) := by
    have hclosed : @IsClosed P _ ((Subtype.val : P → M) ⁻¹' Z) :=
      hz.isClosed.preimage continuous_subtype_val
    exact IsClosed.measurableSet (α := P) hclosed
  have hamb (Z : Set (Completion.Ambient disk)) (hz : IsCompact Z) : MeasurableSet Z := by
    apply measurableSet_quotient.mpr
    apply measurableSet_sum_iff.mpr
    exact ⟨(hz.isClosed.preimage (Completion.core_continuous (Completion.AmbientBoundary disk))).measurableSet,
      (hz.isClosed.preimage (Completion.endMap_continuous (Completion.AmbientBoundary disk))).measurableSet⟩
  obtain ⟨hOrd, hAxis⟩ :=
    the_actual_ordinary_and_full_axis_volume_laws_bound_each_base_patch_by_the_flat_measure_of_all_its_lifts
      S hg
  constructor
  · intro a R α Z χ proj Y A W θ q K ht hz hy him hsub
    have ha : @MeasurableSet P (borel P) A := hbase Z hz
    have hk : IsCompact K := hy.image (α.continuous.sub continuous_const)
    have hkw : K ⊆ W := by
      rintro _ ⟨x, hx, rfl⟩
      have h := Metric.mem_ball.mp (hsub (mem_image_of_mem α hx))
      exact Metric.mem_ball.mpr (by
        change dist (α x - χ a) 0 < R
        rw [dist_zero_right, ← dist_eq_norm]
        exact h)
    have hθ (z : V) (hw : z ∈ W) : θ z ∈ χ.target := by
      apply ht
      apply Metric.ball_subset_closedBall
      apply Metric.mem_ball.mpr
      change dist (χ a + z) (χ a) < R
      rw [dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
      exact Metric.mem_ball.mp hw
    refine ⟨measurable_subtype_coe (hamb Z hz), hk, hkw, hOrd a W K A Metric.isOpen_ball hθ hk hkw ha ?_ ?_⟩
    · intro p hp
      have hp' : p.val ∈ (proj ∘ α) '' Y := by rw [him]; exact hp
      obtain ⟨x, hx, he⟩ := hp'
      refine ⟨α x - χ a, hkw ⟨x, hx, rfl⟩, Subtype.ext ?_⟩
      change (χ.symm (χ a + (α x - χ a))).val = p.val
      rw [add_sub_cancel]
      exact he
    · intro z hw hp
      have hy' : α.symm (θ z) ∈ Y := by
        change α (α.symm (θ z)) ∈ χ.target ∧ proj (α (α.symm (θ z))) ∈ Z
        rw [α.apply_symm_apply]
        exact ⟨hθ z hw, hp⟩
      refine ⟨α.symm (θ z), hy', ?_⟩
      change α (α.symm (θ z)) - χ a = z
      rw [α.apply_symm_apply]
      exact add_sub_cancel_left (χ a) z
  · intro s b R α Z C W D U proj Y A K hb hR hu hz hy him hkw
    have ha : @MeasurableSet P (borel P) A := hbase Z hz
    have hk : IsCompact K := hy.image α.continuous
    obtain ⟨q, hq, he, hc⟩ := hAxis s b R hb hR hu
    refine ⟨measurable_subtype_coe (hamb Z hz), hk, q, hq, he, hc K A hk hkw ha ?_ ?_⟩
    · intro p hp
      have hp' : p.val ∈ (proj ∘ α) '' Y := by rw [him]; exact hp
      obtain ⟨x, hx, heq⟩ := hp'
      exact ⟨α x, hkw (mem_image_of_mem α hx), heq⟩
    · intro z hw p hp heq
      refine ⟨α.symm z, ?_, α.apply_symm_apply z⟩
      change α (α.symm z) ∈ U ∧ proj (α (α.symm z)) ∈ Z
      change proj z = p.val at heq
      rw [α.apply_symm_apply, heq]
      exact ⟨hu (Metric.ball_subset_closedBall hw), hp⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoPhysicalVolumeComparisonsApplyOnEveryActualCompactLift
