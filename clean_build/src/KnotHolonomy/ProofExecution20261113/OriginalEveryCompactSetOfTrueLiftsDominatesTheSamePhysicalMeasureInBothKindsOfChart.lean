import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart

universe u

private theorem positive_flat_ac {W : Set (Model 4)} {ρ : Model 4 → ℝ}
    (ho : IsOpen W) (hc : ContinuousOn ρ W) (hp : ∀ z ∈ W, 0 < ρ z) :
    (volume : Measure (Model 4)).restrict W ≪
      (volume.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
  have hd : AEMeasurable ρ (volume.restrict W) :=
    hc.aemeasurable ho.measurableSet
  apply withDensity_absolutelyContinuous' hd.ennreal_ofReal
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact (ENNReal.ofReal_pos.mpr (hp z hz)).ne'

private theorem compare_patch {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {W K : Set (Model 4)} {A B : Set P} {q : Model 4 → P} {ρ : Model 4 → ℝ}
    (ho : IsOpen W) (hc : ContinuousOn ρ W) (hp : ∀ z ∈ W, 0 < ρ z)
    (hq : AEMeasurable q (volume.restrict W))
    (hmap : Measure.map q ((volume.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))) =
      μ.restrict B)
    (hk : IsCompact K) (hkw : K ⊆ W) (ha : MeasurableSet A) (hab : A ⊆ B)
    (hl : ∀ᵐ z ∂(volume.restrict W), q z ∈ A → z ∈ K) :
    let h := (volume.restrict W).restrict K
    AEMeasurable q h ∧ Measure.map q h ≪ μ ∧
      ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.restrict A ≤ c • Measure.map q h := by
  let m := (volume : Measure (Model 4)).restrict W
  let σ := m.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hs : σ ≪ m := withDensity_absolutelyContinuous _ _
  have hqs : AEMeasurable q σ := hq.mono_ac hs
  have hqk : AEMeasurable q (m.restrict K) := hq.restrict
  have hac : m.restrict K ≪ σ :=
    Measure.absolutelyContinuous_restrict.trans (positive_flat_ac ho hc hp)
  have hpush : Measure.map q σ = μ.restrict B := hmap
  refine ⟨hqk, ?_, ?_⟩
  · have ht := hac.map_of_aemeasurable hqs
    rw [hpush] at ht
    exact ht.trans Measure.absolutelyContinuous_restrict
  obtain ⟨r, hr⟩ := hk.bddAbove_image (hc.mono hkw)
  have hkm := hk.measurableSet
  have hbound : σ.restrict K ≤ ENNReal.ofReal r • m.restrict K := by
    unfold σ
    rw [restrict_withDensity hkm, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hkm] with z hz
    exact ENNReal.ofReal_le_ofReal (hr (mem_image_of_mem ρ hz))
  refine ⟨ENNReal.ofReal r, ENNReal.ofReal_ne_top, Measure.le_iff.mpr ?_⟩
  intro T hT
  have ht := hT.inter ha
  have he : μ (T ∩ A) = σ (q ⁻¹' (T ∩ A)) := by
    rw [← Measure.map_apply_of_aemeasurable hqs ht, hpush, Measure.restrict_apply ht,
      inter_eq_left.mpr (inter_subset_right.trans hab)]
  rw [Measure.restrict_apply hT, he, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable hqk hT]
  calc
    _ ≤ σ.restrict K (q ⁻¹' T) := by
      rw [Measure.restrict_apply₀' hkm.nullMeasurableSet]
      apply measure_mono_ae
      filter_upwards [hs.ae_le hl] with z hz
      exact fun h => ⟨h.1, hz h.2⟩
    _ ≤ (ENNReal.ofReal r • m.restrict K) (q ⁻¹' T) := Measure.le_iff'.mp hbound _
    _ = _ := Measure.smul_apply _ _ _

theorem the_actual_ordinary_and_full_axis_volume_laws_bound_each_base_patch_by_the_flat_measure_of_all_its_lifts :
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
    (∀ (a : P) (W K : Set V) (A : Set P),
      let χ := extChartAt (𝓡 4) a
      let θ := fun z => χ a + z
      let q := fun z => χ.symm (θ z)
      IsOpen W → (∀ z ∈ W, θ z ∈ χ.target) → IsCompact K → K ⊆ W →
      MeasurableSet A → A ⊆ q '' W → (∀ z ∈ W, q z ∈ A → z ∈ K) →
      Compare W K A q) ∧
    ∀ (s : Completion.Surface disk) (b : V) (R : ℝ),
      let C := (S.atlas.charts s).chart
      let W := Metric.ball b R
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let proj := ASDGeometry.uniformizingMap G ν C
      ASDGeometry.normalProjection b = 0 → 0 < R →
      Metric.closedBall b R ⊆ ASDGeometry.uniformizingSource G ν C →
      ∃ q : V → P, Measurable q ∧
        (∀ᵐ z ∂m W, ∃ h : z ∈ D, q z = ASDAdjoint.coverPoint ν C ⟨z,h⟩) ∧
        ∀ (K : Set V) (A : Set P), IsCompact K → K ⊆ W → MeasurableSet A →
          (∀ p ∈ A, p.val ∈ proj '' W) →
          (∀ z ∈ W, ∀ p ∈ A, proj z = p.val → z ∈ K) →
          Compare W K A q := by
  intro Knot disk ν omega S hg G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  intro P
  let : MeasurableSpace P := borel _
  let : BorelSpace P := ⟨rfl⟩
  intro V m Compare
  constructor
  · intro a W K A χ θ q ho ht hk hkw ha him hl
    have hθ : Continuous θ := continuous_const.add continuous_id
    have hqc : ContinuousOn q W :=
      (continuousOn_extChartAt_symm a).comp hθ.continuousOn (fun _ hz => ht _ hz)
    have hqm : AEMeasurable q (m W) := hqc.aemeasurable ho.measurableSet
    obtain ⟨_, hc, hp, hm⟩ :=
      same_original_metric_volume_supplies_its_actual_affine_physical_measure
        G S.metricData.metric S.measure hg.volume a (ContinuousLinearEquiv.refl ℝ (Model 4))
          W ho ht
    refine compare_patch S.measure ho hc.continuousOn hp hqm hm hk hkw ha ?_ ?_
    · intro p h
      obtain ⟨z, hz, rfl⟩ := him h
      exact ⟨χ.map_target (ht z hz), z, hz, (χ.right_inv (ht z hz)).symm⟩
    · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
      exact hl z hz
  · intro s b R C W D proj hb hR hu
    obtain ⟨_, hc, hp, _, q, hq, hm, he⟩ :=
      the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
        S hg s b R hb hR hu
    have ho : IsOpen W := Metric.isOpen_ball
    have hflat : ∀ᵐ z ∂m W, ∃ h : z ∈ D, q z = ASDAdjoint.coverPoint ν C ⟨z,h⟩ := by
      have he' := (positive_flat_ac ho hc.continuous.continuousOn (fun z _ => hp z)).ae_le he
      filter_upwards [he'] with z hz
      obtain ⟨h, _, heq⟩ := hz
      exact ⟨h, heq⟩
    refine ⟨q, hq, hflat, ?_⟩
    intro K A hk hkw ha him hl
    refine compare_patch S.measure ho hc.continuous.continuousOn (fun z _ => hp z)
      hq.aemeasurable hm hk hkw ha ?_ ?_
    · have hr := (the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
        S hg s b hb).1
      intro p h
      obtain ⟨z, hz, heq⟩ := him p h
      have hsrc : ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.source :=
        hu (Metric.ball_subset_closedBall hz)
      change p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) b < R
      rw [← heq]
      change C.chart (ASDGeometry.normalUniformizingCoordinates ν z) ∈ C.chart.target ∧
        dist (C.chart.symm (C.chart (ASDGeometry.normalUniformizingCoordinates ν z))) b < R
      rw [C.chart.left_inv hsrc, hr z]
      exact ⟨C.chart.map_source hsrc, Metric.mem_ball.mp hz⟩
    · filter_upwards [hflat, ae_restrict_mem ho.measurableSet] with z heq hz
      intro h
      apply hl z hz (q z) h
      obtain ⟨hd, hez⟩ := heq
      exact congrArg (fun p : P => p.val) hez.symm

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart
