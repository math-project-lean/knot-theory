import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothBranchHasTheExactLocalFlatMeasureClassAndACompactVolumeComparison
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1290000000
set_option maxRecDepth 157000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart OriginalEverySmoothBranchHasTheExactLocalFlatMeasureClassAndACompactVolumeComparison

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryTrueOffAxisLiftGivesAnOpenPhysicalPatchAndBothNativeMeasureBounds

universe u

theorem the_same_centered_regular_chart_and_the_lifted_inverse_keep_the_full_local_measure_class :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let V := Model 4
    ∀ (O Q : Set V) (F G : V → V), IsOpen O → IsCompact Q → Q ⊆ O →
      ContDiffOn ℝ ∞ F O →
      (∀ z ∈ O, ContDiffAt ℝ ∞ G (F z) ∧ G (F z) = z ∧
        ∀ᶠ y in 𝓝 (F z), F (G y) = y) →
      ∀ (p : P) (projQ : V → P),
        let χ := extChartAt (𝓡 4) p
        (∀ z ∈ O, projQ z ∈ χ.source ∧ χ (projQ z) = χ p + F z) →
        let W := projQ '' interior Q
        let μQ := (volume : Measure V).restrict Q
        IsOpen W ∧ ContinuousOn projQ O ∧ InjOn projQ O ∧
          AEMeasurable projQ μQ ∧ Measure.map projQ μQ ≪ S.measure ∧
          ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ S.measure.restrict W ≤ c • Measure.map projQ μQ := by
  intro Knot disk ν omega S hg C
  let _ := C.ambientCharts
  let _ := C.ambientManifold
  let _ := C.ambientT2
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro V O Q F G ho hk hqo hf hg' p projQ χ hprojQ W μQ
  obtain ⟨hu, hv, hi, hm, hac, b, hb, hbound⟩ :=
    coordinate_change_and_its_local_inverse_control_the_same_flat_pushforward_on_any_compact_lift
      O Q F G ho hk hqo hf hg'
  let θ := fun y : V => χ p + y
  let q := fun y : V => χ.symm (θ y)
  have ht : ∀ y ∈ F '' O, θ y ∈ χ.target := by
    rintro _ ⟨z, hz, rfl⟩
    change χ p + F z ∈ χ.target
    rw [← (hprojQ z hz).2]
    exact χ.map_source (hprojQ z hz).1
  have he : EqOn (q ∘ F) projQ O := by
    intro z hz
    change χ.symm (χ p + F z) = projQ z
    rw [← (hprojQ z hz).2]
    exact χ.left_inv (hprojQ z hz).1
  have hθ : Continuous θ := continuous_const.add continuous_id
  have hc : ContinuousOn q (F '' O) :=
    (continuousOn_extChartAt_symm p).comp hθ.continuousOn (fun y hy => ht y hy)
  have hpc : ContinuousOn projQ O :=
    (hc.comp hf.continuousOn (fun z hz => mem_image_of_mem F hz)).congr he.symm
  have hpi : InjOn projQ O := by
    intro x hx y hy hxy
    apply hi hx hy
    exact add_left_cancel (((hprojQ x hx).2.symm.trans (congrArg χ hxy)).trans (hprojQ y hy).2)
  have hw : IsOpen W := by
    let r := fun y : V => y - χ p
    have hr : Continuous r := continuous_id.sub continuous_const
    have hw' : W = χ.source ∩ χ ⁻¹' (r ⁻¹' (F '' interior Q)) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hs, hz'⟩ := hprojQ z (hqo (interior_subset hz))
        refine ⟨hs, z, hz, ?_⟩
        change F z = χ (projQ z) - χ p
        rw [hz', add_sub_cancel_left]
      · rintro ⟨hx, z, hz, heq⟩
        change F z = χ x - χ p at heq
        refine ⟨z, hz, ?_⟩
        obtain ⟨hs, hz'⟩ := hprojQ z (hqo (interior_subset hz))
        apply χ.injOn hs hx
        rw [hz', heq, add_comm, sub_add_cancel]
    rw [hw']
    exact isOpen_extChartAt_preimage' p (hv.preimage hr)
  have hpm : AEMeasurable projQ μQ := (hpc.mono hqo).aemeasurable hk.measurableSet
  refine ⟨hw, hpc, hpi, hpm, ?_⟩
  have hku : F '' Q ⊆ F '' O := image_mono hqo
  have him : W ⊆ q '' (F '' O) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hqo (interior_subset hz)
    exact ⟨F z, mem_image_of_mem F hz', he hz'⟩
  have hl : ∀ y ∈ F '' O, q y ∈ W → y ∈ F '' Q := by
    rintro y hy ⟨z, hz, heq⟩
    refine ⟨z, interior_subset hz, ?_⟩
    have eq : χ (q y) = χ p + y := χ.right_inv (ht y hy)
    exact add_left_cancel (((hprojQ z (hqo (interior_subset hz))).2.symm.trans
      (congrArg χ heq)).trans eq)
  have hphys :=
    (the_actual_ordinary_and_full_axis_volume_laws_bound_each_base_patch_by_the_flat_measure_of_all_its_lifts
      S hg).1 p (F '' O) (F '' Q) W hu ht (hk.image_of_continuousOn
        (hf.continuousOn.mono hqo)) hku hw.measurableSet him hl
  change AEMeasurable q (((volume : Measure V).restrict (F '' O)).restrict (F '' Q)) ∧
    Measure.map q (((volume : Measure V).restrict (F '' O)).restrict (F '' Q)) ≪ S.measure ∧
    ∃ a : ℝ≥0∞, a ≠ ⊤ ∧ S.measure.restrict W ≤
      a • Measure.map q (((volume : Measure V).restrict (F '' O)).restrict (F '' Q)) at hphys
  rw [Measure.restrict_restrict_of_subset hku] at hphys
  obtain ⟨hqm, hqa, a, ha, hdom⟩ := hphys
  have hqm' : AEMeasurable q (Measure.map F μQ) := hqm.mono_ac hac
  have hmap : Measure.map q (Measure.map F μQ) = Measure.map projQ μQ := by
    rw [AEMeasurable.map_map_of_aemeasurable hqm' hm]
    exact Measure.map_congr ((ae_restrict_mem hk.measurableSet).mono fun z hz => he (hqo hz))
  rw [← hmap]
  refine ⟨(hac.map_of_aemeasurable hqm).trans hqa, a * b, ENNReal.mul_ne_top ha hb, ?_⟩
  apply hdom.trans
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply_of_aemeasurable hqm hs,
    Measure.map_apply_of_aemeasurable hqm' hs, smul_eq_mul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound (q ⁻¹' s)) (show 0 ≤ a from bot_le)

end KnotHolonomy.ProofExecution20261113.OriginalEveryTrueOffAxisLiftGivesAnOpenPhysicalPatchAndBothNativeMeasureBounds
