import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators ContDiff Manifold Topology InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothEndTensorEntersItsActualL2

universe u

open private originalMetricVolume_hasFinitePositiveNeighborhoods
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

theorem the_same_compact_smooth_end_tensor_enters_the_original_weighted_L2 :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P := ASDGeometry.Complement G
      let E := S.bundle
      let H := S.endGeometry
      let M := ASDWeightedGauge.EndModel
      let V := ASDWeightedGauge.EndFiber E
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      letI : MeasurableSpace P := borel P
      let Tan := TangentSpace (𝓡 4) (M := P)
      let TanMap := Model 4 →L[ℝ] Model 4
      let EndMap := M →L[ℝ] M
      S.GeometryConditions →
      (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
        (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
      (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
        (fun q => ((trivializationAt M V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt M V a).symmL ℝ q))) →
      ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := V) p),
        CovariantSobolev.SmoothTensor M T →
        ∀ C : Set P, IsCompact C → (∀ q, q ∉ C → T q = 0) →
          MemLp (CovariantWeakSobolev.weightedTensor M S.metricData.metric
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T) 2 S.measure := by
  classical
  intro K disk ν omega S G P E H M V Tan TanMap EndMap
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : T2Space P := ASDGeometry.complementT2 G
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom hTan hEnd p T hT C hC hZero
  let g := S.metricData.metric
  let b := ASDWeightedGauge.endCoefficientBasis
  let f := CovariantWeakSobolev.weightedTensor M g b (fun _ => 1) T
  have hRead (q : P) :
      f q = CFCMetricReadout.originalTensorReadout (V := V) M g q b (T q) := by
    simp only [f, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
  have hMeas : Measurable f := by
    have hJet := OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd T hT 0
    rw [EndTensorBorelReadout.weightedJet_zero_eq_original E H g S.nativeEnd.val b T] at hJet
    exact (funext hRead).symm ▸ hJet
  have hNorm : Continuous (fun q : P => ‖f q‖) := by
    rw [continuous_iff_continuousAt]
    intro a
    let c := extChartAt (𝓡 4) a
    let e := trivializationAt M V a
    let bF := stdOrthonormalBasis ℝ M
    have hsource : a ∈ c.source := mem_extChartAt_source a
    have hbase : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt M V a
    have hOpen : IsOpen (EndTensorBorelReadout.chartDomain E H a) := by
      change IsOpen (c.target ∩ c.symm ⁻¹' e.baseSet)
      exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 4) a) e.open_baseSet
    have hDomain {q : P} (hq : q ∈ c.source) (he : q ∈ e.baseSet) :
        c q ∈ EndTensorBorelReadout.chartDomain E H a := by
      refine ⟨c.map_source hq, ?_⟩
      change c.symm (c q) ∈ e.baseSet
      rwa [c.left_inv hq]
    have hAt := hDomain hsource hbase
    have hs := EndTensorBorelReadout.localReadout_smooth E H g a bF T hT
    have hlocal := ((hs.continuousOn (c a) hAt).continuousAt (hOpen.mem_nhds hAt)).norm
    apply (hlocal.comp (continuousAt_extChartAt (I := 𝓡 4) a)).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hsource, e.open_baseSet.mem_nhds hbase]
      with q hq he
    have h := EndTensorBorelReadout.localReadout_norm_oldCFC E H g a bF b T (c q) (hDomain hq he)
    rw [c.left_inv hq, ← hRead q] at h
    exact h.symm
  have hOff (q : P) (hq : q ∉ C) : f q = 0 := by
    rw [hRead q, hZero q hq, map_zero]
  obtain ⟨B, hB⟩ := hC.bddAbove_image hNorm.continuousOn
  have hBound (q : P) : ‖f q‖ ≤ max B 0 := by
    by_cases hq : q ∈ C
    · exact (hB (mem_image_of_mem (fun x : P => ‖f x‖) hq)).trans (le_max_left _ _)
    · rw [hOff q hq, norm_zero]
      exact le_max_right _ _
  letI : IsLocallyFiniteMeasure (S.measure : Measure P) :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).1
  letI : IsFiniteMeasure (S.measure.restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  have hRes : MemLp f 2 (S.measure.restrict C) :=
    MemLp.of_bound hMeas.aestronglyMeasurable.restrict (max B 0) (ae_of_all _ hBound)
  have hInd : C.indicator f = f := by
    funext q
    by_cases hq : q ∈ C
    · exact indicator_of_mem hq f
    · exact (indicator_of_notMem hq f).trans (hOff q hq).symm
  change MemLp f 2 S.measure
  exact hInd ▸ (memLp_indicator_iff_restrict hC.isClosed.measurableSet).mpr hRes

#print axioms the_same_compact_smooth_end_tensor_enters_the_original_weighted_L2

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothEndTensorEntersItsActualL2
