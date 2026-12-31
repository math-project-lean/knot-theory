import Pro002V004.EndTimeSplit20261204V001.U17AllRankCompletedTimeChart
import Mathlib.Geometry.Manifold.BumpFunction

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 3568--3753; declarations and proofs below are unchanged. -/
noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open AdjointTensorChartReadout
open OriginalASDDataToCoulombQuotient
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankCompletedTimeTransport

universe u

private theorem same_open_local_almost_everywhere_relation_holds_on_the_whole_open_set
    {P : Type*} [TopologicalSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] (mu : Measure P) (U : Set P) (predicate : P → Prop)
    (hLocal : ∀ q ∈ U, ∃ B : Set P, IsOpen B ∧ q ∈ B ∧ B ⊆ U ∧
      ∀ᵐ z ∂mu.restrict B, predicate z) :
    ∀ᵐ z ∂mu.restrict U, predicate z := by
  classical
  choose B hBOpen hPoint hBU hAe using fun q : U => hLocal q.val q.property
  have hUnion : (⋃ q : U, B q) = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      exact hBU q hq
    · intro hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,hPoint ⟨z,hz⟩⟩
  obtain ⟨T,hT,hCover⟩ := TopologicalSpace.isOpen_iUnion_countable B hBOpen
  have h := (ae_restrict_biUnion_iff B hT predicate).mpr (fun q _hq => hAe q)
  simpa only [hCover,hUnion] using h

/-- Every regular point of an original open set has a genuine native
tensor chart and one original smooth scalar plateau inside that set. -/
theorem same_original_open_set_has_native_chart_plateaus_at_each_point
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (U : Set P), IsOpen U → ∀ a ∈ U,
    ∃ (V : Set (Model 4)) (chi : P → ℝ),
      IsOpen V ∧ V ⊆ chartDomain S.bundle S.adjoint a ∧
      (extChartAt (𝓡 4) a) a ∈ V ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi ∧ tsupport chi ⊆ U ∧
      ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' V) ⊆ U ∧
      ∀ q ∈ ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' V),
        chi =ᶠ[𝓝 q] fun _ => 1 := by
  classical
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P U hU a ha
  obtain ⟨b,_hb,hSupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) a).mem_iff.mp (hU.mem_nhds ha)
  obtain ⟨O,hOOne,hO,haO⟩ := mem_nhds_iff.mp b.eventuallyEq_one
  let e := extChartAt (𝓡 4) a
  let W := chartDomain S.bundle S.adjoint a
  let V := W ∩ (e.target ∩ e.symm ⁻¹' (U ∩ O))
  have hW : IsOpen W := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  have hV : IsOpen V := hW.inter
    ((continuousOn_extChartAt_symm a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) (hU.inter hO))
  have haSource : a ∈ e.source := mem_extChartAt_source a
  have haW : e a ∈ W := by
    change e a ∈ chartDomain S.bundle S.adjoint a
    rw [chartDomain_full_value]
    refine ⟨e.map_source haSource,?_⟩
    change e.symm (e a) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet
    rw [e.left_inv haSource]
    exact mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  have haV : e a ∈ V := by
    refine ⟨haW,e.map_source haSource,?_⟩
    change e.symm (e a) ∈ U ∩ O
    rw [e.left_inv haSource]
    exact ⟨ha,haO⟩
  have hWithin (q : P) (hq : q ∈ e.source ∩ e ⁻¹' V) : q ∈ U ∩ O := by
    have h := hq.2.2.2
    change e.symm (e q) ∈ U ∩ O at h
    rwa [e.left_inv hq.1] at h
  refine ⟨V,(b : P → ℝ),hV,inter_subset_left,haV,b.contMDiff,hSupport,
    (fun q hq => (hWithin q hq).1),?_⟩
  intro q hq
  filter_upwards [hO.mem_nhds (hWithin q hq).2] with z hz
  exact hOOne hz

/-- The same actual end time map transports all tensor ranks and all
completed native covariant jets. No shifted completion or guessed jet is
introduced: the input and output are the original Sobolev vectors. -/
theorem same_actual_time_map_transports_every_original_completed_native_tensor_slot
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (side : Bool) (region : Set P), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 ×
          ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P), f.source = region →
      MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz shift hShift)) →
    ∀ (p k : ℕ) (U : Set P), IsOpen U → U ⊆ region →
    ∀ (x y : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      (∀ᵐ q ∂S.measure.restrict U, x.val 0 q =
        sameActualNativePointTimeRead S side f p q (y.val 0 (f q))) →
      (∀ j : Fin (k+1), (fun q => x.val j q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f (CovariantSobolev.tensorRank p j.val)
          q (y.val j (f q))) ∧
      (∀ j : Fin (k+1), (fun q => ‖x.val j q‖) =ᵐ[S.measure.restrict U]
        fun q => ‖y.val j (f q)‖) := by
  classical
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P side region hOpen hRegion shift hShift f hSource hMap hf hfinv hMetric hTime
    p k U hU hURegion x y hZero
  have hAll (j : Fin (k+1)) : (fun q => x.val j q) =ᵐ[S.measure.restrict U]
      fun q => sameActualNativePointTimeRead S side f (CovariantSobolev.tensorRank p j.val)
        q (y.val j (f q)) := by
    apply same_open_local_almost_everywhere_relation_holds_on_the_whole_open_set S.measure U
    intro a ha
    obtain ⟨V,chi,hV,hVW,haV,hChi,hSupport,hBU,hPlateau⟩ :=
      same_original_open_set_has_native_chart_plateaus_at_each_point S U hU a ha
    let e := extChartAt (𝓡 4) a
    let B := e.source ∩ e ⁻¹' V
    have hB : IsOpen B := (continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hV
    have hZeroB := ae_mono (Measure.restrict_mono hBU le_rfl) hZero
    refine ⟨B,hB,⟨mem_extChartAt_source a,haV⟩,hBU,?_⟩
    exact same_actual_time_map_transports_every_completed_native_tensor_slot_on_one_chart
      S hGeom side region hOpen hRegion shift hShift f hSource hMap hf hfinv hMetric hTime
        p k a V hV hVW (hBU.trans hURegion) chi hChi (hSupport.trans hURegion)
        hPlateau x y hZeroB j
  refine ⟨hAll,?_⟩
  intro j
  filter_upwards [hAll j,ae_restrict_mem hU.measurableSet] with q hq hqU
  rw [hq]
  exact same_actual_native_point_time_read_preserves_the_full_original_norm
    S side region hRegion f hMap (fun q hq => hMetric q (hSource.symm ▸ hq))
      (CovariantSobolev.tensorRank p j.val) q (hURegion hqU) (y.val j (f q))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankCompletedTimeTransport
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
