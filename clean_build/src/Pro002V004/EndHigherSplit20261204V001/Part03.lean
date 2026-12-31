import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTupleBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTensorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Geometry.Manifold.BumpFunction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import Pro002V004.OriginalCompactLocalReferenceAssembly
import Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
import Mathlib.Order.Interval.Finset.Nat
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Pro002V004.OriginalEndFiniteOverlapEnergy
import Pro002V004.OriginalEndNativeSourceAndLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.EndHigherSplit20261204V001.Part02

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit3

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalEndShiftWindowMeasure
universe u

/-- The actual complement condition on an end depends on the original
boundary point, so changing to any other positive time preserves it. -/
theorem same_original_end_point_keeps_its_complement_at_every_positive_time
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (t : ↥Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) side (z.1,t) ∉ Set.range (Completion.surfaceMap disk) ↔
      ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
  have hInner (y : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) :
      Completion.innerOpenEnd disk y ∈ Set.range (Completion.surfaceMap disk) ↔
        y.1 ∈ Set.range unknotRepresentative := by
    change y ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) ↔ _
    rw [G.innerOpenEnd_surface_preimage]
    rfl
  have hOuter (y : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) :
      Completion.outerOpenEnd disk y ∈ Set.range (Completion.surfaceMap disk) ↔
        y.1 ∈ Set.range K := by
    change y ∈ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) ↔ _
    rw [G.outerOpenEnd_surface_preimage]
    rfl
  cases side <;> first
  | simpa [ASDGeometry.openEndMap] using not_congr ((hInner (z.1,t)).trans (hInner z).symm)
  | simpa [ASDGeometry.openEndMap] using not_congr ((hOuter (z.1,t)).trans (hOuter z).symm)

/-- The literal original time translation has precisely its actual tail as
target. Its measurable extension preserves the original restricted volume
on every fixed open window; neither assertion is an additional input. -/
theorem same_literal_end_time_translation_has_its_actual_tail_and_window_measure
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (side : Bool) (region : Set P),IsOpen region →
      (∀ q : P,q ∈ region ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz=q) →
    ∀ readTime : P → ℝ,
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime (ASDGeometry.endPoint G side z hz)=z.2.val) →
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
      f.source=region → ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ region,∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
          (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
      let tail := {q : P | q ∈ region ∧ 1+a < readTime q}
      let push : P → P := by
        classical
        exact region.piecewise (f : P → P) id
      f.target=tail ∧ ∀ O : Set P,IsOpen O → O ⊆ region →
        MeasurePreserving push (S.measure.restrict O)
          (S.measure.restrict {q : P | q ∈ tail ∧ f.symm q ∈ O}) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro side region hOpen hRegion readTime hRead a ha f hSource hSmooth hMetric hForward tail push
  have hTarget : f.target=tail := by
    rw [←f.image_source_eq_target,hSource]
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨z,hz,ht,rfl⟩ := (hRegion p).mp hp
      rw [hForward z ht hz]
      have hFar : 1 < (originalCylinderTimeShift a ha z).2.val := by
        change 1 < z.2.val+a
        linarith
      constructor
      · exact (hRegion _).mpr ⟨originalCylinderTimeShift a ha z,
          original_actual_end_time_shift_preserves_complement G side z hz a ha,hFar,rfl⟩
      · rw [hRead _ _ hFar]
        change 1+a < z.2.val+a
        linarith
    · intro hq
      obtain ⟨z,hz,ht,rfl⟩ := (hRegion q).mp hq.1
      have hBig : 1+a < z.2.val := by simpa only [hRead z hz ht] using hq.2
      let back : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime :=
        (z.1,⟨z.2.val-a,by change 0 < z.2.val-a; linarith⟩)
      have hBackFar : 1 < back.2.val := by change 1 < z.2.val-a; linarith
      have hBack : ASDGeometry.openEndMap (d := disk) side back ∉
          Set.range (Completion.surfaceMap disk) :=
        (same_original_end_point_keeps_its_complement_at_every_positive_time G side z back.2).mpr hz
      have hShift : originalCylinderTimeShift a ha back=z := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (z.2.val-a)+a=z.2.val
          ring
      refine ⟨ASDGeometry.endPoint G side back hBack,
        (hRegion _).mpr ⟨back,hBack,hBackFar,rfl⟩,?_⟩
      have h := hForward back hBackFar hBack
      simpa only [hShift] using h
  refine ⟨hTarget,?_⟩
  intro O hO hORegion
  have hOSource : O ⊆ f.source := by simpa only [hSource] using hORegion
  have hMetricSource : ∀ q ∈ f.source,∀ v w : TangentSpace (𝓡 4) q,
      S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w) := by
    simpa only [hSource] using hMetric
  have endHigherPacketP03L164 :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hSmooth hMetricSource O hO hOSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hg, `hgf]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP03L164).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P03L164_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  have hImage : f '' O={q : P | q ∈ tail ∧ f.symm q ∈ O} := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨?_,?_⟩
      · rw [←hTarget]
        exact f.map_source (hOSource hp)
      · simpa only [f.left_inv (hOSource hp)] using hp
    · intro hq
      have hqt : q ∈ f.target := by simpa only [hTarget] using hq.1
      exact ⟨f.symm q,hq.2,f.right_inv hqt⟩
  have hContinuous : ContinuousOn (f : P → P) region := by
    simpa only [hSource] using hSmooth.continuousOn
  have hPush : Measurable push :=
    hContinuous.measurable_piecewise continuous_id.continuousOn hOpen.measurableSet
  have hPushEq : push =ᵐ[S.measure.restrict O] (f : P → P) := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with q hq
    exact Set.piecewise_eq_of_mem region f id (hORegion hq)
  refine ⟨hPush,?_⟩
  rw [←hImage]
  have hgfAE : g =ᵐ[S.measure.restrict O] (f : P → P) := hgf
  exact (Measure.map_congr (hPushEq.trans hgfAE.symm)).trans hg.map_eq

/-- The original cone-density off-axis read has exactly the same full
flat almost-everywhere values. The missing normal axis is null, and the
literal original cone density is positive everywhere. -/
theorem same_original_cone_off_axis_value_is_its_full_flat_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu)
    (s : Completion.Surface disk) (W : Set (Model 4)) (hW : MeasurableSet W)
    (hWU : W ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (predicate : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart → Prop)
    (hPredicate :
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
      let rho := originalConeVolumeDensity nu (S.metricData.surfaceMetrics s)
      ∀ᵐ z ∂((Measure.comap (Subtype.val : Z → Model 4) (volume : Measure (Model 4))).withDensity
        (fun z : Z => ENNReal.ofReal (rho z.val))).restrict (Subtype.val ⁻¹' W),predicate z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict W,
      ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        predicate ⟨z,hz⟩ := by
  classical
  let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  let rho := originalConeVolumeDensity nu (S.metricData.surfaceMetrics s)
  let raw := Measure.comap (Subtype.val : Z → Model 4) (volume : Measure (Model 4))
  have hZ : MeasurableSet Z :=
    (actual_original_off_axis_source_open S.completion nu (S.atlas.charts s).chart).measurableSet
  have hRho : Measurable (fun z : Z => ENNReal.ofReal (rho z.val)) :=
    ENNReal.measurable_ofReal.comp
      ((original_cone_volume_density_continuous nu (S.metricData.surfaceMetrics s)).measurable.comp
        measurable_subtype_coe)
  have hPositive (z : Z) : ENNReal.ofReal (rho z.val) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr
      (original_cone_volume_density_pos hNu (S.metricData.surfaceMetrics s) z.val))
  have hWeighted : ∀ᵐ z ∂raw.withDensity (fun z : Z => ENNReal.ofReal (rho z.val)),
      z.val ∈ W → predicate z :=
    (ae_restrict_iff' (hW.preimage measurable_subtype_coe)).mp hPredicate
  have hRaw : ∀ᵐ z ∂raw,z.val ∈ W → predicate z := by
    filter_upwards [(ae_withDensity_iff hRho).mp hWeighted] with z hz
    exact hz (hPositive z)
  have hOff : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Z,
      z ∈ W → ∃ hz : z ∈ Z,predicate ⟨z,hz⟩ := by
    apply (ae_restrict_iff_subtype hZ).mpr
    filter_upwards [hRaw] with z hz hzW
    exact ⟨z.property,hz hzW⟩
  have hOutsideAxis : ∀ᵐ z ∂(volume : Measure (Model 4)),
      ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using original_normal_axis_volume_zero
  apply (ae_restrict_iff' hW).mpr
  filter_upwards [(ae_restrict_iff' hZ).mp hOff,hOutsideAxis] with z hz hzAxis hzW
  have hzOff : z ∈ Z := by
    change z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
    rw [same_actual_off_axis_source_is_the_original_source_minus_its_normal_axis]
    exact ⟨hWU hzW,hzAxis⟩
  exact hz hzOff hzW

end Pro002V004.OriginalEndShiftWindowMeasure
end -- close original file-level anonymous section
end EndHigherProofUnit3
