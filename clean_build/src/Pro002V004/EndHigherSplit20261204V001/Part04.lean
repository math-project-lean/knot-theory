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
import Pro002V004.EndHigherSplit20261204V001.Part03

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit4

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open OriginalASDMeasuredPRO002AllRankActualTimeLocalNorms
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open OriginalASDRegularSourcePRO002HigherNativeLimitTools
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private restrictLp restrictLp_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
open private dense_subtype_of_core_range from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
open private compact_scalar_jet_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private ae_eq_from_two_lp_limits from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000

namespace Pro002V004.OriginalRegularEndNativeCarriers
universe u v

/-- The actual native tensor time read has a genuine original L2 zero
carrier on any fixed open end window.  Only the supplied scalar plateau
is extended outside the window; the returned L2 value is its exact
indicator extension and its norm uses only the shifted original window. -/
theorem same_actual_time_pullback_has_its_original_window_zero_L2_carrier
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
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
    ∀ (f : OpenPartialHomeomorph P P), f.source = region → MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
    ∀ (U : Set P), IsOpen U → U ⊆ region →
    ∀ (psi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi →
      tsupport psi ⊆ region → (∀ q ∈ U, psi q = 1) →
    ∀ (p k : ℕ)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
    ∃ low : Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p 0) 2 S.measure,
      ((fun q => low q) =ᵐ[S.measure] U.indicator
        (fun q => sameActualNativePointTimeRead S side f p q (x.val 0 (f q)))) ∧
      ‖low‖ = ‖restrictLp S.measure (f '' U) (x.val 0)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P side region hOpen hRegion f hSource hMap hf hfinv hMetric
    U hU hURegion psi hPsi hPsiSupport hPsiOne p k x
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let core : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  have hDense : DenseRange core := dense_subtype_of_core_range
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
  have endHigherPacketP04L135 := mem_closure_iff_seq_limit.mp (hDense x)
  run_tac do
    let names : Array Lean.Name := #[`values, `hValues, `hValuesLim]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L135).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L135_{i}"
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
  choose b hbValue using hValues
  have hb : Tendsto (fun n => core (b n)) atTop (𝓝 x) := by
    have hSame : (fun n => core (b n)) = values := funext hbValue
    have hValuesTendsto : Tendsto values atTop (𝓝 x) := hValuesLim
    simpa only [hSame] using hValuesTendsto
  have hZeroLim : Tendsto (fun n => (core (b n)).val 0) atTop (𝓝 (x.val 0)) :=
    ((PiLp.proj (𝕜 := ℝ) 2
      (fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure)
      (0 : Fin (k+1))).continuous.tendsto x.val).comp (tendsto_subtype_rng.mp hb)
  have endHigherPacketP04L145 :=
    (tendstoInMeasure_of_tendsto_Lp hZeroLim).exists_seq_tendsto_ae
  run_tac do
    let names : Array Lean.Name := #[`seq, `_hSeq, `hAeSeq]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L145).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L145_{i}"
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
  have hUSource : U ⊆ f.source := by simpa only [hSource] using hURegion
  have endHigherPacketP04L148 :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric U hU hUSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hMeasure, `hG]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L148).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L148_{i}"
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
  let R := fun q : P => sameActualNativePointTimeRead S side f p q
  let v := fun q : P => R q (x.val 0 (f q))
  let T := fun n : ℕ => fun q : P => psi q •
    originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b (seq n)).val.val q
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n) :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth
      S.bundle S.adjoint side region hOpen hRegion f hSource hMap hf hfinv
        psi hPsi hPsiSupport (p := p) (b (seq n)).val.val (b (seq n)).val.property.1
  let z := fun n : ℕ => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (T n) 0
  have hMeasured (n : ℕ) : AEStronglyMeasurable (z n) (S.measure.restrict U) :=
    (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame
      (fun _ => 1) measurable_const p 0 (T n) (hT n)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
  have hRead (n : ℕ) : (z n) =ᵐ[S.measure.restrict U]
      fun q => R q ((core (b (seq n))).val 0 (f q)) := by
    have hCore := (b (seq n)).val.property.2 (0 : Fin (k+1))
    have hPull := hMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hCore.coeFn_toLp)
    filter_upwards [hPull,hG,ae_restrict_mem hU.measurableSet] with q hCoreq hGq hq
    rw [hGq] at hCoreq
    change (core (b (seq n))).val 0 (f q) = _ at hCoreq
    have hCoreRead : (core (b (seq n))).val 0 (f q) =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis ((b (seq n)).val.val (f q)) :=
      hCoreq.trans (actual_original_native_zero_jet_readout S p (b (seq n)).val.val (f q))
    have hTValue : T n q =
        originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b (seq n)).val.val q := by
      change psi q • originalActualAdjointTensorPullback S.bundle S.adjoint side f
        (p := p) (b (seq n)).val.val q = _
      rw [hPsiOne q hq]
      exact one_smul ℝ
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b (seq n)).val.val q)
    calc
      z n q = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T n q) :=
        actual_original_native_zero_jet_readout S p (T n) q
      _ = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
          (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b (seq n)).val.val q) :=
        congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis) hTValue
      _ = R q (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis ((b (seq n)).val.val (f q))) :=
        (same_actual_native_point_time_read_has_its_literal_tensor_value
          S side f p (b (seq n)).val.val q).symm
      _ = R q ((core (b (seq n))).val 0 (f q)) := congrArg (R q) hCoreRead.symm
  have hConv : ∀ᵐ q ∂S.measure.restrict U,
      Tendsto (fun n => z n q) atTop (𝓝 (v q)) := by
    have hPulledConv := hMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hAeSeq)
    filter_upwards [hPulledConv,hG,ae_all_iff.mpr hRead] with q hq hGq hAll
    rw [hGq] at hq
    have h := (R q).continuous.continuousAt.tendsto.comp hq
    apply h.congr'
    exact Filter.Eventually.of_forall (fun n => (hAll n).symm)
  have hVM : AEStronglyMeasurable v (S.measure.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop hMeasured hConv
  let pulled := Lp.compMeasurePreserving g hMeasure
    (restrictLp S.measure (f '' U) (x.val 0))
  have hPullRead : (fun q => pulled q) =ᵐ[S.measure.restrict U]
      fun q => x.val 0 (f q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (restrictLp S.measure (f '' U) (x.val 0)) hMeasure,
      hMeasure.quasiMeasurePreserving.ae (restrictLp_read (f '' U) (x.val 0)),hG]
      with q hComp hRestrict hGq
    exact hComp.trans (hRestrict.trans (congrArg _ hGq))
  have hNorm : ∀ᵐ q ∂S.measure.restrict U, ‖v q‖ = ‖pulled q‖ := by
    filter_upwards [hPullRead,ae_restrict_mem hU.measurableSet] with q hq hqU
    rw [hq]
    exact same_actual_native_point_time_read_preserves_the_full_original_norm
      S side region hRegion f hMap
        (fun y hy => hMetric y (by simpa only [hSource] using hy))
        p q (hURegion hqU) (x.val 0 (f q))
  have hvLp : MemLp v 2 (S.measure.restrict U) :=
    (Lp.memLp pulled).of_le hVM (hNorm.mono fun _ h => h.le)
  have hGlobalLp : MemLp (U.indicator v) 2 S.measure :=
    (memLp_indicator_iff_restrict hU.measurableSet).mpr hvLp
  let low := hGlobalLp.toLp (U.indicator v)
  refine ⟨low,hGlobalLp.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
  calc
    (eLpNorm v 2 (S.measure.restrict U)).toReal = ‖pulled‖ := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_norm_ae hVM (Lp.aestronglyMeasurable pulled) hNorm)
    _ = _ := Lp.norm_compMeasurePreserving _ hMeasure


/-- A compact regular support has one genuine scalar plateau inside the
same given open region. This is a finite sum/product construction on the
original manifold; it does not choose another body atlas or cutoff family. -/
theorem same_compact_regular_support_has_a_smooth_plateau
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ (Q U : Set P), IsCompact Q → IsOpen U → Q ⊆ U →
    ∃ theta : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ theta ∧
      HasCompactSupport theta ∧ tsupport theta ⊆ U ∧
      ∀ q ∈ Q, theta =ᶠ[𝓝 q] fun _ => 1 := by
  classical
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P Q U hQ hU hQU
  choose bump _hBump hBumpSupport using fun a : Q =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) a.val).mem_iff.mp
      (hU.mem_nhds (hQU a.property))
  let V (a : Q) := interior {q : P | bump a q = 1}
  have hV (a : Q) : IsOpen (V a) := isOpen_interior
  have hCover : Q ⊆ ⋃ a : Q, V a := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,
      mem_interior_iff_mem_nhds.mpr (bump ⟨q,hq⟩).eventuallyEq_one⟩
  obtain ⟨sites,hSites⟩ := hQ.elim_finite_subcover V hV hCover
  let theta : P → ℝ := fun q => 1-∏ a ∈ sites,(1-bump a q)
  have hProduct (t : Finset Q) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ∏ a ∈ t,(1-bump a q)) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contMDiff_const :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (1 : ℝ)))
    | @insert a t ha ih =>
      simpa only [Finset.prod_insert ha, Pi.mul_def] using
        (contMDiff_const.sub (bump a).contMDiff).mul ih
  have hTheta : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ theta :=
    contMDiff_const.sub (hProduct sites)
  let Qb : Set P := ⋃ a : sites, tsupport (bump a.val : P → ℝ)
  have hQb : IsCompact Qb := isCompact_iUnion (fun a : sites => (bump a.val).hasCompactSupport)
  have hSupport : tsupport theta ⊆ Qb := by
    apply closure_minimal _ hQb.isClosed
    intro q hq
    by_contra hOutside
    have hZero (a : Q) (ha : a ∈ sites) : bump a q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hOutside
        (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,h⟩))
    have hProd : (∏ a ∈ sites,(1-bump a q)) = 1 :=
      Finset.prod_eq_one (fun a ha => by rw [hZero a ha,sub_zero])
    apply hq
    change 1-(∏ a ∈ sites,(1-bump a q)) = 0
    rw [hProd,sub_self]
  refine ⟨theta,hTheta,hQb.of_isClosed_subset (isClosed_tsupport theta) hSupport,
    ?_,?_⟩
  · intro q hq
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hSupport hq)
    exact hBumpSupport a.val ha
  · intro q hq
    obtain ⟨a,ha,hqa⟩ := Set.mem_iUnion₂.mp (hSites hq)
    filter_upwards [(hV a).mem_nhds hqa] with z hz
    have hOne : bump a z = 1 :=
      (interior_subset (s := {q : P | bump a q = 1})) hz
    have hProd : (∏ b ∈ sites,(1-bump b z)) = 0 :=
      Finset.prod_eq_zero ha (by rw [hOne,sub_self])
    change 1-(∏ b ∈ sites,(1-bump b z)) = 1
    rw [hProd,sub_zero]

/-- Compactness bounds every original covariant scalar coordinate at the
chosen finite order. The actual metric frame is used only through its
proved unit metric length; no continuity of the preferred frame is assumed. -/
theorem same_compact_regular_scalar_has_all_its_original_jet_bounds
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    ∀ (chi : P → ℝ) (hChi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi),
      HasCompactSupport chi → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ n, n ≤ k → ∀ (q : P)
      (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
      ‖originalRealScalarJet S.metricData.metric chi hChi n q
        (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P chi hChi hCompact k
  choose B hB hBound using fun j : Fin (k+1) =>
    compact_scalar_jet_bound S.metricData.metric chi hChi (fun _ : P => (1 : ℝ))
      j.val (tsupport chi) hCompact continuousOn_const
  let C : ℝ := 1+∑ j : Fin (k+1),B j
  have hSum : 0 ≤ ∑ j : Fin (k+1),B j := Finset.sum_nonneg (fun j _ => (hB j).le)
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  intro n hn q alpha
  by_cases hq : q ∈ tsupport chi
  · let j : Fin (k+1) := ⟨n,Nat.lt_succ_of_le hn⟩
    have h := hBound j q hq
      (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))
      (fun i => (OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound.same_actual_metric_frame_has_unit_metric_length S.completion S.metricData.metric
          q (alpha i)).le)
    simp only [one_mul] at h
    have hj : B j ≤ ∑ l : Fin (k+1),B l :=
      Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ j)
    exact h.trans (by dsimp only [C]; linarith)
  · rw [Pro002V004.OriginalEndActualScalarJetBounds.same_original_real_scalar_jets_vanish_off_closed_support
        S.metricData.metric chi hChi (tsupport chi) (isClosed_tsupport chi)
          (fun z hz => image_eq_zero_of_notMem_tsupport hz) n q hq]
    rw [norm_zero]
    dsimp only [C]
    linarith

private theorem same_supported_restriction_has_its_original_norm
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mu : Measure P) (U : Set P) (hU : MeasurableSet U) (x : Lp E 2 mu)
    (hOutside : ∀ᵐ q ∂mu,q ∉ U → x q = 0) :
    ‖restrictLp mu U x‖ = ‖x‖ := by
  classical
  have hIndicator : U.indicator (fun q => x q) =ᵐ[mu] fun q => x q := by
    filter_upwards [hOutside] with q hq
    by_cases h : q ∈ U
    · simp only [Set.indicator_of_mem h]
    · simp only [Set.indicator_of_notMem h,hq h]
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (restrictLp_read U x),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hU,eLpNorm_congr_ae hIndicator]

/-- A norm-controlled family of genuine original cores has a limit in the
same original native closure, with the exact supplied quantitative bound. -/
theorem same_actual_core_sequence_closes_with_its_given_local_norm_bound
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ)
      (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (F : Type v) [NormedAddCommGroup F] (y : ℕ → F) (limit : F) (D : ℝ),
      0 < D → Tendsto y atTop (𝓝 limit) →
      (∀ n, ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (a n)‖ ≤ D*‖y n‖) →
      (∀ n m, ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (a n)-
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (a m)‖ ≤ D*‖y n-y m‖) →
    ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
      Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 x) ∧
      ‖x.val‖ ≤ D*‖limit‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k a F _ y limit D hD hy hBound hDiff
  let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  have hCauchy : CauchySeq (fun n => embed (a n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro epsilon hEpsilon
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq
      (epsilon/D) (div_pos hEpsilon hD)
    refine ⟨N,?_⟩
    intro n hn m hm
    calc
      dist (embed (a n)) (embed (a m)) = ‖embed (a n)-embed (a m)‖ := dist_eq_norm _ _
      _ ≤ D*‖y n-y m‖ := hDiff n m
      _ < D*(epsilon/D) := mul_lt_mul_of_pos_left
        (by simpa only [dist_eq_norm] using hN n hn m hm) hD
      _ = epsilon := by field_simp
  have endHigherPacketP04L401 := cauchySeq_tendsto_of_complete hCauchy
  run_tac do
    let names : Array Lean.Name := #[`x, `hx]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L401).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L401_{i}"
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
  have hNative : x ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k :=
    isClosed_closure.mem_of_tendsto hx
      (Filter.Eventually.of_forall fun n => subset_closure ⟨a n,rfl⟩)
  refine ⟨⟨x,hNative⟩,tendsto_subtype_rng.mpr hx,?_⟩
  have hxTendsto : Tendsto (fun n => embed (a n)) atTop (𝓝 x) := hx
  exact le_of_tendsto_of_tendsto hxTendsto.norm (tendsto_const_nhds.mul hy.norm)
    (Filter.Eventually.of_forall hBound)

/-- Restriction of each of the original native L2 slots to a physical
window. No coordinate measure or substitute completion occurs here. -/
def sameOriginalWindowNativeJetRestriction
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (U : Set (ASDGeometry.Complement S.completion)),
      ASDDomains.JetSpace S.measure p k →L[ℝ]
        ASDDomains.JetSpace (S.measure.restrict U) p k := by
  letI := S.completion.ambientCharts
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k U
  exact sameFiniteNativeJetMap (fun j : Fin (k+1) =>
    (restrictLp S.measure U :
      Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure →L[ℝ] _))

/-- A fixed compact regular cutoff has one core estimate before the
actual positive time shift is selected. The estimate uses only the
original native energy on the image of the supplied fixed window. -/
theorem same_fixed_compact_regular_cutoff_has_one_actual_time_core_bound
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
    ∀ (U : Set P), IsOpen U → U ⊆ region →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
      HasCompactSupport chi → tsupport chi ⊆ U → ∀ p k : ℕ,
    ∃ C : ℝ, 0 < C ∧
    ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
      f.source = region → MapsTo f region region →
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
            (original_actual_end_time_shift_preserves_complement
              S.completion side z hz shift hShift)) →
    ∀ (b c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      c.val.val = (fun q => chi q •
        originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val q) →
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k c‖ ≤
      C * ‖sameOriginalWindowNativeJetRestriction S p k (f '' U)
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k b)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P side region hOpen hRegion U hU hURegion chi hChi hCompact hSupport p k
  have endHigherPacketP04L485 :=
    same_compact_regular_support_has_a_smooth_plateau S.completion
      (tsupport chi) U hCompact hU hSupport
  run_tac do
    let names : Array Lean.Name := #[`theta, `hTheta, `hThetaCompact, `hThetaSupport, `hThetaOne]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L485).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L485_{i}"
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
  have endHigherPacketP04L488 :=
    same_compact_regular_scalar_has_all_its_original_jet_bounds S chi hChi hCompact k
  let A : ℝ := endHigherPacketP04L488.choose
  have hA : 0 < A := endHigherPacketP04L488.choose_spec.1
  have hScalar := endHigherPacketP04L488.choose_spec.2
  let E (j : Fin (k+1)) := CovariantSobolev.JetValue
    (n := 4) (r := ASDDomains.coefficientDimension) p j.val
  let constants (j : Fin (k+1)) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) p j.val) : ℝ) *
      (orderedParts (List.finRange j.val)).length * A
  have hConstants (j : Fin (k+1)) : 0 ≤ constants j := by
    dsimp only [constants]
    positivity
  have endHigherPacketP04L499 := same_finite_native_jetwise_bounds_control_the_whole_tuple
    (E := E) (F := E) (S.measure.restrict U) constants hConstants
  run_tac do
    let names : Array Lean.Name := #[`D, `hD, `hTuple]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L499).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L499_{i}"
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
  refine ⟨D+1,by linarith,?_⟩
  intro shift hShift f hSource hMap hf hfinv hMetric hTime b c hTensor
  let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let pullT : ASDAdjoint.CovariantTensor S.bundle p := fun q => theta q •
    originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val q
  have hPullT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel pullT :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth
      S.bundle S.adjoint side region hOpen hRegion f hSource hMap hf hfinv
        theta hTheta (hThetaSupport.trans hURegion) (p := p) b.val.val b.val.property.1
  have hTensorProduct : c.val.val = fun q => chi q • pullT q := by
    rw [hTensor]
    funext q
    by_cases hq : q ∈ tsupport chi
    · have hOne : theta q = 1 := (hThetaOne q hq).eq_of_nhds
      dsimp only [pullT]
      rw [hOne]
      exact congrArg (fun v => chi q • v)
        (one_smul ℝ
          (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val q)).symm
    · rw [image_eq_zero_of_notMem_tsupport hq]
      exact (zero_smul ℝ
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val q)).trans
          (zero_smul ℝ (pullT q)).symm
  have hZero : ∀ q ∉ tsupport chi, c.val.val q = 0 := by
    intro q hq
    rw [hTensor]
    change chi q • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hq]
    exact zero_smul ℝ
      (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val q)
  have hJetZero (j : Fin (k+1)) (q : P) (hq : q ∉ tsupport chi) :=
    actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) c.val.val (tsupport chi) (isClosed_tsupport chi) hZero j.val q hq
  have hPointwise (j : Fin (k+1)) (q : P) :
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j.val q‖ ≤
      constants j * ∑ l : Fin (k+1),
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l.val (f q)‖ := by
    by_cases hq : q ∈ tsupport chi
    · have hGerm : ∀ᶠ y in 𝓝 q, pullT y =
          originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val y := by
        filter_upwards [hThetaOne q hq] with y hy
        dsimp only [pullT]
        rw [hy]
        exact one_smul ℝ
          (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) b.val.val y)
      have hSame (l : Fin (k+1)) :=
        same_actual_time_tensor_germ_preserves_every_original_native_jet_norm
          S hGeom side region hOpen hRegion shift hShift f hSource hMap hf hfinv
            hMetric hTime p pullT b.val.val hPullT b.val.property.1 q
              (hURegion (hSupport hq)) hGerm l.val
      have hProduct :=
        same_literal_all_rank_scalar_product_jets_have_the_actual_normalized_pointwise_bound
          S hGeom p chi (fun _ => 1) (fun _ => 1) (fun _ => 1)
            (fun _ => one_mul 1) pullT hChi hPullT k A hA.le
            (fun n hn q alpha => by simpa only [one_mul] using hScalar n hn q alpha) j q
      calc
        _ = ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun z => chi z • pullT z) j.val q‖ :=
          congrArg (fun T : ASDAdjoint.CovariantTensor S.bundle p =>
            ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val q‖)
            hTensorProduct
        _ ≤ _ := by
          simpa only [constants,one_smul,hSame] using hProduct
    · rw [hJetZero j q hq,norm_zero]
      exact mul_nonneg (hConstants j) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hUSource : U ⊆ f.source := by simpa only [hSource] using hURegion
  have endHigherPacketP04L554 :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric U hU hUSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hMeasure, `hG]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L554).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L554_{i}"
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
  let nativeIn := sameOriginalWindowNativeJetRestriction S p k (f '' U) (embed b)
  let pulled : ASDDomains.JetSpace (S.measure.restrict U) p k :=
    WithLp.toLp 2 (fun j => Lp.compMeasurePreserving g hMeasure (nativeIn j))
  let localOut := sameOriginalWindowNativeJetRestriction S p k U (embed c)
  have hPulled (j : Fin (k+1)) : (fun q => pulled j q) =ᵐ[S.measure.restrict U]
      fun q => (embed b) j (f q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (nativeIn j) hMeasure,
      hMeasure.quasiMeasurePreserving.ae
        (restrictLp_read (f '' U) ((embed b) j)),hG] with q hq hr hg
    exact hq.trans (hr.trans (congrArg _ hg))
  have hInputRead (j : Fin (k+1)) : (fun q => pulled j q) =ᵐ[S.measure.restrict U]
      fun q => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val (f q) := by
    have hJetRead : (fun q => embed b j q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val :=
      (b.val.property.2 j).coeFn_toLp
    have hCore := hMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hJetRead)
    filter_upwards [hPulled j,hCore,hG] with q hq hc hg
    exact hq.trans (by simpa only [hg] using hc)
  have hOutputRead (j : Fin (k+1)) : (fun q => localOut j q) =ᵐ[S.measure.restrict U]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j.val :=
    (restrictLp_read U ((embed c) j)).trans
      (ae_restrict_of_ae (c.val.property.2 j).coeFn_toLp)
  have hRows (j : Fin (k+1)) : ∀ᵐ q ∂S.measure.restrict U,
      ‖localOut j q‖ ≤ constants j * ∑ l : Fin (k+1), ‖pulled l q‖ := by
    filter_upwards [hOutputRead j,ae_all_iff.mpr hInputRead] with q hOut hIn
    simpa only [hOut,hIn] using hPointwise j q
  have hBound := hTuple pulled localOut hRows
  have hOutputNorm (j : Fin (k+1)) : ‖localOut j‖ = ‖(embed c) j‖ := by
    apply same_supported_restriction_has_its_original_norm
      S.measure U hU.measurableSet ((embed c) j)
    filter_upwards [(c.val.property.2 j).coeFn_toLp] with q hq
    intro hOutside
    exact hq.trans (hJetZero j q (fun h => hOutside (hSupport h)))
  have hInputNorm (j : Fin (k+1)) : ‖pulled j‖ = ‖nativeIn j‖ :=
    Lp.norm_compMeasurePreserving _ hMeasure
  have hNormOut : ‖localOut‖ = ‖embed c‖ := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t^2) (hOutputNorm j))
  have hNormIn : ‖pulled‖ = ‖nativeIn‖ := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t^2) (hInputNorm j))
  rw [hNormOut,hNormIn] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg nativeIn))

/-- The fixed compact regular cutoff constructs a genuine original native
carrier for every actual time pullback.  Its constant is fixed before the
time shift and the input.  Both the original zero read and every supported
jet are retained when the compact smooth cores are closed. -/
theorem same_fixed_compact_regular_cutoff_returns_each_actual_time_pullback_to_its_original_native_space
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : nu ≠ 0) :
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
    ∀ (U : Set P), IsOpen U → U ⊆ region →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
      HasCompactSupport chi → tsupport chi ⊆ U → ∀ p k : ℕ,
    ∃ C : ℝ, 0 < C ∧
    ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
      f.source = region → MapsTo f region region →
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
            (original_actual_end_time_shift_preserves_complement
              S.completion side z hz shift hShift)) →
    ∀ old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
      ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => chi q •
        sameActualNativePointTimeRead S side f p q (old.val 0 (f q))) ∧
      (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport chi → high.val j q = 0) ∧
      ‖high.val‖ ≤ C * ‖sameOriginalWindowNativeJetRestriction S p k (f '' U) old.val‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P side region hOpen hRegion U hU hURegion chi hChi hCompact hSupport p k
  have endHigherPacketP04L661 :=
    same_fixed_compact_regular_cutoff_has_one_actual_time_core_bound
      S hGeom side region hOpen hRegion U hU hURegion chi hChi hCompact hSupport p k
  let C : ℝ := endHigherPacketP04L661.choose
  have hC : 0 < C := endHigherPacketP04L661.choose_spec.1
  have hCoreBound := endHigherPacketP04L661.choose_spec.2
  refine ⟨C,hC,?_⟩
  intro shift hShift f hSource hMap hf hfinv hMetric hTime old
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let core : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  have hDense : DenseRange core := dense_subtype_of_core_range embed
  have endHigherPacketP04L675 := mem_closure_iff_seq_limit.mp (hDense old)
  run_tac do
    let names : Array Lean.Name := #[`values, `hValues, `hValuesLim]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L675).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L675_{i}"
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
  choose b hbValue using hValues
  have hb : Tendsto (fun n => core (b n)) atTop (𝓝 old) := by
    have hSame : (fun n => core (b n)) = values := funext hbValue
    have hValuesTendsto : Tendsto values atTop (𝓝 old) := hValuesLim
    simpa only [hSame] using hValuesTendsto
  let T : ℕ → ASDAdjoint.CovariantTensor S.bundle p := fun n q =>
    chi q • originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n) :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth
      S.bundle S.adjoint side region hOpen hRegion f hSource hMap hf hfinv
        chi hChi (hSupport.trans hURegion) (p := p) (b n).val.val (b n).val.property.1
  have hTZero (n : ℕ) : ∀ q ∉ tsupport chi, T n q = 0 := by
    intro q hq
    change chi q • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hq]
    exact zero_smul ℝ
      (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q)
  choose c hc using fun n =>
    actual_source_frames_return_every_same_compact_smooth_native_tensor
      S hFrame hGeom hNu p k (T n) (hT n) (tsupport chi) hCompact (hTZero n)
  let window := sameOriginalWindowNativeJetRestriction S p k (f '' U)
  have hInputLim : Tendsto (fun n => window (embed (b n))) atTop (𝓝 (window old.val)) :=
    window.continuous.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hb)
  have hBound (n : ℕ) : ‖embed (c n)‖ ≤ C * ‖window (embed (b n))‖ :=
    hCoreBound shift hShift f hSource hMap hf hfinv hMetric hTime (b n) (c n) (hc n)
  let addCore := core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  let smulCore := core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  have hEmbedSub (a d : Core) :
      embed (addCore a (smulCore (-1) d)) = embed a - embed d := by
    change ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (addCore a (smulCore (-1) d)) = _
    rw [jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k,
      jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k]
    simp only [embed,neg_one_smul,sub_eq_add_neg]
  have hCoreTensorSub (a d : Core) :
      (addCore a (smulCore (-1) d)).val.val = a.val.val - d.val.val := by
    change (fun q => a.val.val q + (-1 : ℝ) • d.val.val q) = _
    funext q
    simp only [Pi.sub_apply,sub_eq_add_neg]
    exact congrArg (fun t => a.val.val q + t) (neg_one_smul ℝ (d.val.val q))
  have hDiff (n m : ℕ) : ‖embed (c n)-embed (c m)‖ ≤
      C * ‖window (embed (b n))-window (embed (b m))‖ := by
    let bd : Core := addCore (b n) (smulCore (-1) (b m))
    let cd : Core := addCore (c n) (smulCore (-1) (c m))
    have hTensor : cd.val.val = fun q => chi q •
        originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) bd.val.val q := by
      rw [show cd.val.val = (c n).val.val - (c m).val.val from hCoreTensorSub _ _,
        show bd.val.val = (b n).val.val - (b m).val.val from hCoreTensorSub _ _,hc n,hc m]
      funext q
      have hPull := congrFun ((sameActualEndTensorPullbackLinear S side f p).map_sub
        (b n).val.val (b m).val.val) q
      change originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p)
        ((b n).val.val-(b m).val.val) q =
          originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q -
            originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b m).val.val q at hPull
      change chi q • originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q -
          chi q • originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b m).val.val q = _
      exact (smul_sub (chi q)
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q)
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b m).val.val q)).symm.trans
          (congrArg (fun v => chi q • v) hPull.symm)
    have h := hCoreBound shift hShift f hSource hMap hf hfinv hMetric hTime bd cd hTensor
    change ‖embed cd‖ ≤ C * ‖window (embed bd)‖ at h
    have hbd : embed bd = embed (b n)-embed (b m) := hEmbedSub _ _
    have hcd : embed cd = embed (c n)-embed (c m) := hEmbedSub _ _
    rw [hcd,hbd,map_sub] at h
    exact h
  have endHigherPacketP04L741 :=
    same_actual_core_sequence_closes_with_its_given_local_norm_bound S p k c
      (ASDDomains.JetSpace (S.measure.restrict (f '' U)) p k)
      (fun n => window (embed (b n))) (window old.val) C hC hInputLim hBound hDiff
  run_tac do
    let names : Array Lean.Name := #[`high, `hHighLim, `hHighBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L741).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L741_{i}"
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
  have hHighSupport : ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure,
      q ∉ tsupport chi → high.val j q = 0 := by
    apply same_original_native_core_limit_retains_every_supported_slot
      S p k (tsupport chi) (isClosed_tsupport chi).measurableSet c high hHighLim
    intro n j q hq
    have hZero : ∀ y ∉ tsupport chi, (c n).val.val y = 0 := by
      intro y hy
      rw [hc n]
      exact hTZero n y hy
    exact actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (c n).val.val (tsupport chi) (isClosed_tsupport chi) hZero j.val q hq
  have hUSource : U ⊆ f.source := by simpa only [hSource] using hURegion
  have endHigherPacketP04L758 :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric U hU hUSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hMeasure, `hG]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP04L758).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P04L758_{i}"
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
  let pull := fun x : Native => Lp.compMeasurePreserving g hMeasure
    (restrictLp S.measure (f '' U) (x.val (0 : Fin (k+1))))
  have hPull : Continuous pull :=
    (Lp.isometry_compMeasurePreserving hMeasure).continuous.comp
      ((restrictLp S.measure (f '' U)).continuous.comp
        ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).comp continuous_subtype_val))
  have hPullLim : Tendsto (fun n => pull (core (b n))) atTop (𝓝 (pull old)) :=
    (hPull.tendsto old).comp hb
  have hPullRead (x : Native) : (fun q => pull x q) =ᵐ[S.measure.restrict U]
      fun q => x.val 0 (f q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (restrictLp S.measure (f '' U) (x.val 0)) hMeasure,
      hMeasure.quasiMeasurePreserving.ae (restrictLp_read (f '' U) (x.val 0)),hG]
      with q hComp hRestrict hGq
    exact hComp.trans (hRestrict.trans (congrArg _ hGq))
  let native := fun n => embed (c n) (0 : Fin (k+1))
  have hProjection : Continuous (fun z : ASDDomains.JetSpace S.measure p k =>
      z (0 : Fin (k+1))) := PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hNativeLim : Tendsto native atTop (𝓝 (high.val (0 : Fin (k+1)))) :=
    hProjection.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hHighLim)
  have hNativeRead (d : Core) : (fun q => embed d (0 : Fin (k+1)) q) =ᵐ[S.measure]
      fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (d.val.val q) := by
    have hJetRead : (fun q => embed d (0 : Fin (k+1)) q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) d.val.val 0 :=
      (d.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    filter_upwards [hJetRead] with q hq
    exact hq.trans (actual_original_native_zero_jet_readout S p d.val.val q)
  let E := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  let ret : P → E →L[ℝ] E := fun q => chi q • sameActualNativePointTimeRead S side f p q
  have hCompare (n : ℕ) : (fun q => native n q) =ᵐ[S.measure.restrict U]
      fun q => ret q (pull (core (b n)) q) := by
    filter_upwards [ae_restrict_of_ae (hNativeRead (c n)),hPullRead (core (b n)),
      hMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae (hNativeRead (b n))),hG]
      with q hcq hw hbq hg
    rw [hg] at hbq
    change native n q = _ at hcq
    rw [hcq,hc n]
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis
        (chi q • originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q) = _
    rw [map_smul]
    change chi q • _ = chi q • sameActualNativePointTimeRead S side f p q (pull (core (b n)) q)
    have hInputRead : pull (core (b n)) q =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis ((b n).val.val (f q)) :=
      hw.trans hbq
    exact congrArg (fun v => chi q • v)
      ((same_actual_native_point_time_read_has_its_literal_tensor_value
        S side f p (b n).val.val q).symm.trans
          (congrArg (sameActualNativePointTimeRead S side f p q) hInputRead.symm))
  have hIdentity : Measure.QuasiMeasurePreserving (id : P → P)
      (S.measure.restrict U) S.measure := by
    refine ⟨measurable_id,?_⟩
    rw [Measure.map_id]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hLocalIdentity : Measure.QuasiMeasurePreserving (id : P → P)
      (S.measure.restrict U) (S.measure.restrict U) := by
    refine ⟨measurable_id,?_⟩
    rw [Measure.map_id]
  have hLocal := ae_eq_from_two_lp_limits hIdentity hLocalIdentity id (fun q v => ret q v)
    continuous_id (fun q => (ret q).continuous) hNativeLim hPullLim hCompare
  have hInside : (fun q => high.val 0 q) =ᵐ[S.measure.restrict U]
      fun q => chi q • sameActualNativePointTimeRead S side f p q (old.val 0 (f q)) := by
    filter_upwards [hLocal,hPullRead old] with q hq hp
    change high.val 0 q = ret q (pull old q) at hq
    rw [hp] at hq
    exact hq
  refine ⟨high,?_,hHighSupport,hHighBound⟩
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hInside,hHighSupport 0]
    with q hInsideQ hOutsideQ
  by_cases hq : q ∈ U
  · exact hInsideQ hq
  · have hqChi : q ∉ tsupport chi := fun h => hq (hSupport h)
    rw [hOutsideQ hqChi,image_eq_zero_of_notMem_tsupport hqChi,zero_smul]

#print axioms same_fixed_compact_regular_cutoff_returns_each_actual_time_pullback_to_its_original_native_space

end Pro002V004.OriginalRegularEndNativeCarriers
end
end EndHigherProofUnit4
