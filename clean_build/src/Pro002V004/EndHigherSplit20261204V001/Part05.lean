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
import Pro002V004.EndHigherSplit20261204V001.Part04

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit5

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDMeasuredPRO002AllRankActualEndShift
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open Pro002V004.OriginalEndFixedAxisNativeCarrier
open Pro002V004.OriginalEndShiftWindowMeasure
open Pro002V004.OriginalRegularEndNativeCarriers
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 250000

namespace Pro002V004.OriginalEndFixedAxisTimeCarrier
universe u
abbrev V := Model 4

/-- The finite collection of actual weak words has one energy bound.  The
constant depends on the fixed order and fixed read bound, before any shifted
native input is selected. -/
private theorem same_finite_word_sum_has_its_uniform_square_energy_bound
    (k : ℕ) (D E : ℝ) (hD : 0 < D) (hE : 0 ≤ E)
    (a : List (Fin 4) → ℝ) (ha : ∀ word, 0 ≤ a word)
    (hWord : ∀ word, word.length ≤ k → a word ^ 2 ≤ D * E) :
    (∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,a (List.ofFn i)) ^ 2 ≤
      ((1+∑ j : Fin (k+1),(Fintype.card (Fin j.val → Fin 4) : ℝ))*(D+1)) ^ 2 * E := by
  let N : ℝ := ∑ j : Fin (k+1),(Fintype.card (Fin j.val → Fin 4) : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hDsq : D ≤ (D+1)^2 := by nlinarith [sq_nonneg D]
  have hSingle (word : List (Fin 4)) (hw : word.length ≤ k) :
      a word ≤ (D+1)*Real.sqrt E := by
    apply (sq_le_sq₀ (ha word) (mul_nonneg (by linarith) (Real.sqrt_nonneg E))).mp
    calc
      a word ^ 2 ≤ D*E := hWord word hw
      _ ≤ (D+1)^2*E := mul_le_mul_of_nonneg_right hDsq hE
      _ = ((D+1)*Real.sqrt E)^2 := by rw [mul_pow,Real.sq_sqrt hE]
  have hSum : (∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,a (List.ofFn i)) ≤
      ((1+N)*(D+1))*Real.sqrt E := by
    calc
      _ ≤ ∑ j : Fin (k+1),∑ _i : Fin j.val → Fin 4,(D+1)*Real.sqrt E := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.sum_le_sum (fun i _ =>
          hSingle (List.ofFn i) (by simpa using Nat.le_of_lt_succ j.isLt))
      _ = N*((D+1)*Real.sqrt E) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,Finset.sum_mul]
      _ ≤ (1+N)*((D+1)*Real.sqrt E) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (by linarith) (Real.sqrt_nonneg E))
      _ = _ := by ring
  have hSumNonneg : 0 ≤ ∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,a (List.ofFn i) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ha _))
  have hSquare := (sq_le_sq₀ hSumNonneg
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg E))).mpr hSum
  simpa only [mul_pow,Real.sq_sqrt hE,N] using hSquare

/-- On one fixed actual axis cell the original shifted native fields
return to the original native completion.  The weak reads are obtained by
calling the actual all-rank end-shift provider, with its constant chosen
before the shift.  The returned carrier therefore has a uniform bound by
only the native energy on the image of the fixed window. -/
theorem same_fixed_axis_cutoff_returns_each_actual_time_pullback_to_its_original_native_space
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ side,IsOpen (region side)) →
      (∀ side q,q ∈ region side ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz=q) →
      (∀ side (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime side (ASDGeometry.endPoint G side z hz)=z.2.val) →
    ∀ (side : Bool) (chart : Completion.Surface disk) (q0 : P),
      let C := S.atlas.charts chart
      let U := ASDGeometry.uniformizingSource G nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := G) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let center := C.chart.chart.symm (Completion.surfaceMap disk chart)
      let ec := originalComplementAdaptedChart G C.chart q0
    ∀ (O : Set P),IsOpen O → O ⊆ region side ∩ ec.target →
    ∀ (R : ℝ),0 < R → Metric.closedBall center R ⊆ U →
      (∀ z : Z,z.val ∈ Metric.closedBall center R → pc z ∈ O) →
    ∀ (psi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi →
      tsupport psi ⊆ region side → (∀ q ∈ O,psi q=1) →
    ∀ (chi : P → ℝ),Continuous chi →
      tsupport chi ⊆ Subtype.val ⁻¹'
        (ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R) →
    ∀ (ci : V → ℝ),ContDiff ℝ ∞ ci → HasCompactSupport ci →
      tsupport ci ⊆ Metric.ball center R →
      (∀ (j : ℤ) z,z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z)=ci z) →
      (∀ z : Z,ci z.val=chi (pc z)) →
    ∀ p k : ℕ,
      ∃ Cbound : ℝ,0 < Cbound ∧
      ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
        f.source=region side → MapsTo f (region side) (region side) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ region side,∀ v w : TangentSpace (𝓡 4) q,
          S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
        (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
            (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
      ∀ old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
        ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
          ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi q : ℝ) ^ (2 : ℕ)) •
            sameActualNativePointTimeRead S side f p q (old.val 0 (f q))) ∧
          (∀ j : Fin (k+1),∀ᵐ q ∂S.measure,
            q.val ∉ ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R →
              high.val j q=0) ∧
          ‖high.val‖ ^ 2 ≤ Cbound ^ 2 * ∑ j : Fin (k+1),
            ∫ q in f '' O,‖old.val j q‖ ^ 2 ∂S.measure := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular region readTime hOpen hRegion hRead side chart q0 C U Z pc center ec
    O hO hOInside R hR hRU hCoverO psi hPsi hPsiSupport hPsiOne
    chi hChi hChiSupport ci hCi hCiCompact hCiSupport hCiDeck hCiPhysical p k
  let W := Metric.ball center R
  have hCompact : IsCompact (closure W) :=
    (isCompact_closedBall center R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hWU : closure W ⊆ U := Metric.closure_ball_subset_closedBall.trans hRU
  have hWO (z : Z) (hz : z.val ∈ closure W) : pc z ∈ O :=
    hCoverO z (Metric.closure_ball_subset_closedBall hz)
  have endHigherPacketP05L201 :=
    same_actual_end_shift_reads_every_original_native_rank_and_order
      S hGeom isR hRegular hFrame region readTime hOpen hRegion hRead hNu side chart q0
        O W hO hOInside Metric.isOpen_ball hCompact hWU hWO p k
  let D : ℝ := endHigherPacketP05L201.choose
  have hD : 0 < D := endHigherPacketP05L201.choose_spec.1
  have hShiftRead := endHigherPacketP05L201.choose_spec.2
  have endHigherPacketP05L205 :=
    same_fixed_axis_cutoff_returns_all_original_weak_fields_with_one_native_bound
      S hFrame hNu hGeom hP chart p k R hR hRU
        chi hChi hChiSupport ci hCi hCiCompact hCiSupport hCiDeck hCiPhysical
  let Cnative : ℝ := endHigherPacketP05L205.choose
  have hCnative : 0 < Cnative := endHigherPacketP05L205.choose_spec.1
  have hNative := endHigherPacketP05L205.choose_spec.2
  let B : ℝ := (1+∑ j : Fin (k+1),(Fintype.card (Fin j.val → Fin 4) : ℝ))*(D+1)
  have hB : 0 < B := by
    dsimp only [B]
    apply mul_pos
    · have := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin (k+1)))) =>
        (Nat.cast_nonneg (Fintype.card (Fin j.val → Fin 4)) :
          (0 : ℝ) ≤ Fintype.card (Fin j.val → Fin 4)))
      linarith
    · linarith
  refine ⟨Cnative*B,mul_pos hCnative hB,?_⟩
  intro shift hShift f hSource hMap hf hfinv hMetric hTime old
  have hMetricSource : ∀ q ∈ f.source,∀ v w : TangentSpace (𝓡 4) q,
      S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w) := by
    simpa only [hSource] using hMetric
  have endHigherAndPacketP05L230 :=
    same_literal_end_time_translation_has_its_actual_tail_and_window_measure
      S hGeom side (region side) (hOpen side) (hRegion side) (readTime side)
        (hRead side) shift hShift f hSource hf hMetric hTime
  have hTarget := endHigherAndPacketP05L230.1
  have hWindow := endHigherAndPacketP05L230.2
  have hORegion : O ⊆ region side := fun _ h => (hOInside h).1
  have endHigherPacketP05L229 :=
    hShiftRead shift hShift f hSource hTarget hf hfinv hMetric hTime (hWindow O hO hORegion)
  run_tac do
    let names : Array Lean.Name := #[`Change, `hChange, `hReads]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP05L229).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P05L229_{i}"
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
  let X := originalNativeSobolevSubmodule S p k
  have hX : (X : Set (ASDDomains.JetSpace S.measure p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have endHigherPacketP05L236 := hReads X hX
  run_tac do
    let names : Array Lean.Name := #[`read, `hZero, `hBound, `_hCore, `hWeak, `_hPhysical]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP05L236).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P05L236_{i}"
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
  let x : X := ⟨old.val,
    Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure p k) => old.val ∈ A) hX)
      old.property⟩
  let jets := fun word => read word x
  have hJetsWeak : OrderedWeakJets W k jets := by
    intro word i hw v hv hc hs
    exact hWeak x word i hw v ⟨hv,hc,hs⟩
  let original : ASDAdjoint.CovariantTensor S.bundle p := fun q =>
    pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q p (old.val 0 q)
  have hOriginal (q : P) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (original q)=old.val 0 q :=
    readout_pointTensor S.bundle S.adjoint S.metricData.metric q p (old.val 0 q)
  let pulled := originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) original
  have hPull (q : P) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (pulled q)=
          sameActualNativePointTimeRead S side f p q (old.val 0 (f q)) := by
    rw [←hOriginal (f q)]
    exact (same_actual_native_point_time_read_has_its_literal_tensor_value
      S side f p original q).symm
  have hJetsZero : (fun z => jets [] z) =ᵐ[(volume : Measure V).restrict W]
      fun z => fullTensorCoefficients p
        (actualOriginalNativeTensorRawCoverRead S.bundle C p pulled z) := by
    apply same_original_full_cover_weighted_zero_read_equality_is_flat_equality
      S hNu chart W Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hRU)
    filter_upwards [hZero x,ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.preimage measurable_subtype_coe)] with z hz hzW
    change jets [] z.val = _
    rw [hz]
    have h := hChange z hzW original
    change Change z (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric (f (pc z)) ASDDomains.coefficientBasis (original (f (pc z)))) = _ at h
    have hOld := (congrArg (Change z) (hOriginal (f (pc z)))).symm.trans h
    refine hOld.trans ?_
    apply PiLp.ext
    intro i
    simp only [fullTensorCoefficients,WithLp.ofLp_toLp]
    rw [actual_original_native_tensor_raw_cover_read_apply]
  have endHigherPacketP05L274 :=
    same_actual_time_pullback_has_its_original_window_zero_L2_carrier
      S hFrame hGeom side (region side) (hOpen side) (hRegion side)
        f hSource hMap hf hfinv hMetricSource O hO hORegion
          psi hPsi hPsiSupport hPsiOne p k old
  run_tac do
    let names : Array Lean.Name := #[`low, `hLow, `_hLowNorm]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP05L274).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P05L274_{i}"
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
  have hPhysO : Subtype.val ⁻¹'
      (ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R) ⊆ O := by
    intro q hq
    obtain ⟨z,hz,hzq⟩ := hq
    have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) nu C.chart := by
      refine ⟨hRU hz,?_⟩
      rw [hzq]
      exact q.property
    have hSame : pc ⟨z,hzOff⟩=q := Subtype.ext hzq
    simpa only [hSame] using hCoverO ⟨z,hzOff⟩ hz
  have hPulledLow :
      (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (pulled q))
        =ᵐ[S.measure.restrict (Subtype.val ⁻¹'
          (ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R))]
      fun q => low q := by
    have hOnO :
        (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (pulled q))
          =ᵐ[S.measure.restrict O] fun q => low q := by
      filter_upwards [ae_restrict_of_ae hLow,ae_restrict_mem hO.measurableSet]
        with q hq hqO
      rw [Set.indicator_of_mem hqO] at hq
      rw [hPull]
      exact hq.symm
    exact ae_mono (Measure.restrict_mono hPhysO le_rfl) hOnO
  have endHigherPacketP05L305 :=
    hNative low pulled hPulledLow jets hJetsWeak hJetsZero
  run_tac do
    let names : Array Lean.Name := #[`high, `hHighZero, `hHighSupport, `hHighNorm]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP05L305).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P05L305_{i}"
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
  have hImage : f '' O={q : P | q ∈ region side ∧ 1+shift < readTime side q ∧ f.symm q ∈ O} := by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      have hrSource : r ∈ f.source := by simpa only [hSource] using hORegion hr
      have hqTail : f r ∈ {q : P | q ∈ region side ∧ 1+shift < readTime side q} := by
        rw [←hTarget]
        exact f.map_source hrSource
      exact ⟨hqTail.1,hqTail.2,by simpa only [f.left_inv hrSource] using hr⟩
    · rintro ⟨hq,hqTime,hqO⟩
      have hqt : q ∈ f.target := by rw [hTarget]; exact ⟨hq,hqTime⟩
      exact ⟨f.symm q,hqO,f.right_inv hqt⟩
  let Energy : ℝ := ∑ j : Fin (k+1),∫ q in f '' O,‖old.val j q‖ ^ 2 ∂S.measure
  have hEnergy : 0 ≤ Energy :=
    Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have hWord (word : List (Fin 4)) (hw : word.length ≤ k) :
      ‖jets word‖ ^ 2 ≤ D*Energy := by
    have h := hBound word hw x
    simpa only [jets,x,D,Energy,hImage,Set.mem_setOf_eq,and_assoc] using h
  have hSum := same_finite_word_sum_has_its_uniform_square_energy_bound
    k D Energy hD hEnergy (fun word => ‖jets word‖) (fun _ => norm_nonneg _) hWord
  refine ⟨high,?_,hHighSupport,?_⟩
  · filter_upwards [hHighZero,hLow] with q hh hl
    rw [hh,hl]
    by_cases hq : q ∈ O
    · rw [Set.indicator_of_mem hq]
    · have hqChi : q ∉ tsupport chi := fun h => hq (hPhysO (hChiSupport h))
      rw [image_eq_zero_of_notMem_tsupport hqChi,zero_pow (by decide : 2 ≠ 0),zero_smul,zero_smul]
  · calc
      ‖high.val‖ ^ 2 ≤ (Cnative*∑ j : Fin (k+1),
          ∑ i : Fin j.val → Fin 4,‖jets (List.ofFn i)‖)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCnative.le
          (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))))).mpr hHighNorm
      _ = Cnative^2*(∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,‖jets (List.ofFn i)‖)^2 := mul_pow _ _ _
      _ ≤ Cnative^2*(B^2*Energy) := mul_le_mul_of_nonneg_left hSum (sq_nonneg Cnative)
      _ = (Cnative*B)^2*Energy := by ring

end Pro002V004.OriginalEndFixedAxisTimeCarrier
end
end EndHigherProofUnit5
