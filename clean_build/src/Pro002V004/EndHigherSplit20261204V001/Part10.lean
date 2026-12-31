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
import Pro002V004.EndHigherSplit20261204V001.Part09

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit10

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open Pro002V004.OriginalEndFiniteWindowNativeCarrier
open Pro002V004.OriginalEndNativePullbackComparison
open Pro002V004.OriginalEndNativeReferenceTimeRowsWithoutTargetFrame
open Pro002V004.OriginalCompactPlateauScalarBoundedNativeReturn
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalEndUniformPlateauGain
universe u

/-- The actual fixed compact plateau and its larger native time-return window
supply one high-order estimate for every positive translation of the same
original reference equation.  The high field is already the genuine local
native gain; injectivity of the original zero read identifies its pullback
with the fixed bounded return, preserving the entire native norm. -/
theorem same_fixed_native_return_bounds_each_actual_translated_plateau_solution
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P,0 < S.weight q) →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e,IsOpen (region e)) →
      (∀ e q,q ∈ region e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz=q) →
      (∀ e (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz)=z.2.val) →
    ∀ (side : Bool) (W O : Set (Completion.Ambient disk)),
      IsOpen W → IsOpen O → W ⊆ O → (Subtype.val ⁻¹' O : Set P) ⊆ region side →
    ∀ (beta rho : Completion.Ambient disk → ℝ),
      HasCompactSupport beta → HasCompactSupport rho →
      tsupport beta ⊆ W → tsupport rho ⊆ O →
      (∀ q,0 ≤ beta q ∧ beta q ≤ 1) → (∀ q,0 ≤ rho q ∧ rho q ≤ 1) →
      (∀ q ∈ W,rho q=1) →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => beta q.val) →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => rho q.val) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ContDiffOn ℝ ∞ (fun z => beta (F z)) U ∧
          (∀ (j : ℤ) (z : Model 4),z ∈ U →
            beta (F (ASDAdjoint.deckCoordinates nu j z))=beta (F z))) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ContDiffOn ℝ ∞ (fun z => rho (F z)) U ∧
          (∀ (j : ℤ) (z : Model 4),z ∈ U →
            rho (F (ASDAdjoint.deckCoordinates nu j z))=rho (F z))) →
    ∀ (psi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi →
      tsupport psi ⊆ region side → (∀ q : P,q.val ∈ O → psi q=1) →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1))=
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
      (TY : Set (ASDLinearization.TargetSpace S.measure 1))=
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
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
      ∀ translatedBeta : P → ℝ,(∀ q : P,q.val ∈ O → translatedBeta (f q)=beta q.val) →
      ∀ (old : Native 1 k) (x : SX),
        x.val=actualOriginalJetRestriction S 1 1 k hk old.val →
      ∀ (f0 : Native 0 k) (f2 : Native 2 k),
        (Pref x).val=WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      ∀ high : Native 1 (k+1),
        ((fun q => high.val 0 q) =ᵐ[S.measure]
          fun q => ((translatedBeta q : ℝ) ^ (2 : ℕ)) • old.val 0 q) →
        (∀ j : Fin (k+2),∀ᵐ q ∂S.measure,
          q ∉ f '' (Subtype.val ⁻¹' W : Set P) → high.val j q=0) →
        ‖high.val‖ ^ 2 ≤ Cbound ^ 2 *
          ((∑ j : Fin (k+1),∫ q in f '' (Subtype.val ⁻¹' O : Set P),‖old.val j q‖ ^ 2 ∂S.measure)+
           (∑ j : Fin (k+1),∫ q in f '' (Subtype.val ⁻¹' O : Set P),‖f0.val j q‖ ^ 2 ∂S.measure)+
           (∑ j : Fin (k+1),∫ q in f '' (Subtype.val ⁻¹' O : Set P),‖f2.val j q‖ ^ 2 ∂S.measure)) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Native isR hRegular hWeight hPositive region readTime hOpen hRegion hRead
    side W O hW hO hWO hORegion beta rho hBetaCompact hRhoCompact hBetaW hRhoO
    hBetaRange hRhoRange hRhoOne hBeta hRho hBetaAxis hRhoAxis
    psi hPsi hPsiSupport hPsiOne k hk SX TY hSX hTY Pref hPref
  have hBetaLift (s : Completion.Surface disk) :
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G nu C.chart
      let F := ASDGeometry.uniformizingMap G nu C.chart
      ∃ b : Model 4 → ℝ,ContDiffOn ℝ ∞ b U ∧
        (∀ (j : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu j z)=b z) ∧
        (∀ z : ASDAdjoint.OffAxisSource nu C.chart,b z.val=beta (ASDAdjoint.coverPoint nu C.chart z).val) ∧
        (∀ z ∈ U,F z ∉ tsupport beta → b z=0) := by
    intro C U F
    refine ⟨fun z => beta (F z),(hBetaAxis s).1,(hBetaAxis s).2,?_,?_⟩
    · intro z
      rfl
    · intro z _ hz
      exact image_eq_zero_of_notMem_tsupport hz
  have hRhoLift (s : Completion.Surface disk) :
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G nu C.chart
      let F := ASDGeometry.uniformizingMap G nu C.chart
      ∃ b : Model 4 → ℝ,ContDiffOn ℝ ∞ b U ∧
        (∀ (j : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu j z)=b z) ∧
        (∀ z : ASDAdjoint.OffAxisSource nu C.chart,b z.val=rho (ASDAdjoint.coverPoint nu C.chart z).val) ∧
        (∀ z ∈ U,F z ∉ tsupport rho → b z=0) := by
    intro C U F
    refine ⟨fun z => rho (F z),(hRhoAxis s).1,(hRhoAxis s).2,?_,?_⟩
    · intro z
      rfl
    · intro z _ hz
      exact image_eq_zero_of_notMem_tsupport hz
  have endHigherPacketP10L202 :=
    same_original_compact_plateau_has_one_bounded_native_local_reference_return_from_its_actual_scalar
      S hFrame hNu hGeom hP isR hRegular hWeight hPositive
        (tsupport beta) W hBetaCompact hW hBetaW (fun q : P => beta q.val)
        hBeta (fun q => hBetaRange q.val)
        (fun q hq => image_eq_zero_of_notMem_tsupport hq) hBetaLift k hk SX TY hSX Pref hPref
  run_tac do
    let names : Array Lean.Name := #[`D, `R, `CR, `_hClosed, `hCR, `hD, `hRZero, `_hRNorm, `hRBound, `hUnique]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP10L202).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P10L202_{i}"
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
  have hCarrier (p ell : ℕ) :=
    same_fixed_compact_end_plateau_returns_each_actual_time_pullback
      S hFrame hNu hGeom hP isR hRegular region readTime hOpen hRegion hRead
        side (tsupport rho) O hRhoCompact hO hRhoO hORegion psi hPsi hPsiSupport hPsiOne
        (fun q : P => rho q.val) hRho (fun q => hRhoRange q.val)
        (fun q hq => image_eq_zero_of_notMem_tsupport hq) hRhoLift p ell
  have endHigherPacketP10L214 := hCarrier 1 k
  let C1 : ℝ := endHigherPacketP10L214.choose
  have hC1 : 0 < C1 := endHigherPacketP10L214.choose_spec.1
  have hReturn1 := endHigherPacketP10L214.choose_spec.2
  have endHigherPacketP10L215 := hCarrier 0 k
  let C0 : ℝ := endHigherPacketP10L215.choose
  have hC0 : 0 < C0 := endHigherPacketP10L215.choose_spec.1
  have hReturn0 := endHigherPacketP10L215.choose_spec.2
  have endHigherPacketP10L216 := hCarrier 2 k
  let C2 : ℝ := endHigherPacketP10L216.choose
  have hC2 : 0 < C2 := endHigherPacketP10L216.choose_spec.1
  have hReturn2 := endHigherPacketP10L216.choose_spec.2
  have endHigherPacketP10L217 := hCarrier 1 (k+1)
  let _CH : ℝ := endHigherPacketP10L217.choose
  have _hCH : 0 < _CH := endHigherPacketP10L217.choose_spec.1
  have hReturnHigh := endHigherPacketP10L217.choose_spec.2
  let Cbound := CR*(C1+C0+C2)
  refine ⟨Cbound,mul_pos hCR (add_pos (add_pos hC1 hC0) hC2),?_⟩
  intro shift hShift f hSource hMap hf hfinv hMetric hTime translatedBeta hTranslate
    old x hLow f0 f2 hForcing high hHighZero hHighSupport
  have hMetricSource : ∀ q ∈ f.source,∀ v w : TangentSpace (𝓡 4) q,
      S.metricData.metric.tensor q v w=S.metricData.metric.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w) := by
    simpa only [hSource] using hMetric
  have endHigherPacketP10L226 :=
    hReturn1 shift hShift f hSource hMap hf hfinv hMetric hTime old
  run_tac do
    let names : Array Lean.Name := #[`pulled, `hPulledZero, `_hPulledSupport, `hPulledBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP10L226).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P10L226_{i}"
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
  have endHigherPacketP10L228 :=
    hReturn0 shift hShift f hSource hMap hf hfinv hMetric hTime f0
  run_tac do
    let names : Array Lean.Name := #[`pulled0, `hPulled0Zero, `_hPulled0Support, `hPulled0Bound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP10L228).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P10L228_{i}"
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
  have endHigherPacketP10L230 :=
    hReturn2 shift hShift f hSource hMap hf hfinv hMetric hTime f2
  run_tac do
    let names : Array Lean.Name := #[`pulled2, `hPulled2Zero, `_hPulled2Support, `hPulled2Bound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP10L230).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P10L230_{i}"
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
  have endHigherPacketP10L232 :=
    hReturnHigh shift hShift f hSource hMap hf hfinv hMetric hTime high
  run_tac do
    let names : Array Lean.Name := #[`pulledHigh, `hPulledHighZero, `hPulledHighSupport, `_hPulledHighBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP10L232).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P10L232_{i}"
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
  let N1 := originalNativeSobolevSubmodule S 1 k
  let N0 := originalNativeSobolevSubmodule S 0 k
  let N2 := originalNativeSobolevSubmodule S 2 k
  let High := originalNativeSobolevSubmodule S 1 (k+1)
  let pulledN : N1 := ⟨pulled.val,by
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) => pulled.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)) pulled.property⟩
  let pulled0N : N0 := ⟨pulled0.val,by
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 0 k) => pulled0.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 k)) pulled0.property⟩
  let pulled2N : N2 := ⟨pulled2.val,by
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 2 k) => pulled2.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k)) pulled2.property⟩
  let highN : High := ⟨pulledHigh.val,by
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) => pulledHigh.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1))) pulledHigh.property⟩
  let pulledX : SX := ⟨actualOriginalJetRestriction S 1 1 k hk pulled.val,by
    apply Eq.mpr (congrArg (fun A : Set (ASDLinearization.SourceSpace S.measure 1) =>
      actualOriginalJetRestriction S 1 1 k hk pulled.val ∈ A) hSX)
    exact actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk pulled.val pulled.property⟩
  let V : Set P := Subtype.val ⁻¹' W
  let U : Set P := Subtype.val ⁻¹' O
  have hV : IsOpen V := hW.preimage continuous_subtype_val
  have hU : IsOpen U := hO.preimage continuous_subtype_val
  have hVU : V ⊆ U := fun _ hq => hWO hq
  have hVRegion : V ⊆ region side := fun _ hq => hORegion (hVU hq)
  have hLocal (p ell : ℕ) (a b : Native p ell)
      (hZero : (fun q => a.val 0 q) =ᵐ[S.measure] fun q => ((rho q.val : ℝ) ^ (2 : ℕ)) •
        sameActualNativePointTimeRead S side f p q (b.val 0 (f q))) :
      (fun q => a.val 0 q) =ᵐ[S.measure.restrict V]
        fun q => sameActualNativePointTimeRead S side f p q (b.val 0 (f q)) := by
    filter_upwards [ae_restrict_of_ae hZero,ae_restrict_mem hV.measurableSet] with q hq hqV
    simpa only [hRhoOne q.val hqV,one_pow,one_smul] using hq
  have hPulledForcing :=
    same_actual_time_native_carriers_satisfy_the_original_local_reference_equation_without_target_frame
      S hGeom (by exact_mod_cast hNu) isR hRegular region hOpen hRegion SX TY hTY Pref hPref
        side shift hShift f hSource hMap hf hfinv hMetricSource hTime V hV hVRegion
        k hk old pulled x pulledX hLow rfl f0 pulled0 f2 pulled2 hForcing
        (hLocal 1 k pulled old hPulledZero) (hLocal 0 k pulled0 f0 hPulled0Zero)
        (hLocal 2 k pulled2 f2 hPulled2Zero)
  let data : N1 × (N0 × N2) := (pulledN,pulled0N,pulled2N)
  have hData : data ∈ D := (hD data).mpr ⟨pulledX,rfl,hPulledForcing⟩
  let z : D := ⟨data,hData⟩
  have hComparison := same_actual_time_pullbacks_keep_the_original_cutoff_square_relation
    S hGeom side f hf hMetricSource U hU (by simpa only [hSource] using hORegion)
      1 k (k+1) (fun q : P => rho q.val) (fun q : P => beta q.val) translatedBeta
      (fun q hq => image_eq_zero_of_notMem_tsupport (fun hs => hq (hRhoO hs)))
      (fun q hq => image_eq_zero_of_notMem_tsupport (fun hs => hq (hWO (hBetaW hs))))
      hTranslate old pulled high pulledHigh hHighZero hPulledZero hPulledHighZero
  have hUniqueHigh : highN=R z := hUnique z highN hComparison
  have hNormSame : ‖pulledHigh.val‖=‖high.val‖ :=
    same_native_plateau_pullback_preserves_every_supported_native_norm
      S hGeom side (region side) (hOpen side) (hRegion side) shift hShift f
        hSource hMap hf hfinv hMetricSource hTime 1 (k+1) U V hU hORegion hVU
        (fun q : P => rho q.val) (fun q hq => hRhoOne q.val hq)
        pulledHigh high hPulledHighZero hPulledHighSupport hHighSupport
  have hHighBound : ‖high.val‖ ≤ CR*(‖pulled.val‖+‖pulled0.val‖+‖pulled2.val‖) := by
    rw [← hNormSame]
    change ‖highN‖ ≤ _
    rw [hUniqueHigh]
    exact hRBound z
  let E1 := ∑ j : Fin (k+1),∫ q in f '' U,‖old.val j q‖ ^ 2 ∂S.measure
  let E0 := ∑ j : Fin (k+1),∫ q in f '' U,‖f0.val j q‖ ^ 2 ∂S.measure
  let E2 := ∑ j : Fin (k+1),∫ q in f '' U,‖f2.val j q‖ ^ 2 ∂S.measure
  have hE1 : 0 ≤ E1 := Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg _))
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg _))
  have hE2 : 0 ≤ E2 := Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg _))
  let E := E1+E0+E2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hBound (v c e : ℝ) (hv : 0 ≤ v) (hc : 0 ≤ c) (he : e ≤ E)
      (h : v^2 ≤ c^2*e) : v ≤ c*Real.sqrt E := by
    apply (sq_le_sq₀ hv (mul_nonneg hc (Real.sqrt_nonneg E))).mp
    calc
      v^2 ≤ c^2*e := h
      _ ≤ c^2*E := mul_le_mul_of_nonneg_left he (sq_nonneg c)
      _ = (c*Real.sqrt E)^2 := by rw [mul_pow,Real.sq_sqrt hE]
  have hP1 := hBound ‖pulled.val‖ C1 E1 (norm_nonneg _) hC1.le (by dsimp [E]; linarith) hPulledBound
  have hP0 := hBound ‖pulled0.val‖ C0 E0 (norm_nonneg _) hC0.le (by dsimp [E]; linarith) hPulled0Bound
  have hP2 := hBound ‖pulled2.val‖ C2 E2 (norm_nonneg _) hC2.le (by dsimp [E]; linarith) hPulled2Bound
  have hNormBound : ‖high.val‖ ≤ Cbound*Real.sqrt E := by
    calc
      ‖high.val‖ ≤ CR*(‖pulled.val‖+‖pulled0.val‖+‖pulled2.val‖) := hHighBound
      _ ≤ CR*(C1*Real.sqrt E+C0*Real.sqrt E+C2*Real.sqrt E) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hP1 hP0) hP2) hCR.le
      _ = Cbound*Real.sqrt E := by dsimp [Cbound]; ring
  have hSquare := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCR.le (by positivity)) (Real.sqrt_nonneg E))).mpr hNormBound
  change ‖high.val‖ ^ 2 ≤ Cbound ^ 2 * E
  simpa only [Cbound,mul_pow,Real.sq_sqrt hE] using hSquare

#print axioms same_fixed_native_return_bounds_each_actual_translated_plateau_solution

end Pro002V004.OriginalEndUniformPlateauGain
end
end EndHigherProofUnit10
