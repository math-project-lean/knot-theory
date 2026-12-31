import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import Pro002V004.OriginalActualBodyHigherAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosureAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomTensorFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
import Pro002V004.OriginalHigherNativeClosedGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002WeightContract
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Pro002V004.CompactSplit20261204V001.Part04

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit2
section OrdinaryLocalProofUnit4
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryCompactCellRefinement
open OriginalASDMeasuredPRO002ActualOrdinaryRetainedBallCells
open OriginalASDMeasuredPRO002OrdinaryLocalNativeSolutionGain
open OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalCompactReferenceGain
universe u

/-- An actual retained ordinary ball, now recording that its whole
physical image lies in the given original open region. -/
def RetainedInverseSmallBallInside
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (delta : ℝ)
    (W : Set (ASDGeometry.Complement S.completion))
    (anchor : ASDGeometry.Complement S.completion)
    (L : Model 4 ≃L[ℝ] Model 4) (radius : ℝ) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let e := extChartAt (𝓡 4) anchor
  let coord := fun z : Model 4 => e anchor+L z
  let qMap := fun z : Model 4 => e.symm (coord z)
  let dir := fun (z : Model 4) (i : Fin 4) =>
    mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
  let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
  let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i
  let Uhat := Metric.ball (0 : Model 4) radius
  0 < radius ∧ IsCompact (closure Uhat) ∧
    closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor ∧
    closure Uhat ⊆ physicalOpenBox ∧
    (∀ z ∈ closure Uhat,(gram z).PosDef ∧
      (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
        (frameMat z).det = Real.sqrt (gram z).det) ∧
    (∀ z ∈ Uhat,coord z ∈ e.target) ∧ (∀ z ∈ Uhat,qMap z ∈ W)

/-- Shrinking the genuine retained ball to an actual physical open
neighborhood preserves its same affine frame, exact orientation and
inverse-metric bound. -/
theorem same_original_point_has_its_inverse_small_ball_inside_the_given_open_region
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (delta : ℝ) (hDelta : 0 < delta)
    (W : Set (ASDGeometry.Complement S.completion)) (hW : IsOpen W)
    (anchor : ASDGeometry.Complement S.completion) (hAnchor : anchor ∈ W) :
    ∃ (L : Model 4 ≃L[ℝ] Model 4) (radius : ℝ),
      RetainedInverseSmallBallInside S delta W anchor L radius := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have compactPacketP05L112 :=
    same_original_ordinary_point_supplies_its_retained_inverse_small_ball
      S hGeom anchor delta hDelta
  -- BEGIN SAME_PACKET_CANDIDATE P05L112
  run_tac do
    let names : Array Lean.Name := #[`L, `hCenter, `_hGramZero, `R, `hR, `hOpen, `hZero, `hCompact, `hChart, `hBox, `_hSmooth, `hTarget, `hMetric]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP05L112).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P05L112_{i}"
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
  -- END SAME_PACKET_CANDIDATE P05L112
  let e := extChartAt (𝓡 4) anchor
  let coord := fun z : Model 4 => e anchor+L z
  let qMap := fun z : Model 4 => e.symm (coord z)
  let Uhat := Metric.ball (0 : Model 4) R
  have hMapCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) anchor).comp
      (continuous_const.add L.continuous).continuousOn hTarget
  have hLocalOpen : IsOpen (Uhat ∩ qMap ⁻¹' W) :=
    hMapCont.isOpen_inter_preimage hOpen hW
  have hLocalZero : (0 : Model 4) ∈ Uhat ∩ qMap ⁻¹' W := by
    refine ⟨hZero,?_⟩
    change qMap 0 ∈ W
    rw [show qMap 0 = anchor from hCenter]
    exact hAnchor
  obtain ⟨eps,hEps,hBall⟩ := Metric.mem_nhds_iff.mp (hLocalOpen.mem_nhds hLocalZero)
  let radius := eps/2
  have hRadius : 0 < radius := by dsimp only [radius]; linarith
  have hClosedLocal : Metric.closedBall (0 : Model 4) radius ⊆ Uhat ∩ qMap ⁻¹' W := by
    intro z hz
    apply hBall
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (by dsimp only [radius]; linarith))
  have hClosureOld : closure (Metric.ball (0 : Model 4) radius) ⊆ closure Uhat :=
    Metric.closure_ball_subset_closedBall.trans
      ((hClosedLocal.trans Set.inter_subset_left).trans subset_closure)
  refine ⟨L,radius,hRadius,?_,hClosureOld.trans hChart,hClosureOld.trans hBox,?_,?_,?_⟩
  · exact (isCompact_closedBall (0 : Model 4) radius).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  · intro z hz
    have h := hMetric z (Metric.ball_subset_closedBall
      (hClosedLocal (Metric.closure_ball_subset_closedBall hz)).1)
    exact ⟨h.1,(fun i j => (h.2.2.1 i j).le),h.2.2.2⟩
  · intro z hz
    exact hTarget z (hClosedLocal (Metric.ball_subset_closedBall hz)).1
  · intro z hz
    exact (hClosedLocal (Metric.ball_subset_closedBall hz)).2

/-- The literal original reference equation on any actual open W raises
the same native solution on every genuine smooth compact chi supported
inside W. Each enlarged analytic ball is selected inside W before finite
refinement, so no equation outside the carrier plateau is used. -/
theorem same_original_local_reference_equation_lifts_every_compact_regular_cutoff
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : nu ≠ 0) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P,0 < S.weight q) →
    ∀ (W : Set P),IsOpen W →
    ∀ (chi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
      HasCompactSupport chi → tsupport chi ⊆ W →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)) (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
          (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
        fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q)) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi q : ℝ) ^ (2 : ℕ)) • old.val 0 q) ∧
      (∀ j : Fin (k+2),∀ᵐ q ∂S.measure,q ∉ tsupport chi → high.val j q = 0) := by
  classical
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro hWeight hPositive W hW chi hChi hCompact hChiW k hk SX TY Pref hPref
    old x hLow f0 f2 hForcing
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  have compactPacketP05L205 :=
    same_local_original_ordinary_reference_equation_lifts_its_given_native_solution_one_order
      S hFrame hGeom hNu hWeight hPositive
  -- BEGIN SAME_PACKET_CANDIDATE P05L205
  run_tac do
    let names : Array Lean.Name := #[`delta, `hDelta, `_hDelta16, `hGain]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP05L205).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P05L205_{i}"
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
  -- END SAME_PACKET_CANDIDATE P05L205
  let Sites := ↥(tsupport chi)
  have hAll (a : Sites) : ∃ (L : Model 4 ≃L[ℝ] Model 4) (radius : ℝ),
      RetainedInverseSmallBallInside S delta W a.val L radius :=
    same_original_point_has_its_inverse_small_ball_inside_the_given_open_region
      S hGeom delta hDelta W hW a.val (hChiW a.property)
  choose L radius hCell using hAll
  let Uhat := fun a : Sites => Metric.ball (0 : Model 4) (radius a)
  have hNeighborhood (a : Sites) : ∃ (O Kc : Set (Model 4)) (V : Set P),
      IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
      IsCompact Kc ∧ Kc ⊆ O ∧ IsOpen V ∧ a.val ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ (fun z : Model 4 => (extChartAt (𝓡 4) a.val).symm
        ((extChartAt (𝓡 4) a.val) a.val+L a z)) '' Kc := by
    obtain ⟨hr,_hc,_hChart,_hBox,_hMetric,hTarget,_hMapW⟩ := hCell a
    exact same_actual_ordinary_cell_has_a_smaller_compact_physical_neighborhood
      S.completion a.val (L a) (Uhat a) Metric.isOpen_ball
        (Metric.mem_ball_self hr) hTarget
  choose O Kc V hO hCO hOU hKc hKO hV haV hCV hVImage using hNeighborhood
  have hCover : tsupport chi ⊆ ⋃ a : Sites,V a := by
    intro p hp
    exact mem_iUnion_of_mem (⟨p,hp⟩ : Sites) (haV ⟨p,hp⟩)
  have compactPacketP05L228 := hCompact.elim_finite_subcover V hV hCover
  -- BEGIN SAME_PACKET_CANDIDATE P05L228
  run_tac do
    let names : Array Lean.Name := #[`sites, `hSites]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP05L228).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P05L228_{i}"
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
  -- END SAME_PACKET_CANDIDATE P05L228
  let q := sites.card
  let selected : Fin q → Sites := fun i => (sites.equivFin.symm i).1
  have hFiniteCover : tsupport chi ⊆ ⋃ i : Fin q,V (selected i) := by
    intro p hp
    obtain ⟨a,ha,hpV⟩ := mem_iUnion₂.mp (hSites hp)
    let i : Fin q := sites.equivFin ⟨a,ha⟩
    have hSelected : selected i = a := by simp [selected,i]
    exact mem_iUnion_of_mem i (hSelected.symm ▸ hpV)
  have compactPacketP05L237 := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 4) hCompact.isClosed (fun i : Fin q => V (selected i))
      (fun i => hV (selected i)) hFiniteCover
  -- BEGIN SAME_PACKET_CANDIDATE P05L237
  run_tac do
    let names : Array Lean.Name := #[`partition, `hPartitionSub]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP05L237).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P05L237_{i}"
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
  -- END SAME_PACKET_CANDIDATE P05L237
  let rho := fun (i : Fin q) (p : P) => partition i p
  have hRho (i : Fin q) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (rho i) ∧ HasCompactSupport (rho i) ∧
        ∀ p : P,0 ≤ rho i p := by
    have hc : HasCompactSupport (rho i) :=
      (hCV (selected i)).of_isClosed_subset isClosed_closure
        ((hPartitionSub i).trans subset_closure)
    exact ⟨(partition i).contMDiff,hc,fun p => partition.nonneg i p⟩
  have hPartition (p : P) (hp : p ∈ tsupport chi) : ∑ i : Fin q,rho i p = 1 := by
    simpa only [rho,finsum_eq_sum_of_fintype] using partition.sum_eq_one hp
  let D := fun p : P => (∑ i : Fin q,(rho i p)^2)+(1-∑ i : Fin q,rho i p)^2
  let lam := fun (i : Fin q) (p : P) => rho i p / Real.sqrt (D p)
  have compactAndP05L411 :=
    same_actual_finite_scalar_refinement_preserves_the_given_cutoff_square
      (𝓡 4) q rho hRho
  have hD : ∀ p : P, 0 < D p := compactAndP05L411.1
  have hLam := compactAndP05L411.2.1
  have _hSquareUnitCutoffs := compactAndP05L411.2.2
  let psi := fun (i : Fin q) (p : P) => chi p * lam i p
  have hPsiSmooth (i : Fin q) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (psi i) :=
    hChi.mul (hLam i).1
  have hPsiChi (i : Fin q) : tsupport (psi i) ⊆ tsupport chi :=
    tsupport_mul_subset_left
  have hPsiRho (i : Fin q) : tsupport (psi i) ⊆ tsupport (rho i) :=
    tsupport_mul_subset_right.trans (hLam i).2.2.1
  have hLamSquare (p : P) (hp : p ∈ tsupport chi) :
      ∑ i : Fin q,(lam i p)^2 = 1 := by
    have hDExact : D p = ∑ i : Fin q,(rho i p)^2 := by
      dsimp only [D]
      rw [hPartition p hp]
      ring
    dsimp only [lam]
    simp only [div_pow,Real.sq_sqrt (hD p).le]
    rw [← Finset.sum_div,← hDExact,div_self (hD p).ne']
  have hPsiSquare (p : P) : ∑ i : Fin q,(psi i p)^2 = (chi p)^2 := by
    by_cases hp : p ∈ tsupport chi
    · change ∑ i : Fin q,(chi p * lam i p)^2 = (chi p)^2
      simp only [mul_pow]
      rw [← Finset.mul_sum,hLamSquare p hp,mul_one]
    · have hz : chi p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp only [psi,hz,zero_mul,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero]
  have hEach (i : Fin q) :
      ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
        ((fun p => high.val 0 p) =ᵐ[S.measure] fun p => ((psi i p : ℝ) ^ (2 : ℕ)) • old.val 0 p) ∧
        (∀ j : Fin (k+2),∀ᵐ p ∂S.measure,p ∉ tsupport (psi i) → high.val j p = 0) := by
    let a := selected i
    let e := extChartAt (𝓡 4) a.val
    let coord := fun z : Model 4 => e a.val+L a z
    let qMap := fun z : Model 4 => e.symm (coord z)
    obtain ⟨hRadius,hCompactU,hChartU,hBoxU,hMetric,hTarget,hMapW⟩ := hCell a
    have hKcBall : Kc a ⊆ Metric.ball (0 : Model 4) (radius a) :=
      (hKO a).trans (subset_closure.trans (hOU a))
    have compactPacketP05L290 :=
      same_retained_compact_cell_fits_two_smaller_concentric_balls
        (radius a) hRadius (Kc a) (hKc a) hKcBall
    -- BEGIN SAME_PACKET_CANDIDATE P05L290
    run_tac do
      let names : Array Lean.Name := #[`r, `R, `hr, `hrR, `_hRRadius, `hKcr, `hRU]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP05L290).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"compact_tail_P05L290_{i}"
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
    -- END SAME_PACKET_CANDIDATE P05L290
    have hPsiQ : tsupport (psi i) ⊆ qMap '' Kc a :=
      (hPsiRho i).trans ((hPartitionSub i).trans
        (subset_closure.trans (hVImage a)))
    have hPhysicalInside : e.source ∩ e ⁻¹' (coord '' Metric.ball (0 : Model 4) R) ⊆ W := by
      intro p hp
      obtain ⟨z,hz,hcoord⟩ := hp.2
      have hzU := hRU (Metric.ball_subset_closedBall hz)
      have h := hMapW z hzU
      change e.symm (coord z) ∈ W at h
      rw [hcoord,e.left_inv hp.1] at h
      exact h
    have hLocalForcing := ae_mono (Measure.restrict_mono hPhysicalInside le_rfl) hForcing
    exact hGain a.val (L a) (Uhat a) Metric.isOpen_ball hCompactU hChartU
      (subset_closure.trans hBoxU) 1 (Or.inl rfl)
      (fun z hz => by simpa only [one_mul] using (hMetric z (subset_closure hz)).2.2)
      (fun z hz => (hMetric z (subset_closure hz)).2.1)
      R r hr hrR hRU (Kc a) (hKc a) hKcr (psi i) (hPsiSmooth i) hPsiQ
      k hk SX TY Pref hPref old x hLow f0 f2 hLocalForcing
  choose patch hPatchZero hPatchSupport using hEach
  let Z := originalNativeSobolevSubmodule S 1 (k+1)
  have hMem (i : Fin q) : (patch i).val ∈ Z := by
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
      (patch i).val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
      (patch i).property
  let total : ASDDomains.JetSpace S.measure 1 (k+1) := ∑ i : Fin q,(patch i).val
  have hTotal : total ∈ Z := Z.sum_mem (fun i _ => hMem i)
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) := ⟨total,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
      total ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
      hTotal⟩
  have hSlot (j : Fin (k+2)) :
      (fun p => high.val j p) =ᵐ[S.measure] fun p => ∑ i : Fin q,(patch i).val j p := by
    let project := PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun ell : Fin (k+2) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 ell.val) 2 S.measure) j
    have hEq : high.val j = ∑ i : Fin q,(patch i).val j := by
      change project total = _
      exact map_sum project (fun i : Fin q => (patch i).val) Finset.univ
    rw [hEq]
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin q => (patch i).val j)
  refine ⟨high,?_,?_⟩
  · filter_upwards [hSlot 0,ae_all_iff.mpr hPatchZero] with p hsum hEachZero
    rw [hsum]
    calc
      _ = ∑ i : Fin q,(psi i p)^2 • old.val 0 p :=
        Finset.sum_congr rfl (fun i _ => hEachZero i)
      _ = (chi p)^2 • old.val 0 p := by rw [← Finset.sum_smul,hPsiSquare]
  · intro j
    filter_upwards [hSlot j,ae_all_iff.mpr (fun i : Fin q => hPatchSupport i j)]
      with p hsum hEachSupport
    intro hp
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i _
    exact hEachSupport i (fun h => hp (hPsiChi i h))

#print axioms same_original_local_reference_equation_lifts_every_compact_regular_cutoff

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalCompactReferenceGain
end
end OrdinaryLocalProofUnit4
end CompactLocalReferenceProofUnit2
