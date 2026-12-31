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

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit1

/-! Actual axis cells inside a prescribed physical neighborhood, their same-ball signed coefficients, and native high return from the local original reference equation. Components and proof bodies are preserved by the composition manifest. -/

/- BEGIN preserved provider: OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement -/

noncomputable section
open Set Function Filter Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
open private nested_radial_cutoffs from
  KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
open private motion motion_deck_value motion_fixes_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
open private actual_uniformizing_continuousOn from
  KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
universe u

/-- Exactly the normalization data already present in the original retained
axis-cell predicate, before its radial cutoff is selected. No weight,
connection, chart, metric, or tensor frame is replaced. -/
def SameRetainedAxisNormalization
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (delta : ℝ)
    (s : Completion.Surface disk) (gc : SmoothMetric (n := 4) (Model 4))
    (L : Model 4 ≃L[ℝ] Model 4) (Vsmall : Set (Model 4)) : Prop :=
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G nu C.chart
  let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
  let F := ASDGeometry.uniformizingMap G nu C.chart
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let gram := fun x i j => gc.tensor x
    ((NormedSpace.fromTangentSpace x).symm (dir i))
    ((NormedSpace.fromTangentSpace x).symm (dir j))
  let coord := fun x : Model 4 => x0+L x
  let Uhat := coord ⁻¹' U
  let Ghat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
    ∑ a : Fin 4, ∑ b : Fin 4,
      (L (dir i)).ofLp a * gram (coord x) a b * (L (dir j)).ofLp b
  let mOne := fun i j : Fin 4 => if i=j then (1:ℝ) else 0
  let box := {z : Model 4 | ∀ i : Fin 4,z.ofLp i ∈ Ioo (-Real.pi) Real.pi}
  x0 ∈ U ∧ ASDGeometry.normalProjection x0 = 0 ∧
  F x0 = Completion.surfaceMap disk s ∧
  (∀ (z : ASDAdjoint.OffAxisSource nu C.chart) (v w : Model 4),
    gc.tensor z.val ((NormedSpace.fromTangentSpace z.val).symm v)
      ((NormedSpace.fromTangentSpace z.val).symm w) =
    S.metricData.metric.tensor (ASDAdjoint.coverPoint nu C.chart z)
      (ASDAdjoint.coverTangent nu C.chart z v) (ASDAdjoint.coverTangent nu C.chart z w)) ∧
  ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
  IsOpen Uhat ∧ (0:Model 4) ∈ Uhat ∧ Ghat 0 = mOne ∧
  ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat,Matrix.PosDef (Ghat x)) ∧
  0 < |LinearMap.det L.toLinearEquiv.toLinearMap| ∧
  Measure.map coord (volume : Measure (Model 4)) =
    ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume ∧
  IsOpen Vsmall ∧ (0:Model 4) ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
  closure Vsmall ⊆ Uhat ∩ box ∧
  (∀ i j : Fin 4,∀ z ∈ Vsmall,|mOne i j-(Ghat z)⁻¹ i j| ≤ delta)

/-- Shrink the original radial cell inside a prescribed ambient neighborhood
before choosing the finite cover. The same normalization and inverse bound
remain fixed. The bump descends through the actual atlas, and the entire
enlarged physical closed ball lies in the chosen neighborhood. -/
theorem same_retained_axis_normalization_supplies_an_actual_bump_in_every_ambient_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (delta : ℝ) (s : Completion.Surface disk) (gc : SmoothMetric (Model 4))
    (L : Model 4 ≃L[ℝ] Model 4) (Vsmall : Set (Model 4))
    (hNormalization : SameRetainedAxisNormalization S delta s gc L Vsmall) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G nu C.chart
    let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
    let F := ASDGeometry.uniformizingMap G nu C.chart
    let back := fun z : Model 4 => L.symm (z-x0)
    ∀ W : Set (Completion.Ambient disk),IsOpen W → Completion.surfaceMap disk s ∈ W →
    ∃ (r R : ℝ) (chi0 eta : Model 4 → ℝ) (Phi : Completion.Ambient disk → ℝ),
      let Q := Metric.closedBall x0 R
      let phi := fun p : P => Phi p.val
      let ci := fun z : Model 4 => (chi0 z)^2
      let plateau := F '' (U ∩ interior {z | chi0 z=1})
      0 < r ∧ r < R ∧ IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧ F '' Q ⊆ W ∧
      ContDiff ℝ ∞ chi0 ∧ ContDiff ℝ ∞ eta ∧
      (∀ z : Model 4,chi0 z ∈ Icc 0 1 ∧ eta z ∈ Icc 0 1) ∧
      (∀ z ∈ Metric.ball x0 r,chi0 z=1) ∧
      tsupport chi0 ⊆ interior {z | eta z=1} ∧
      tsupport eta ⊆ interior Q ∧ tsupport chi0 ⊆ interior Q ∧
      (∀ (j : ℤ) (z : Model 4),
        chi0 (ASDAdjoint.deckCoordinates nu j z)=chi0 z ∧
        eta (ASDAdjoint.deckCoordinates nu j z)=eta z) ∧
      Continuous Phi ∧ HasCompactSupport Phi ∧ tsupport Phi ⊆ F '' tsupport chi0 ∧
      (∀ p,0 ≤ Phi p) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi ∧
      (∀ z ∈ U,Phi (F z)=(chi0 z)^2) ∧
      IsOpen plateau ∧ Completion.surfaceMap disk s ∈ plateau ∧ plateau ⊆ W ∧
      (∀ p ∈ plateau,Phi p=1) ∧
      ActualAxisCutoffOnRetainedCell S delta phi ∧
      (∀ z : ASDAdjoint.OffAxisSource nu C.chart,ci z.val=phi (ASDAdjoint.coverPoint nu C.chart z)) ∧
      (∀ t : Completion.Surface disk,
        let Ct := S.atlas.charts t
        let Ut := ASDGeometry.uniformizingSource G nu Ct.chart
        ∃ ft : Model 4 → ℝ,
          ContDiffOn ℝ ∞ ft Ut ∧ (∀ z ∈ Ut,0 ≤ ft z) ∧
          (∀ (j : ℤ) z,z ∈ Ut → ft (ASDAdjoint.deckCoordinates nu j z)=ft z) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu Ct.chart,ft z.val=phi (ASDAdjoint.coverPoint nu Ct.chart z)) ∧
          EqOn ft (Phi ∘ ASDGeometry.uniformizingMap G nu Ct.chart) Ut) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C U x0 F back W hW hCenterW
  rcases hNormalization with ⟨hx0,hAxis,hFx0,hMetric,hGram,hPos,hUhat,h0Uhat,hG0,hGS,hGPos,
    hJac,hMap,hVOpen,h0V,hVCompact,hVU,hSmall⟩
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G nu C.chart
  have hF : ContinuousOn F U := actual_uniformizing_continuousOn G nu C.chart
  have hBack : Continuous back := L.symm.continuous.comp (continuous_id.sub continuous_const)
  let N := (U ∩ F ⁻¹' W) ∩ back ⁻¹' Vsmall
  have hN : IsOpen N := (hF.isOpen_inter_preimage hU hW).inter (hVOpen.preimage hBack)
  have hxN : x0 ∈ N := by
    refine ⟨⟨hx0,?_⟩,?_⟩
    · change F x0 ∈ W
      exact Eq.mpr (congrArg (fun p : Completion.Ambient disk => p ∈ W)
        (show F x0 = Completion.surfaceMap disk s from hFx0)) hCenterW
    · change L.symm (x0-x0) ∈ Vsmall
      simpa only [sub_self,map_zero] using h0V
  obtain ⟨radius,hRadius,hRadiusN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds hxN)
  let R := radius/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRRadius : R < radius := by dsimp [R]; linarith
  let Q := Metric.closedBall x0 R
  have hQN : Q ⊆ N := (Metric.closedBall_subset_ball hRRadius).trans hRadiusN
  have hQ : IsCompact Q := isCompact_closedBall x0 R
  have hQU : Q ⊆ U := fun z hz => (hQN hz).1.1
  have hBackQ : back '' Q ⊆ Vsmall := by
    rintro z ⟨w,hw,rfl⟩
    exact (hQN hw).2
  have hFQ : F '' Q ⊆ W := by
    rintro z ⟨w,hw,rfl⟩
    exact (hQN hw).1.2
  let D : ℤ → Model 4 ≃ₗᵢ[ℝ] Model 4 := fun j => motion (ASDAdjoint.deckCircle nu j)
  have hDValue (j : ℤ) (z : Model 4) : D j z=ASDAdjoint.deckCoordinates nu j z :=
    motion_deck_value nu j z
  have hDFix (j : ℤ) : D j x0=x0 :=
    motion_fixes_axis (ASDAdjoint.deckCircle nu j) (z := x0) hAxis
  have compactPacketP01L194 :=
    nested_radial_cutoffs x0 R hR D hDFix
  -- BEGIN SAME_PACKET_CANDIDATE P01L194
  run_tac do
    let names : Array Lean.Name := #[`chi0, `eta, `hChi, `hEta, `h01, `hBall, `hChiEta, `hEtaQ, `hChiQ, `hDeckD]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L194).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L194_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L194
  let r := R/8
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hDeck (j : ℤ) (z : Model 4) :
      chi0 (ASDAdjoint.deckCoordinates nu j z)=chi0 z ∧
      eta (ASDAdjoint.deckCoordinates nu j z)=eta z := by
    simpa only [hDValue] using hDeckD j z
  have hChiSupport : tsupport chi0 ⊆ Q := hChiQ.trans interior_subset
  have compactPacketP01L204 :=
    same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts S hGeom s
  -- BEGIN SAME_PACKET_CANDIDATE P01L204
  run_tac do
    let names : Array Lean.Name := #[`v, `hv, `hvFixed, `hDescend]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L204).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L204_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L204
  have compactPacketP01L206 := hDescend Q hQ hQU chi0 hChi hChiSupport
      (fun j z => (hDeck j z).1)
  -- BEGIN SAME_PACKET_CANDIDATE P01L206
  run_tac do
    let names : Array Lean.Name := #[`hA, `hPhysicalSmooth, `hPhysicalNonneg, `hPhysicalZero, `hPhysicalRead, `Phi, `hPhiContinuous, `hPhiCompact, `hPhiSupport, `hPhiNonnegative, `hPhiPhysical, `hPhiCover, `hPlateOpen, `hPlateOne, `hLifts]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L206).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L206_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L206
  let phi := fun p : P => Phi p.val
  let ci := fun z : Model 4 => (chi0 z)^2
  let plateau := F '' (U ∩ interior {z | chi0 z=1})
  have hPhiSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi := by
    convert hPhysicalSmooth using 1
    funext p
    exact hPhiPhysical p
  have hCi : ContDiff ℝ ∞ ci := hChi.pow 2
  have hCiDeck (j : ℤ) (z : Model 4) (_hz : z ∈ U) :
      ci (ASDAdjoint.deckCoordinates nu j z)=ci z := by
    dsimp only [ci]
    rw [(hDeck j z).1]
  have hCiPhysical (z : ASDAdjoint.OffAxisSource nu C.chart) :
      ci z.val=phi (ASDAdjoint.coverPoint nu C.chart z) := by
    change (chi0 z.val)^2=Phi (F z.val)
    exact (hPhiCover z.val z.property.1).symm
  have hCiSupport : tsupport ci ⊆ tsupport chi0 := by
    apply closure_minimal _ (isClosed_tsupport chi0)
    intro z hz
    apply subset_closure
    intro hzero
    exact hz (by simp only [ci,hzero,zero_pow (by decide : (2:ℕ) ≠ 0)])
  have hCiQ : tsupport ci ⊆ Q := hCiSupport.trans hChiSupport
  have hCiCompact : HasCompactSupport ci :=
    hQ.of_isClosed_subset (isClosed_tsupport ci) hCiQ
  have hPhysicalSupport : tsupport phi ⊆ Subtype.val ⁻¹' (F '' tsupport chi0) := by
    apply closure_minimal _ (hA.isClosed.preimage continuous_subtype_val)
    intro p hp
    by_contra hn
    apply hp
    change Phi p.val=0
    rw [hPhiPhysical]
    exact hPhysicalZero p hn
  have hBackCompact : IsCompact (back '' Q) := hQ.image hBack
  let coord := fun z : Model 4 => x0+L z
  have hCoord : Continuous coord := continuous_const.add L.continuous
  have hNormSupport : tsupport (ci ∘ coord) ⊆ back '' Q := by
    have hPre : tsupport (ci ∘ coord) ⊆ coord ⁻¹' Q := by
      apply closure_minimal _ (hQ.isClosed.preimage hCoord)
      intro z hz
      by_contra hn
      apply hz
      change ci (coord z)=0
      exact image_eq_zero_of_notMem_tsupport (f := ci) (fun h => hn (hCiQ h))
    intro z hz
    refine ⟨coord z,hPre hz,?_⟩
    simp only [back,coord,add_sub_cancel_left,L.symm_apply_apply]
  have hDeckQ (j : ℤ) : MapsTo (ASDAdjoint.deckCoordinates nu j) Q Q := by
    intro z hz
    rw [←hDValue]
    change dist (D j z) x0 ≤ R
    rw [←hDFix j,(D j).dist_map]
    exact hz
  have hCell : ActualAxisCutoffOnRetainedCell S delta phi := by
    exact ⟨s,gc,L,Vsmall,r,R,chi0,eta,ci,hx0,hAxis,hFx0,hMetric,hGram,hPos,
      hUhat,h0Uhat,hG0,hGS,hGPos,hJac,hMap,hVOpen,h0V,hVCompact,hVU,hSmall,
      hr,hrR,hQ,hQU,hBackQ,hDeckQ,hChi,hEta,h01,hBall,hChiEta,hEtaQ,hChiQ,hDeck,
      hCi,hCiDeck,hCiPhysical,hCiSupport,hCiCompact,hPhysicalSupport,hBackCompact,hNormSupport⟩
  have hCenterPlate : Completion.surfaceMap disk s ∈ plateau := by
    refine ⟨x0,⟨hx0,?_⟩,hFx0⟩
    exact (interior_maximal (fun z hz => hBall z hz) Metric.isOpen_ball)
      (Metric.mem_ball_self hr)
  have hPlateW : plateau ⊆ W := by
    rintro p ⟨z,hz,rfl⟩
    apply hFQ
    refine ⟨z,hChiSupport ?_,rfl⟩
    apply subset_closure
    change chi0 z ≠ 0
    rw [interior_subset hz.2]
    exact one_ne_zero
  refine ⟨r,R,chi0,eta,Phi,hr,hrR,hQ,hQU,hBackQ,hFQ,hChi,hEta,h01,hBall,
    hChiEta,hEtaQ,hChiQ,hDeck,hPhiContinuous,hPhiCompact,hPhiSupport,hPhiNonnegative,
    hPhiSmooth,hPhiCover,hPlateOpen,hCenterPlate,hPlateW,hPlateOne,hCell,hCiPhysical,?_⟩
  intro t
  have compactPacketP01L284 := hLifts t
  -- BEGIN SAME_PACKET_CANDIDATE P01L284
  run_tac do
    let names : Array Lean.Name := #[`ft, `hftSmooth, `hftNonnegative, `hftDeck, `hftRead, `_hftOwn, `hftAmbient]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L284).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L284_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L284
  refine ⟨ft,hftSmooth,hftNonnegative,hftDeck,?_,hftAmbient⟩
  intro z
  exact (hftRead z).trans (hPhiPhysical (ASDAdjoint.coverPoint nu (S.atlas.charts t).chart z)).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
/- END preserved provider: OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement -/

/- BEGIN preserved provider: OriginalASDMeasuredPRO002AxisGivenNeighborhoodSignedCoefficients -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
open OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
open OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private lattice openBox from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisGivenNeighborhoodSignedCoefficients
universe u

/-- The actual signed coefficient extension can be used on the given
smaller physical ball without reselecting its chart, normalization, or
neighborhood. A single inverse threshold is chosen before every order and
all smaller retained thresholds are admitted. -/
theorem same_given_axis_normalization_and_ball_supply_their_actual_signed_periodic_coefficients :
    ∃ deltaBound > (0:ℝ),deltaBound < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
      (delta : ℝ),delta ≤ deltaBound →
    ∀ (s : Completion.Surface disk) (gOld : SmoothMetric (Model 4))
      (L : Model 4 ≃L[ℝ] Model 4) (Vsmall : Set (Model 4)),
      SameRetainedAxisNormalization S delta s gOld L Vsmall →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion nu C.chart
    let center := C.chart.chart.symm (Completion.surfaceMap disk s)
    let coord := fun x : Model 4 => center+L x
    let back := fun x : Model 4 => L.symm (x-center)
    let Uhat := coord ⁻¹' U
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let gram := fun x : Model 4 => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
    ∀ (R : ℝ),0 < R →
      Metric.closedBall center R ⊆ U → back '' Metric.closedBall center R ⊆ Vsmall →
    let Kc := back '' Metric.closedBall center R
    ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat,(gram x).PosDef) ∧
    (∀ x ∈ Vsmall,∀ i j : Fin 4,|(1:G4) i j-(gram x)⁻¹ i j| ≤ delta) ∧
    ∃ epsilon : ℝ,(epsilon=1 ∨ epsilon= -1) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        z.val ∈ Metric.ball center R →
        (if 0 < ASDGeometry.orientationForm S.completion (ASDAdjoint.coverPoint nu C.chart z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1:ℝ)))) then (1:ℝ) else -1)=epsilon) ∧
    ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : Model 4 → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → (∀ z ∈ U,0 < f z) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1:ℝ)
    let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
    let kappa := fun c d l : Fin 3 => basis.repr
      (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
    let Gamma := fun (x : Model 4) (j i o : Fin 4) =>
      (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
    let Aref := fun (x : Model 4) (c : Fin 3) (j : Fin 4) =>
      basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    let phi := fun x => f (coord x)
    ∃ (Aper : Fin 4 → Model 4 → End) (Bper : Model 4 → End),
      (∀ j,ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        (∀ j,Aper j (x+lattice n)=Aper j x) ∧ Bper (x+lattice n)=Bper x) ∧
      (∀ x ∈ Kc,(∀ j,Aper j x=signedPrincipal (gram x) epsilon j) ∧
        Bper x=signedLowerCoefficient kappa gram epsilon Gamma Aref phi x) ∧
      (∀ j x,‖Aper j x-signedPrincipal 1 epsilon j‖ ≤ (1/16:ℝ)) := by
  classical
  have compactPacketP01L386 :=
    same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients
  -- BEGIN SAME_PACKET_CANDIDATE P01L386
  run_tac do
    let names : Array Lean.Name := #[`deltaBound, `hBound, `hBound16, `hPeriod]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L386).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L386_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L386
  refine ⟨deltaBound,hBound,hBound16,?_⟩
  intro K disk nu omega S hGeom delta hDelta s gOld L Vsmall hNormalization
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro C U center coord back Uhat gc gram R hR hQU hBackQ Kc
  have compactAndP01L595 := hNormalization
  have hx0 := compactAndP01L595.1
  have hAxis := compactAndP01L595.2.1
  have hFx0 := compactAndP01L595.2.2.1
  have hPhysical := compactAndP01L595.2.2.2.1
  have hGramSmooth := compactAndP01L595.2.2.2.2.1
  have hGramPos := compactAndP01L595.2.2.2.2.2.1
  have hUhatOpen := compactAndP01L595.2.2.2.2.2.2.1
  have h0Uhat := compactAndP01L595.2.2.2.2.2.2.2.1
  have hG0 := compactAndP01L595.2.2.2.2.2.2.2.2.1
  have hGhatSmooth := compactAndP01L595.2.2.2.2.2.2.2.2.2.1
  have hGhatPos := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.1
  have hDet := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.1
  have hMap := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVOpen := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0V := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVCompact := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVUbox := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSmall := compactAndP01L595.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let oldGram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    gOld.tensor z ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i (1:ℝ)))
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j (1:ℝ)))
  let oldNormalized : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
    ∑ a : Fin 4,∑ b : Fin 4,
      (L (EuclideanSpace.single i (1:ℝ))).ofLp a * oldGram (coord x) a b *
        (L (EuclideanSpace.single j (1:ℝ))).ofLp b
  have hEq : EqOn oldNormalized gram Uhat :=
    same_retained_axis_metric_has_its_literal_actual_normalized_gram
      S hGeom s gOld hPhysical center L
  have hNorm : oldNormalized 0=1 := by
    ext i j
    simpa only [oldNormalized,oldGram,coord,center,C,Matrix.one_apply] using
      congrFun (congrFun hG0 i) j
  have hVsubset : Vsmall ⊆ Uhat := fun x hx => (hVUbox (subset_closure hx)).1
  have hVBox : Vsmall ⊆ openBox := fun x hx => (hVUbox (subset_closure hx)).2
  have compactAndP01L613 :=
    same_normalized_gram_equality_retains_the_original_cell_conditions
      oldNormalized gram Uhat Vsmall delta hEq h0Uhat hVsubset hNorm hGhatSmooth hGhatPos hSmall
  have hActualZero := compactAndP01L613.1
  have hActualSmooth := compactAndP01L613.2.1
  have hActualPos := compactAndP01L613.2.2.1
  have hActualSmall := compactAndP01L613.2.2.2
  have hBackContinuous : Continuous back :=
    L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hKc : IsCompact Kc := (isCompact_closedBall center R).image hBackContinuous
  have compactPacketP01L421 :=
    same_original_affine_full_axis_hodge_sign_has_its_constant_smooth_extension
      S hGeom s center hAxis R hR (Metric.ball_subset_closedBall.trans hQU) L
  -- BEGIN SAME_PACKET_CANDIDATE P01L421
  run_tac do
    let names : Array Lean.Name := #[`epsilon, `hSign, `_hSquare, `_hSignSmooth, `hOrientation]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L421).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L421_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L421
  refine ⟨hActualSmooth,hActualPos,(fun x hx i j => hActualSmall i j x hx),
    epsilon,hSign,hOrientation,?_⟩
  intro B f hB hf hPositive e basis idx kappa Gamma Aref phi
  have compactAndP01L665 :=
    same_actual_affine_reference_christoffel_and_weight_coefficients_are_smooth
      S hGeom s B hB f hf hPositive center L color_dimension
  have _hUh := compactAndP01L665.1
  have hGamma := compactAndP01L665.2.1
  have hAref := compactAndP01L665.2.2.1
  have hPhi := compactAndP01L665.2.2.2.1
  have hPhiPositive := compactAndP01L665.2.2.2.2.1
  have _hRecovery := compactAndP01L665.2.2.2.2.2
  have compactPacketP01L430 :=
    hPeriod Vsmall Kc gram epsilon kappa Gamma Aref phi hVOpen hKc hBackQ hVBox
      hSign (hActualSmooth.mono hVsubset) (hGamma.mono hVsubset)
      (hAref.mono hVsubset) (hPhi.mono hVsubset)
      (fun x hx => ⟨hActualPos x (hVsubset hx),
        (fun i j => (hActualSmall i j x hx).trans hDelta),hPhiPositive x (hVsubset hx)⟩)
  -- BEGIN SAME_PACKET_CANDIDATE P01L430
  run_tac do
    let names : Array Lean.Name := #[`theta, `hTheta, `hThetaCompact, `hThetaSupport, `hTheta01, `hThetaOne, `Aper, `Bper, `hAper, `hBper, `hPeriodic, `hLocal, `hSmallPer]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L430).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L430_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L430
  have hLocalKc (x : Model 4) (hx : x ∈ Kc) :
      (∀ j : Fin 4, Aper j x = signedPrincipal (gram x) epsilon j) ∧
        Bper x = signedLowerCoefficient kappa gram epsilon Gamma Aref phi x := by
    have hOne : theta x = 1 :=
      show x ∈ {z : Model 4 | theta z = 1} from interior_subset (hThetaOne hx)
    have hAt := hLocal x (fun j =>
      Ioo_subset_Icc_self (hVBox (hBackQ hx) j))
    constructor
    · intro j
      rw [hAt.1 j,hOne,one_smul]
      abel
    · rw [hAt.2,hOne,one_smul]
  exact ⟨Aper,Bper,hAper,hBper,hPeriodic,hLocalKc,hSmallPer⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisGivenNeighborhoodSignedCoefficients
/- END preserved provider: OriginalASDMeasuredPRO002AxisGivenNeighborhoodSignedCoefficients -/

/- BEGIN preserved provider: OriginalASDMeasuredPRO002AxisHigherLocalNativeEquationReads -/

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra hiding V C Slots
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDMeasuredPRO002SameNativePhysicalRepresentative
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisHigherNativeWeakReads hiding V Word
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private weak_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisHigherLocalNativeEquationReads
universe u
abbrev V := Model 4
abbrev Word := List (Fin 4)

/-- Original native connection, solution and forcing give the same local
weak reads when the actual target zero rows agree only on the physical
neighborhood containing the entire retained chart patch. The arbitrary
physical target tensor is patched by the actual CFC inverse outside that
neighborhood. No global equation or additional native regularity is used. -/
theorem same_original_higher_axis_data_retains_its_completed_reads_from_local_forcing
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (chart : Completion.Surface disk) (q0 : P) (center : V) (L : V ≃L[ℝ] V)
      (W : Set V),
      let C := S.atlas.charts chart
      let U := ASDGeometry.uniformizingSource G nu C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) nu C.chart
      let pc := fun z : Off => ASDAdjoint.coverPoint nu C.chart z
      let ec := originalComplementAdaptedChart G C.chart q0
      let coord := fun z : V => center+L z
      let What := coord ⁻¹' W
      let flat := (volume : Measure V).restrict What
      let literal := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (z : V) =>
        fullTensorCoefficients p
          ((actualOriginalNativeTensorRawCoverRead S.bundle C p T (coord z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap))
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      (∀ z : Off,z.val ∈ closure W → pc z ∈ ec.target) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (read : Word → SX →L[ℝ] Lp Twelve 2 flat) (Rlow : TY →L[ℝ] Lp Twelve 2 flat),
      (∀ x : SX,OrderedWeakJets What 1 (fun word => read word x)) →
      (∀ (x : SX) (T : ASDAdjoint.CovariantTensor S.bundle 1),
        ((fun q : P => x.val 0 q) =ᵐ[S.measure] fun q =>
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (T q)) →
        (fun z => read [] x z) =ᵐ[flat] fun z => oneReadTwelve color_dimension (literal 1 T z)) →
      (∀ (y : TY) (T0 : ASDAdjoint.CovariantTensor S.bundle 0)
        (T2 : ASDAdjoint.CovariantTensor S.bundle 2),
        ((fun q : P => (WithLp.ofLp y.val).1 0 q) =ᵐ[S.measure] fun q =>
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (T0 q)) →
        ((fun q : P => (WithLp.ofLp y.val).2 0 q) =ᵐ[S.measure] fun q =>
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (T2 q)) →
        (fun z => Rlow y z) =ᵐ[flat] fun z =>
          scalarReadTwelve color_dimension (literal 0 T0 z) +
            twoReadTwelve color_dimension (literal 2 T2 z)) →
    ∀ (s k : ℕ) (hk : 1 ≤ k)
      (aNative : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 s)
      (aPhys : ASDAdjoint.CovariantTensor S.bundle 1),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 s (fun _ => 1) aNative aPhys →
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k) (y : TY),
    ∀ (N : Set P),MeasurableSet N →
      (∀ z : Off,z.val ∈ W → pc z ∈ N) →
      ((fun q => (WithLp.ofLp y.val).1 0 q) =ᵐ[S.measure.restrict N]
        fun q => f0.val 0 q) →
      ((fun q => (WithLp.ofLp y.val).2 0 q) =ᵐ[S.measure.restrict N]
        fun q => f2.val 0 q) →
    ∃ (a u forcing : Word → Lp Twelve 2 flat)
      (T : ASDAdjoint.CovariantTensor S.bundle 1),
      OrderedWeakJets What s a ∧ OrderedWeakJets What k u ∧ OrderedWeakJets What k forcing ∧
      ((fun z => a [] z) =ᵐ[flat] fun z => oneReadTwelve color_dimension (literal 1 aPhys z)) ∧
      u [] = read [] x ∧ (∀ j : Fin 4,u [j] = read [j] x) ∧ forcing [] = Rlow y ∧
      (∀ q : P,CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q) = (old : ASDDomains.JetSpace S.measure 1 k) 0 q) ∧
      ((fun z => u [] z) =ᵐ[flat] fun z => oneReadTwelve color_dimension (literal 1 T z)) := by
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
  intro chart q0 center L W C U Off pc ec coord What flat literal hW hCompact hWU hTarget
    SX TY read Rlow hReadWeak hReadPhysical hTargetPhysical s k hk aNative aPhys hAPhysical
    old x hLow f0 f2 y N hN hWN hLocal0 hLocal2
  have hOpenHat : IsOpen What := hW.preimage (continuous_const.add L.continuous)
  let back := fun z : V => L.symm (z-center)
  have hBack : ∀ z : V,back (coord z) = z := by
    intro z
    simp only [back,coord,add_sub_cancel_left,L.symm_apply_apply]
  have hHatSub : What ⊆ back '' closure W := by
    intro z hz
    exact ⟨coord z,subset_closure hz,hBack z⟩
  have hCompactImage : IsCompact (back '' closure W) := hCompact.image
    (L.symm.continuous.comp (continuous_id.sub continuous_const))
  have hCompactHat : IsCompact (closure What) :=
    hCompactImage.of_isClosed_subset isClosed_closure
      (closure_minimal hHatSub hCompactImage.isClosed)
  have hHigher (p n : ℕ)
      (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p n)
      (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : (fun q : P => v.val 0 q) =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)) :
      ∃ jets : Word → Lp (FullRead p) 2 flat,OrderedWeakJets What n jets ∧
        ((fun z => jets [] z) =ᵐ[flat] literal p T) := by
    let X := originalNativeSobolevSubmodule S p n
    have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p n
    let xv : X := ⟨v.val,by
      change v.val ∈ (originalNativeSobolevSubmodule S p n : Set _)
      exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure p n) => v.val ∈ A) hX)
        v.property⟩
    have compactPacketP01L600 :=
      same_original_native_tensor_has_its_bounded_affine_full_axis_weak_reads
        S hNu hGeom chart q0 center L p n W hW hCompact hWU hTarget X hX
    -- BEGIN SAME_PACKET_CANDIDATE P01L600
    run_tac do
      let names : Array Lean.Name := #[`r, `hr, `hPhysical, `_hCore]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L600).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"compact_tail_P01L600_{i}"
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
    -- END SAME_PACKET_CANDIDATE P01L600
    exact ⟨fun word => r word xv,hr xv,hPhysical xv T hT⟩
  let sig := (oneReadTwelve color_dimension).toContinuousLinearEquiv.toContinuousLinearMap
  let tau0 := scalarReadTwelve color_dimension
  let tau2 := twoReadTwelve color_dimension
  have compactPacketP01L607 := hHigher 1 s aNative aPhys
    (same_original_unweighted_physical_realization_has_its_actual_zero_read
      S 1 s aNative aPhys hAPhysical)
  -- BEGIN SAME_PACKET_CANDIDATE P01L607
  let aFull : Word → Lp (FullRead 1) 2 flat := compactPacketP01L607.choose
  have haFull : OrderedWeakJets What s aFull := compactPacketP01L607.choose_spec.1
  have haLiteral : (fun z => aFull [] z) =ᵐ[flat] literal 1 aPhys :=
    compactPacketP01L607.choose_spec.2
  -- END SAME_PACKET_CANDIDATE P01L607
  let a := fun word => sig.compLpL 2 flat (aFull word)
  have ha : OrderedWeakJets What s a :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet sig What s aFull haFull
  have ha0 : (fun z => a [] z) =ᵐ[flat] fun z => oneReadTwelve color_dimension (literal 1 aPhys z) := by
    filter_upwards [sig.coeFn_compLpL (aFull []),haLiteral] with z hs hp
    change sig.compLpL 2 flat (aFull []) z = _
    rw [hs,hp]
    rfl
  have compactPacketP01L618 :=
    same_original_native_vector_has_its_literal_physical_tensor S 1 k (fun _ => 1) old
  -- BEGIN SAME_PACKET_CANDIDATE P01L618
  run_tac do
    let names : Array Lean.Name := #[`T, `_hTPhysical, `hTZero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L618).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L618_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L618
  have hT (q : P) : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T q) = old.val 0 q := by
    simpa only [one_smul] using hTZero q
  have compactPacketP01L623 := hHigher 1 k old T
    (Eventually.of_forall fun q => (hT q).symm)
  -- BEGIN SAME_PACKET_CANDIDATE P01L623
  let uFull : Word → Lp (FullRead 1) 2 flat := compactPacketP01L623.choose
  have huFull : OrderedWeakJets What k uFull := compactPacketP01L623.choose_spec.1
  have huLiteral : (fun z => uFull [] z) =ᵐ[flat] literal 1 T :=
    compactPacketP01L623.choose_spec.2
  -- END SAME_PACKET_CANDIDATE P01L623
  let u := fun word => sig.compLpL 2 flat (uFull word)
  have hu : OrderedWeakJets What k u :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet sig What k uFull huFull
  have huLiteral' : (fun z => u [] z) =ᵐ[flat] fun z => oneReadTwelve color_dimension (literal 1 T z) := by
    filter_upwards [sig.coeFn_compLpL (uFull []),huLiteral] with z hs hp
    change sig.compLpL 2 flat (uFull []) z = _
    rw [hs,hp]
    rfl
  have hXZero (q : P) : x.val 0 q = old.val 0 q := by
    rw [hLow,actual_original_jet_restriction_value]
    rfl
  have hLowZero := hReadPhysical x T (Eventually.of_forall fun q =>
    (hXZero q).trans (hT q).symm)
  have hu0 : u [] = read [] x := by
    apply Lp.ext
    filter_upwards [huLiteral',hLowZero] with z hu hl
    exact hu.trans hl.symm
  have hWords := same_original_zero_read_determines_every_available_physical_weak_word
    What hOpenHat hCompactHat 1 u (fun word => read word x)
      (same_original_ordered_weak_jets_restrict_in_order What 1 k hk u hu) (hReadWeak x) hu0
  have compactPacketP01L645 :=
    same_original_native_vector_has_its_literal_physical_tensor S 0 k (fun _ => 1) f0
  -- BEGIN SAME_PACKET_CANDIDATE P01L645
  run_tac do
    let names : Array Lean.Name := #[`T0, `_hT0Physical, `hT0Zero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L645).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L645_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L645
  have compactPacketP01L647 :=
    same_original_native_vector_has_its_literal_physical_tensor S 2 k (fun _ => 1) f2
  -- BEGIN SAME_PACKET_CANDIDATE P01L647
  run_tac do
    let names : Array Lean.Name := #[`T2, `_hT2Physical, `hT2Zero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L647).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L647_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L647
  have hT0 (q : P) : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T0 q) = f0.val 0 q := by
    simpa only [one_smul] using hT0Zero q
  have hT2 (q : P) : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T2 q) = f2.val 0 q := by
    simpa only [one_smul] using hT2Zero q
  have compactPacketP01L655 := hHigher 0 k f0 T0 (Eventually.of_forall fun q => (hT0 q).symm)
  -- BEGIN SAME_PACKET_CANDIDATE P01L655
  let r0 : Word → Lp (FullRead 0) 2 flat := compactPacketP01L655.choose
  have hr0 : OrderedWeakJets What k r0 := compactPacketP01L655.choose_spec.1
  have hZero0 : (fun z => r0 [] z) =ᵐ[flat] literal 0 T0 :=
    compactPacketP01L655.choose_spec.2
  -- END SAME_PACKET_CANDIDATE P01L655
  have compactPacketP01L656 := hHigher 2 k f2 T2 (Eventually.of_forall fun q => (hT2 q).symm)
  -- BEGIN SAME_PACKET_CANDIDATE P01L656
  let r2 : Word → Lp (FullRead 2) 2 flat := compactPacketP01L656.choose
  have hr2 : OrderedWeakJets What k r2 := compactPacketP01L656.choose_spec.1
  have hZero2 : (fun z => r2 [] z) =ᵐ[flat] literal 2 T2 :=
    compactPacketP01L656.choose_spec.2
  -- END SAME_PACKET_CANDIDATE P01L656
  let j0 := fun word => tau0.compLpL 2 flat (r0 word)
  let j2 := fun word => tau2.compLpL 2 flat (r2 word)
  let forcing := fun word => j0 word+j2 word
  have hj0 : OrderedWeakJets What k j0 :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau0 What k r0 hr0
  have hj2 : OrderedWeakJets What k j2 :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau2 What k r2 hr2
  have hf : OrderedWeakJets What k forcing := weak_add hCompactHat k hj0 hj2
  let patch0 : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
    if q ∈ N then T0 q else
      pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 0
        ((WithLp.ofLp y.val).1 0 q)
  let patch2 : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    if q ∈ N then T2 q else
      pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
        ((WithLp.ofLp y.val).2 0 q)
  have hNative0 : (fun q : P => (WithLp.ofLp y.val).1 0 q) =ᵐ[S.measure]
      fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (patch0 q) := by
    filter_upwards [(ae_restrict_iff' hN).mp hLocal0] with q hq
    by_cases hqN : q ∈ N
    · have hPatch : patch0 q = T0 q := if_pos hqN
      exact ((hq hqN).trans (hT0 q).symm).trans
        (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis) hPatch).symm
    · have hPatch : patch0 q =
          pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 0
            ((WithLp.ofLp y.val).1 0 q) := if_neg hqN
      exact (readout_pointTensor S.bundle S.adjoint S.metricData.metric q 0
        ((WithLp.ofLp y.val).1 0 q)).symm.trans
          (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis) hPatch).symm
  have hNative2 : (fun q : P => (WithLp.ofLp y.val).2 0 q) =ᵐ[S.measure]
      fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (patch2 q) := by
    filter_upwards [(ae_restrict_iff' hN).mp hLocal2] with q hq
    by_cases hqN : q ∈ N
    · have hPatch : patch2 q = T2 q := if_pos hqN
      exact ((hq hqN).trans (hT2 q).symm).trans
        (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis) hPatch).symm
    · have hPatch : patch2 q =
          pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
            ((WithLp.ofLp y.val).2 0 q) := if_neg hqN
      exact (readout_pointTensor S.bundle S.adjoint S.metricData.metric q 2
        ((WithLp.ofLp y.val).2 0 q)).symm.trans
          (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis) hPatch).symm
  have hR := hTargetPhysical y patch0 patch2 hNative0 hNative2
  have hOff : ∀ᵐ z ∂(volume : Measure V).restrict W,∃ hz : z ∈ Off,True :=
    same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value S hNu chart W hW
      (subset_closure.trans hWU) (fun _ => True) (Eventually.of_forall fun _ => True.intro)
  have hNonsingular :=
    same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions center L W
  have hRawCongr (p : ℕ) (T T' : ASDAdjoint.CovariantTensor S.bundle p)
      (z : Off) (hz : T (pc z)=T' (pc z)) :
      actualOriginalNativeTensorRawCoverRead S.bundle C p T z.val =
        actualOriginalNativeTensorRawCoverRead S.bundle C p T' z.val := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [actual_original_native_tensor_raw_cover_read_apply,
      actual_original_native_tensor_raw_cover_read_apply,hz]
  have hf0 : forcing [] = Rlow y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (j0 []) (j2 []),tau0.coeFn_compLpL (r0 []),
      tau2.coeFn_compLpL (r2 []),hZero0,hZero2,hR,hNonsingular.ae hOff,
      ae_restrict_mem hOpenHat.measurableSet] with z ha h0 h2 hz0 hz2 hr hzOff hzW
    obtain ⟨hzOff,_⟩ := hzOff
    let zz : Off := ⟨coord z,hzOff⟩
    have hzN : pc zz ∈ N := hWN zz hzW
    have hPatch0 : patch0 (pc zz)=T0 (pc zz) := by simp only [patch0,if_pos hzN]
    have hPatch2 : patch2 (pc zz)=T2 (pc zz) := by simp only [patch2,if_pos hzN]
    have hLiteral0 : literal 0 patch0 z=literal 0 T0 z := by
      dsimp only [literal]
      rw [hRawCongr 0 patch0 T0 zz hPatch0]
    have hLiteral2 : literal 2 patch2 z=literal 2 T2 z := by
      dsimp only [literal]
      rw [hRawCongr 2 patch2 T2 zz hPatch2]
    change (j0 []+j2 []) z = _
    rw [ha]
    change tau0.compLpL 2 flat (r0 []) z + tau2.compLpL 2 flat (r2 []) z = _
    rw [h0,h2,hz0,hz2,hr,hLiteral0,hLiteral2]
  exact ⟨a,u,forcing,T,ha,hu,hf,ha0,hu0,
    (fun j => hWords [j] (by simp)),hf0,hT,huLiteral'⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisHigherLocalNativeEquationReads
/- END preserved provider: OriginalASDMeasuredPRO002AxisHigherLocalNativeEquationReads -/

/- BEGIN preserved provider: OriginalASDMeasuredPRO002AxisGivenNeighborhoodLocalReferenceGain -/

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisHigherCompletedRows hiding V Word
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisHigherLocalNativeEquationReads hiding V Word
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisHigherLocalReferenceNativeReturn hiding V Word
open OriginalASDMeasuredPRO002AxisHigherNativeCutoff
open OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
open OriginalASDMeasuredPRO002AxisGivenNeighborhoodSignedCoefficients
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisGivenNeighborhoodLocalReferenceGain
universe u
abbrev V := Model 4

/-- The given original native reference equation only needs to hold on
one measurable physical neighborhood containing this exact enlarged axis
ball. The same chart, normalization, ball and cutoff are retained through
actual signed rows and original native admission. A single inverse bound
works for every order and every smaller retained threshold. -/
theorem same_given_axis_cell_lifts_its_original_native_solution_from_a_local_reference_equation :
    ∃ deltaBound > (0:ℝ),deltaBound < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions)
      (hP : Nonempty (ASDGeometry.Complement S.completion)),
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
    ∀ (delta : ℝ),delta ≤ deltaBound →
    ∀ (chart : Completion.Surface disk) (gOld : SmoothMetric V)
      (L : V ≃L[ℝ] V) (Vsmall : Set V),
      SameRetainedAxisNormalization S delta chart gOld L Vsmall →
      let C := S.atlas.charts chart
      let U := ASDGeometry.uniformizingSource G nu C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) nu C.chart
      let pc := fun z : Off => ASDAdjoint.coverPoint nu C.chart z
      let center := C.chart.chart.symm (Completion.surfaceMap disk chart)
      let back := fun z : V => L.symm (z-center)
    ∀ (R : ℝ),0 < R → Metric.closedBall center R ⊆ U →
      back '' Metric.closedBall center R ⊆ Vsmall →
    ∀ (chi : P → ℝ),Continuous chi →
      tsupport chi ⊆ Subtype.val ⁻¹'
        (ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R) →
    ∀ (ci : V → ℝ),ContDiff ℝ ∞ ci → HasCompactSupport ci →
      tsupport ci ⊆ Metric.ball center R →
      (∀ (j : ℤ) z,z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z)=ci z) →
      (∀ z : Off,ci z.val=chi (pc z)) →
    ∀ (N : Set P),MeasurableSet N →
      (∀ z : Off,z.val ∈ Metric.ball center R → pc z ∈ N) →
    ∀ (k : ℕ),∀ hk : 1 ≤ k,
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)) (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val=actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      ((fun q => (WithLp.ofLp (Pref x).val).1 0 q) =ᵐ[S.measure.restrict N]
        fun q => f0.val 0 q) →
      ((fun q => (WithLp.ofLp (Pref x).val).2 0 q) =ᵐ[S.measure.restrict N]
        fun q => f2.val 0 q) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi q : ℝ) ^ (2 : ℕ)) • old.val 0 q) ∧
      ∀ j : Fin ((k+1)+1),∀ᵐ q ∂S.measure,
        q.val ∉ ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R →
          high.val j q=0 := by
  classical
  have compactPacketP01L831 :=
    same_given_axis_normalization_and_ball_supply_their_actual_signed_periodic_coefficients.{u}
  -- BEGIN SAME_PACKET_CANDIDATE P01L831
  run_tac do
    let names : Array Lean.Name := #[`deltaBound, `hBound, `hBound16, `hGiven]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L831).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L831_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L831
  refine ⟨deltaBound,hBound,hBound16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom hP G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular delta hDelta chart gOld L Vsmall hNormalization
    C U Off pc center back R hR hQU hBackQ chi hChi hChiSupport
    ci hCi hCiCompact hCiBall hCiDeck hCiPhysical N hN hWN
    k hk SX TY Pref hPref old x hLow f0 f2 hLocal0 hLocal2
  let coord := fun z : V => center+L z
  let W := Metric.ball center R
  let O := coord ⁻¹' W
  let flat := (volume : Measure V).restrict O
  let Kc := back '' Metric.closedBall center R
  let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics chart)
    (S.metricData.normalConnections chart) (hGeom.metric.2.1.2.1 chart)
  let gram := fun z : V => affineCoverGram (CovariantSobolev.metricGram gc (coord z)) L
  have compactPacketP01L856 :=
    hGiven S hGeom delta hDelta chart gOld L Vsmall hNormalization R hR hQU hBackQ
  -- BEGIN SAME_PACKET_CANDIDATE P01L856
  run_tac do
    let names : Array Lean.Name := #[`_hGSmooth, `_hGPos, `_hGSmall, `epsilon, `hSign, `hOrientation, `hCoeffs]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L856).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L856_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L856
  let q0 : P := Classical.choice hP
  have hW : IsOpen W := Metric.isOpen_ball
  have hWCompact : IsCompact (closure W) :=
    (isCompact_closedBall center R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hWU : closure W ⊆ U := Metric.closure_ball_subset_closedBall.trans hQU
  have hTarget (z : Off) (_hz : z.val ∈ closure W) :
      pc z ∈ (originalComplementAdaptedChart G C.chart q0).target := by
    rw [original_complement_adapted_chart_target]
    change ASDGeometry.uniformizingMap G nu C.chart z.val ∈ C.chart.chart.target
    exact C.chart.chart.map_source z.property.1
  have compactPacketP01L869 :=
    same_original_Pa_has_its_actual_completed_signed_axis_physical_rows
      S hNu hGeom hP isR hRegular chart
  -- BEGIN SAME_PACKET_CANDIDATE P01L869
  run_tac do
    let names : Array Lean.Name := #[`f, `hf, `hfPositive, `_hfValue, `B, `hB, `hCompleted]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L869).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L869_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L869
  let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1:ℝ)
  let kappa := fun c d l : Fin 3 => basis.repr
    (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
  let Gamma := fun (z : V) (j i o : Fin 4) =>
    (L.symm (originalCoverChristoffelLinear gc (coord z) (L (dir j)) (L (dir i)))).ofLp o
  let phi := fun z : V => f (coord z)
  let Aref := fun (z : V) (c : Fin 3) (j : Fin 4) =>
    basis.repr (originalModelAdjointCoefficientRecovery (B (coord z) (L (dir j)))) (idx c)
  let Atotal := fun (z : V) (c : Fin 3) (j : Fin 4) => Aref z c j + basis.repr
    (actualOriginalNativeTensorRawCoverRead S.bundle C 1
      (0 : ASDAdjoint.CovariantTensor S.bundle 1) (coord z) ![L (dir j)]) (idx c)
  have compactPacketP01L885 :=
    hCompleted q0 center L W hW hWCompact hWU hTarget epsilon hOrientation 0 SX TY Pref hPref
  -- BEGIN SAME_PACKET_CANDIDATE P01L885
  run_tac do
    let names : Array Lean.Name := #[`read, `Rlow, `hReadWeak, `hReadPhysical, `hTargetPhysical, `hPhysicalRow]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L885).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L885_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L885
  let aNative : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (k+3) := ⟨0,by
    rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+3)]
    exact (originalNativeSobolevSubmodule S 1 (k+3)).zero_mem⟩
  have hAPhysical : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (k+3) (fun _ => 1) aNative
        (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
    unfold ASDDomains.PhysicalRealization
    have hZero : ∀ᵐ q ∂S.measure,aNative.val 0 q=0 := Lp.coeFn_zero _ 2 S.measure
    filter_upwards [hZero] with q hq
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor S.bundle 1) q =
        (1:ℝ) • aNative.val 0 q
    rw [hq,smul_zero]
    apply PiLp.ext
    intro i
    simp [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout]
  have compactPacketP01L904 :=
    same_original_higher_axis_data_retains_its_completed_reads_from_local_forcing
      S hNu hGeom chart q0 center L W hW hWCompact hWU hTarget SX TY read Rlow
        hReadWeak hReadPhysical hTargetPhysical (k+3) k hk aNative 0 hAPhysical
          old x hLow f0 f2 (Pref x) N hN hWN hLocal0 hLocal2
  -- BEGIN SAME_PACKET_CANDIDATE P01L904
  run_tac do
    let names : Array Lean.Name := #[`_a, `u, `forcing, `T, `_ha, `hu, `hfWeak, `_ha0, `hu0, `hu1, `hf0, `hT, `huLiteral]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L904).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L904_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L904
  have compactPacketP01L909 :=
    hCoeffs B f hB hf hfPositive
  -- BEGIN SAME_PACKET_CANDIDATE P01L909
  run_tac do
    let names : Array Lean.Name := #[`Aper, `Bper, `hAper, `hBper, `hPeriodic, `hMatch, `hSmall]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP01L909).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P01L909_{i}"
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
  -- END SAME_PACKET_CANDIDATE P01L909
  have hBackCoord (z : V) : back (coord z)=z := by
    simp only [back,coord,add_sub_cancel_left,L.symm_apply_apply]
  have hOKc : O ⊆ Kc := fun z hz =>
    ⟨coord z,Metric.ball_subset_closedBall hz,hBackCoord z⟩
  have hOpen : IsOpen O := hW.preimage (continuous_const.add L.continuous)
  have hOff : ∀ᵐ z ∂(volume : Measure V).restrict W,∃ hz : z ∈ Off,True :=
    same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value S hNu chart W hW
      (subset_closure.trans hWU) (fun _ => True) (Eventually.of_forall fun _ => True.intro)
  have hNonsingular :=
    same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions center L W
  have hRow : (fun z => (∑ j : Fin 4,Aper j z (u [j] z))+Bper z (u [] z))
      =ᵐ[flat] fun z => forcing [] z := by
    filter_upwards [hPhysicalRow x,hNonsingular.ae hOff,
      ae_restrict_mem hOpen.measurableSet] with z hz hzOff hzO
    obtain ⟨hzOff,_⟩ := hzOff
    let zz : Off := ⟨coord z,hzOff⟩
    have hRawZero : actualOriginalNativeTensorRawCoverRead S.bundle C 1
        (0 : ASDAdjoint.CovariantTensor S.bundle 1) zz.val=0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      rw [actual_original_native_tensor_raw_cover_read_apply]
      simp
    have hAtotal : Atotal z=Aref z := by
      funext c j
      change Aref z c j + _=Aref z c j
      rw [hRawZero]
      simp
    have hLower : signedLowerCoefficient kappa gram epsilon Gamma Atotal phi z =
        signedLowerCoefficient kappa gram epsilon Gamma Aref phi z := by
      unfold signedLowerCoefficient
      rw [hAtotal]
    obtain ⟨hA,hBLocal⟩ := hMatch z (hOKc hzO)
    have hRowLocal : Rlow (Pref x) z =
        (∑ j : Fin 4,signedPrincipal (gram z) epsilon j (read [j] x z)) +
          signedLowerCoefficient kappa gram epsilon Gamma Atotal phi z (read [] x z) := hz
    have hA' : ∀ j : Fin 4,Aper j z = signedPrincipal (gram z) epsilon j := fun j => hA j
    have hB' : Bper z = signedLowerCoefficient kappa gram epsilon Gamma Aref phi z := hBLocal
    simpa only [hA',hB',hu0,hu1,hf0,hLower] using hRowLocal.symm
  obtain ⟨r,hr,hrR,hCiInner⟩ := same_compact_cover_support_has_an_original_strict_inner_radius
    center R hR (tsupport ci) hCiCompact hCiBall
  have hBox : Kc ⊆ {z : V | ∀ i : Fin 4,z.ofLp i ∈ Ioo (-Real.pi) Real.pi} := by
    rcases hNormalization with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hVUbox,_⟩
    exact fun z hz => (hVUbox (subset_closure (hBackQ hz))).2
  exact same_given_local_reference_row_returns_the_original_axis_square_patch
    S hFrame hNu hGeom hP chart L R r hr hrR hQU hBox chi hChi hChiSupport
      ci hCi hCiCompact hCiInner hCiDeck hCiPhysical epsilon hSign Aper Bper
        hAper (fun j n z => (hPeriodic n z).1 j) hBper
        (fun n z => (hPeriodic n z).2) hSmall k hk old T hT u forcing hu hfWeak huLiteral hRow

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisGivenNeighborhoodLocalReferenceGain
/- END preserved provider: OriginalASDMeasuredPRO002AxisGivenNeighborhoodLocalReferenceGain -/

/- Close only the preserved provider's previously open anonymous sections. -/
end
end
end
end
end CompactLocalReferenceProofUnit1
