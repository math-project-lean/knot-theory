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
import Pro002V004.CompactSplit20261204V001.Part03

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit2
section OrdinaryLocalProofUnit3
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
open OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDMeasuredPRO002SignedOrdinaryCompletedRows
open OriginalASDMeasuredPRO002SignedActualOrdinaryGain
open OriginalASDMeasuredPRO002SignedOrdinaryNativePatch
open OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
open OriginalASDMeasuredPRO002SameNativePhysicalRepresentative
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalNativeSolutionGain
universe u

/-- The original ordinary equation restricted to its actual larger physical
ball raises the same native solution on the supplied smaller square cutoff.
The restricted equation concerns literal native zero rows, and all weak
regularity still comes from the supplied original native vectors. This is
an internal localization theorem for the actual translated end equation. -/
theorem same_local_original_ordinary_equation_lifts_its_given_native_solution_one_order
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P,0 < S.weight q) →
    ∃ delta > (0 : ℝ), delta < 1/16 ∧
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => e anchor+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let dir := fun (z : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i
    ∀ (Uhat : Set (Model 4)), IsOpen Uhat → IsCompact (closure Uhat) →
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Uhat ⊆ physicalOpenBox →
    ∀ (epsilon : ℝ), epsilon = 1 ∨ epsilon = -1 →
      (∀ z ∈ Uhat,ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
        Matrix.det (frameMat z) = epsilon * Real.sqrt (Matrix.det (gram z))) →
      (∀ z ∈ Uhat,∀ i j : Fin 4,
        |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) →
    ∀ (R r : ℝ), 0 < r → r < R → Metric.closedBall (0 : Model 4) R ⊆ Uhat →
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ Metric.ball (0 : Model 4) r →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ qMap '' Q →
    ∀ (s k : ℕ) (hs : 4 ≤ s) (hk : 1 ≤ k), k < s →
    ∀ (aNative : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 s)
      (aPhys : ASDAdjoint.CovariantTensor S.bundle 1),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 s (fun _ => 1) aNative aPhys →
    ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)) (Pa : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight (fun q => freeze q • aPhys q) SX TY Pa →
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pa x).val).1 0 q,
          (WithLp.ofLp (Pa x).val).2 0 q)) =ᵐ[S.measure.restrict
            (e.source ∩ e ⁻¹' (coord '' Metric.ball (0 : Model 4) R))]
        fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q)) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      ((fun q => (high : ASDDomains.JetSpace S.measure 1 (k+1)) 0 q) =ᵐ[S.measure]
        fun q => ((chi q : ℝ) ^ (2 : ℕ)) • (old : ASDDomains.JetSpace S.measure 1 k) 0 q) ∧
      (∀ j : Fin (k+2),∀ᵐ q ∂S.measure,q ∉ tsupport chi →
        (high : ASDDomains.JetSpace S.measure 1 (k+1)) j q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P,NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P,InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P,NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P,IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P,FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P,CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P,NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P,InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P,NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro hWeight hWeightPos
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let colorIdx := fun i : Fin 3 => Fin.cast color_dimension.symm i
  let κ := fun (i j l : Fin 3) =>
    b.repr (originalModelCommutatorBilinear (b (colorIdx j)) (b (colorIdx l))) (colorIdx i)
  have compactPacketP04L176 :=
    actual_source_frames_lift_the_same_signed_ordinary_physical_solution S hFrame hGeom hν κ
  -- BEGIN SAME_PACKET_CANDIDATE P04L176
  run_tac do
    let names : Array Lean.Name := #[`delta, `hDelta, `hDelta16, `hGain]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L176).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L176_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L176
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro anchor L e coord qMap dir gram frameMat Uhat hUhat hCompactUhat hChartUhat hBox
    epsilon hSign hVolume hInverse R r hr hrR hRU Q hQ hQr chi hChi hChiQ
    s k hs hk hks aNative aPhys hAPhysical freeze hFreeze SX TY Pa hPa old x hLow f0 f2 hForcing
  have compactPacketP04L182 :=
    same_original_Pa_has_its_actual_completed_signed_ordinary_physical_rows
      S hGeom hWeight hWeightPos color_dimension anchor L Uhat hUhat hCompactUhat hChartUhat
        epsilon hVolume
  -- BEGIN SAME_PACKET_CANDIDATE P04L182
  run_tac do
    let names : Array Lean.Name := #[`gV, `A0, `hGram, `hPositiveGram, `hMetric, `hPhi, `hPhiPos, `hA0, `hA0Value, `hGamma, `hRows]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L182).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L182_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L182
  let Γ := fun (z : Model 4) (i j l : Fin 4) =>
    (originalCoverChristoffelLinear gV z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).ofLp l
  let φ := fun z : Model 4 => S.weight (qMap z)
  let t := fun z : Model 4 => freeze (qMap z)
  let O := Metric.ball (0 : Model 4) R
  have hO : IsOpen O := Metric.isOpen_ball
  have hCompactO : IsCompact (closure O) :=
    (isCompact_closedBall (0 : Model 4) R).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  have hOU : closure O ⊆ Uhat := Metric.closure_ball_subset_closedBall.trans hRU
  have hTarget (z : Model 4) (hz : z ∈ Uhat) : coord z ∈ e.target :=
    (hChartUhat (subset_closure hz)).1
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hQMap (z : Model 4) (hz : z ∈ Uhat) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap z := by
    have hInv := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) anchor
      (coord z) (hTarget z hz)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 4) anchor).mem_nhds (hTarget z hz))
    exact hInv.comp z hCoord.contMDiff.contMDiffAt
  have ht : ContDiffOn ℝ ∞ t Uhat := fun z hz =>
    ((hFreeze.contMDiffAt.comp z (hQMap z hz)).contDiffAt).contDiffWithinAt
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let rho := fun z : Model 4 => jac * AdjointCoordinateDensity.density
    S.completion S.metricData.metric anchor (coord z)
  let Omega := e.source ∩ e ⁻¹' (coord '' O)
  let flat := (volume : Measure (Model 4)).restrict O
  let phys := flat.withDensity (fun z => ENNReal.ofReal (rho z))
  have compactAndP04L293 :=
    OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume.same_original_metric_volume_supplies_its_actual_affine_physical_measure
      S.completion S.metricData.metric S.measure hGeom.volume anchor L Uhat hUhat hTarget
  have _hJac := compactAndP04L293.1
  have hRho := compactAndP04L293.2.1
  have hRhoPos := compactAndP04L293.2.2.1
  have _compactAndUnusedP04L2933 := compactAndP04L293.2.2.2
  have hMeasured : Measure.map qMap phys = S.measure.restrict Omega :=
    (OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume.same_original_metric_volume_supplies_its_actual_affine_physical_measure
      S.completion S.metricData.metric S.measure hGeom.volume anchor L O hO
        (fun z hz => hTarget z (hOU (subset_closure hz)))).2.2.2
  have compactAndP04L300 := hRows aPhys freeze
  have _hPrincipal := compactAndP04L300.1
  have hCompleted := compactAndP04L300.2
  have compactPacketP04L221 :=
    hCompleted O hO hCompactO hOU hRho hRhoPos hMeasured SX TY hPa.1 hPa.2.1 Pa hPa
  -- BEGIN SAME_PACKET_CANDIDATE P04L221
  run_tac do
    let names : Array Lean.Name := #[`J0, `JD, `Rlow, `hCore, `hWeak, `hTargetPhysical, `hPhysicalRow]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L221).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L221_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L221
  let fiber := fun z : Model 4 =>
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).continuousLinearMapAt ℝ (qMap z)
  let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (z : Model 4) =>
    (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p =>
      b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p)
  let read := fun (T : ASDAdjoint.CovariantTensor S.bundle 1) (z : Model 4) =>
    (WithLp.toLp 2 (fun i : Fin 3 × Fin 4 =>
      b.repr (fiber z (T (qMap z) ![dir z i.2])) (colorIdx i.1)) : Twelve)
  have hOneRead (T : ASDAdjoint.CovariantTensor S.bundle 1) (z : Model 4) :
      oneReadTwelve color_dimension (lit 1 T z) = read T z := by
    apply PiLp.ext
    intro i
    rw [oneReadTwelve_value]
    change b.repr (fiber z (T (qMap z) (fun _ : Fin 1 => dir z i.2))) (colorIdx i.1) = _
    change b.repr (fiber z (T (qMap z) (fun _ : Fin 1 => dir z i.2))) (colorIdx i.1) =
      b.repr (fiber z (T (qMap z) ![dir z i.2])) (colorIdx i.1)
    have hVec : (fun _ : Fin 1 => dir z i.2) = ![dir z i.2] := by
      funext j
      fin_cases j
      rfl
    rw [hVec]
  have hCore0 (b0 : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1) (z : SX)
      (hz : z.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 b0) :
      (fun w => J0 z w) =ᵐ[flat] fun w => oneReadTwelve color_dimension (lit 1 b0.val.val w) := by
    filter_upwards [(hCore b0 z hz).2.1] with w hw
    exact hw.trans (hOneRead b0.val.val w).symm
  let NativeK := originalNativeSobolevSubmodule S 1 k
  have hNativeK := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  let down : NativeK →L[ℝ] SX :=
    ((actualOriginalJetRestriction S 1 1 k hk).comp NativeK.subtypeL).codRestrict SX
      (fun z => by
        change actualOriginalJetRestriction S 1 1 k hk z.val ∈ (SX : Set _)
        apply Eq.mpr (congrArg (fun A : Set (ASDLinearization.SourceSpace S.measure 1) =>
          actualOriginalJetRestriction S 1 1 k hk z.val ∈ A) hPa.1)
        apply actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) =>
          z.val ∈ A) hNativeK) z.property)
  let oldK : NativeK := ⟨old.val,Eq.mpr
    (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) => old.val ∈ A)
      hNativeK) old.property⟩
  have hDown : down oldK = x := by
    apply Subtype.ext
    exact hLow.symm
  have compactPacketP04L268 := same_original_native_vector_has_its_literal_physical_tensor
    S 1 k (fun _ => 1) old
  -- BEGIN SAME_PACKET_CANDIDATE P04L268
  run_tac do
    let names : Array Lean.Name := #[`T, `hTPhysical, `hTZero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L268).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L268_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L268
  have compactPacketP04L270 :=
    same_original_higher_source_has_its_actual_physical_hom_zero_and_first_reads
      S hGeom hWeight hWeightPos anchor L Uhat O hUhat hO hCompactO hOU
        (subset_closure.trans hChartUhat) hRho hRhoPos hMeasured color_dimension k hk
        SX NativeK hNativeK down (fun _ => rfl) J0 JD hCore0 hWeak oldK T
        (fun q => by simpa only [one_smul] using hTZero q)
  -- BEGIN SAME_PACKET_CANDIDATE P04L270
  run_tac do
    let names : Array Lean.Name := #[`u, `hu, `hu0, `hu1, `huLiteral]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L270).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L270_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L270
  rw [hDown] at hu0 hu1
  have compactPacketP04L277 := same_original_rough_physical_connection_has_its_literal_twelve_weak_jets
    S hGeom hWeight hWeightPos anchor L Uhat O hUhat hO hCompactO hOU
      (subset_closure.trans hChartUhat) hRho hRhoPos hMeasured color_dimension s aNative aPhys hAPhysical
  -- BEGIN SAME_PACKET_CANDIDATE P04L277
  run_tac do
    let names : Array Lean.Name := #[`a, `ha, `ha0]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L277).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L277_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L277
  have hRCore (b0 : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 0)
      (b2 : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 0) (y : TY)
      (hy : y.val = WithLp.toLp 2
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 0 b0,
         ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 0 b2)) :
      (fun z => Rlow y z) =ᵐ[flat] fun z =>
        scalarReadTwelve color_dimension (lit 0 b0.val.val z) + twoReadTwelve color_dimension (lit 2 b2.val.val z) := by
    exact hTargetPhysical y (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 b0) (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 b2) hy b0.val.val b2.val.val
      (same_original_core_has_its_literal_unweighted_physical_realization S 0 0 b0 _ rfl)
      (same_original_core_has_its_literal_unweighted_physical_realization S 2 0 b2 _ rfl)
  have compactPacketP04L294 :=
    OriginalASDMeasuredPRO002OrdinaryLocalTargetWeakForcing.same_original_higher_target_components_have_the_same_local_physical_forcing
      S hGeom hWeight hWeightPos anchor L Uhat O hUhat hO hCompactO hOU
        (subset_closure.trans hChartUhat) hRho hRhoPos hMeasured color_dimension TY hPa.2.1
        Rlow hRCore k f0 f2 (Pa x) hForcing
  -- BEGIN SAME_PACKET_CANDIDATE P04L294
  run_tac do
    let names : Array Lean.Name := #[`forcing, `hForcingWeak, `hForcingZero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L294).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L294_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L294
  have hActualRow : SameSignedOrdinaryPhysicalRow κ gram epsilon Γ A0 φ t O a u forcing := by
    filter_upwards [hPhysicalRow x,ha0] with z hz haZ
    change forcing [] z = _
    rw [hForcingZero,hu0]
    simp only [hu1]
    rw [haZ,hOneRead]
    simp only [ContinuousLinearMap.sum_apply] at hz
    exact hz
  have hSmallBallU : (fun z : Model 4 => e anchor+L z) '' Metric.ball (0 : Model 4) r ⊆
      AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor := by
    rintro _ ⟨z,hz,rfl⟩
    exact hChartUhat (subset_closure
      (hRU (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrR.le hz))))
  let originalQ := coord '' Q
  let window := e.source ∩ e ⁻¹' originalQ
  have hChiWindow : tsupport chi ⊆ window := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := hChiQ hq
    have hTargetZ := (hSmallBallU ⟨z,hQr hz,rfl⟩).1
    refine ⟨e.map_target hTargetZ,?_⟩
    change e (qMap z) ∈ coord '' Q
    rw [e.right_inv hTargetZ]
    exact ⟨z,hz,rfl⟩
  let square := fun q : P => (chi q)^2
  have hSquare : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ square := hChi.pow 2
  have hSquareSupport : tsupport square ⊆ tsupport chi := by
    apply closure_minimal _ (isClosed_tsupport chi)
    intro q hq
    apply subset_tsupport chi
    intro he
    apply hq
    change (chi q)^2 = 0
    rw [he,zero_pow (by decide : 2 ≠ 0)]
  have compactPacketP04L333 := hGain Uhat gram epsilon Γ A0 φ t hUhat hBox hSign
    hGram hGamma hA0 hPhi ht (fun z hz => ⟨hPositiveGram z hz,hInverse z hz,hPhiPos z hz⟩)
    R r hr hrR hRU anchor (e anchor) L hSmallBallU Q hQ hQr square hSquare
      (hSquareSupport.trans hChiWindow) s k k hs hk hks old T hTPhysical
      a u forcing ha hu hForcingWeak hActualRow huLiteral
  -- BEGIN SAME_PACKET_CANDIDATE P04L333
  run_tac do
    let names : Array Lean.Name := #[`high, `hZero, `hSupport]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L333).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L333_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L333
  refine ⟨high,hZero,?_⟩
  intro j
  filter_upwards [hSupport j] with q hq
  intro hNot
  exact hq (fun hs => hNot (hSquareSupport hs))

/-- The local reference equation is the zero added-connection case on the
same larger physical ball. It retains the original cutoff square and every
native support slot at arbitrary order. -/
theorem same_local_original_ordinary_reference_equation_lifts_its_given_native_solution_one_order
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P,0 < S.weight q) →
    ∃ delta > (0 : ℝ), delta < 1/16 ∧
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => e anchor+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let dir := fun (z : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i
    ∀ (Uhat : Set (Model 4)), IsOpen Uhat → IsCompact (closure Uhat) →
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Uhat ⊆ physicalOpenBox →
    ∀ (epsilon : ℝ), epsilon = 1 ∨ epsilon = -1 →
      (∀ z ∈ Uhat,ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
        Matrix.det (frameMat z) = epsilon * Real.sqrt (Matrix.det (gram z))) →
      (∀ z ∈ Uhat,∀ i j : Fin 4,
        |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) →
    ∀ (R r : ℝ), 0 < r → r < R → Metric.closedBall (0 : Model 4) R ⊆ Uhat →
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ Metric.ball (0 : Model 4) r →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ qMap '' Q →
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
          (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict
            (e.source ∩ e ⁻¹' (coord '' Metric.ball (0 : Model 4) R))]
        fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q)) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      ((fun q => (high : ASDDomains.JetSpace S.measure 1 (k+1)) 0 q) =ᵐ[S.measure]
        fun q => ((chi q : ℝ) ^ (2 : ℕ)) • (old : ASDDomains.JetSpace S.measure 1 k) 0 q) ∧
      (∀ j : Fin (k+2),∀ᵐ q ∂S.measure,q ∉ tsupport chi →
        (high : ASDDomains.JetSpace S.measure 1 (k+1)) j q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro hWeight hWeightPos
  have compactPacketP04L412 :=
    same_local_original_ordinary_equation_lifts_its_given_native_solution_one_order
      S hFrame hGeom hν hWeight hWeightPos
  -- BEGIN SAME_PACKET_CANDIDATE P04L412
  run_tac do
    let names : Array Lean.Name := #[`delta, `hDelta, `hDelta16, `hGain]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L412).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L412_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L412
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro anchor L e coord qMap dir gram frameMat Uhat hUhat hCompactUhat hChartUhat hBox
    epsilon hSign hVolume hInverse R r hr hrR hRU Q hQ hQr chi hChi hChiQ
    k hk SX TY Pref hPref old x hLow f0 f2 hForcing
  let aNative : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (k+3) := ⟨0,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+3)) =>
      (0 : ASDDomains.JetSpace S.measure 1 (k+3)) ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+3)))
      (originalNativeSobolevSubmodule S 1 (k+3)).zero_mem⟩
  have compactPacketP04L425 := same_original_native_vector_has_its_literal_physical_tensor
    S 1 (k+3) (fun _ => 1) aNative
  -- BEGIN SAME_PACKET_CANDIDATE P04L425
  run_tac do
    let names : Array Lean.Name := #[`aPhys, `hAPhysical, `_hAZero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP04L425).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P04L425_{i}"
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
  -- END SAME_PACKET_CANDIDATE P04L425
  have hFrozen : (fun q : P => (0 : ℝ) • aPhys q) =
      (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
    funext q
    exact zero_smul ℝ (aPhys q)
  have hPrefFrozen : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1 S.weight (fun q : P => (0 : ℝ) • aPhys q)
        SX TY Pref := by
    rw [hFrozen]
    exact hPref
  exact hGain anchor L Uhat hUhat hCompactUhat hChartUhat hBox epsilon hSign hVolume hInverse
    R r hr hrR hRU Q hQ hQr chi hChi hChiQ (k+3) k (by omega) hk (by omega)
      aNative aPhys hAPhysical (fun _ => 0) contMDiff_const SX TY Pref hPrefFrozen
      old x hLow f0 f2 hForcing

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalNativeSolutionGain
end

#print axioms KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalNativeSolutionGain.same_local_original_ordinary_reference_equation_lifts_its_given_native_solution_one_order
end OrdinaryLocalProofUnit3
end CompactLocalReferenceProofUnit2
