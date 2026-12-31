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
import Pro002V004.CompactSplit20261204V001.Part06

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit3

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
open OriginalASDMeasuredPRO002AxisGivenNeighborhoodLocalReferenceGain
open OriginalASDMeasuredPRO002OrdinaryLocalCompactReferenceGain
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalNeighborhoodNativeCells
universe u

/-- The original normalization, enlarged ball, and scalar lift are all
retained in the same physical neighborhood. This is an internal description
of cells constructed before a finite subcover is selected. -/
def ActualAxisLocalCell
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (delta : ℝ)
    (W : Set (Completion.Ambient disk))
    (chi : ASDGeometry.Complement S.completion → ℝ) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  ∃ (s : Completion.Surface disk) (gc : SmoothMetric (Model 4))
    (L : Model 4 ≃L[ℝ] Model 4) (Vsmall : Set (Model 4)),
    SameRetainedAxisNormalization S delta s gc L Vsmall ∧
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G nu C.chart
    let F := ASDGeometry.uniformizingMap G nu C.chart
    let center := C.chart.chart.symm (Completion.surfaceMap disk s)
    let back := fun z : Model 4 => L.symm (z-center)
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall center R ⊆ U ∧
      back '' Metric.closedBall center R ⊆ Vsmall ∧
      F '' Metric.closedBall center R ⊆ W ∧
      ∃ ci : Model 4 → ℝ,
        ContDiff ℝ ∞ ci ∧ HasCompactSupport ci ∧
        tsupport ci ⊆ Metric.ball center R ∧
        (∀ (j : ℤ) z,z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z)=ci z) ∧
        (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
          ci z.val=chi (ASDAdjoint.coverPoint nu C.chart z)) ∧
        tsupport chi ⊆ (fun p : P => p.val) ⁻¹' (F '' Metric.closedBall center R)

/-- A finite actual neighborhood partition lifts the original local reference
equation. The supplied forcing is read only on that same neighborhood. -/
theorem same_finite_actual_neighborhood_cells_lift_the_original_local_reference_equation :
    ∃ delta > (0:ℝ),delta < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions)
      (hP : Nonempty (ASDGeometry.Complement S.completion)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p : P,0 < S.weight p) →
    ∀ (W : Set (Completion.Ambient disk)),IsOpen W →
    ∀ (q : ℕ) (chi : Fin q → P → ℝ) (beta : P → ℝ),
      (∀ i,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i)) →
      (∀ p : P,∑ i,(chi i p)^2=(beta p)^2) →
      (∀ i,ActualAxisLocalCell S delta W (chi i) ∨
        (HasCompactSupport (chi i) ∧ tsupport (chi i) ⊆ (fun p : P => p.val) ⁻¹' W)) →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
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
      ((fun p => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 p,
          (WithLp.ofLp (Pref x).val).2 0 p)) =ᵐ[S.measure.restrict ((fun p : P => p.val) ⁻¹' W)]
        fun p => WithLp.toLp 2 (f0.val 0 p,f2.val 0 p)) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      (fun p => high.val 0 p) =ᵐ[S.measure] fun p => ((beta p : ℝ) ^ (2 : ℕ)) • old.val 0 p := by
  classical
  have compactPacketP07L137 :=
    same_given_axis_cell_lifts_its_original_native_solution_from_a_local_reference_equation.{u}
  -- BEGIN SAME_PACKET_CANDIDATE P07L137
  run_tac do
    let names : Array Lean.Name := #[`delta, `hDelta, `hDelta16, `hAxis]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP07L137).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P07L137_{i}"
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
  -- END SAME_PACKET_CANDIDATE P07L137
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom hP G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular hWeight hPositive W hW q chi beta hChi hSquare hCell
    k hk SX TY Pref hPref old x hLow f0 f2 hForcing
  let N : Set P := (fun p : P => p.val) ⁻¹' W
  have hN : IsOpen N := hW.preimage continuous_subtype_val
  have hLocal0 : (fun p => (WithLp.ofLp (Pref x).val).1 0 p) =ᵐ[S.measure.restrict N]
      fun p => f0.val 0 p := by
    filter_upwards [hForcing] with p hp
    exact congrArg (fun v => (WithLp.ofLp v).1) hp
  have hLocal2 : (fun p => (WithLp.ofLp (Pref x).val).2 0 p) =ᵐ[S.measure.restrict N]
      fun p => f2.val 0 p := by
    filter_upwards [hForcing] with p hp
    exact congrArg (fun v => (WithLp.ofLp v).2) hp
  have hEach (i : Fin q) : ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      (fun p => high.val 0 p) =ᵐ[S.measure] fun p => ((chi i p : ℝ) ^ (2 : ℕ)) • old.val 0 p := by
    rcases hCell i with hAxisCell | ⟨hCompact,hSupport⟩
    · rcases hAxisCell with ⟨s,gc,L,Vsmall,hNormalization,R,hR,hQU,hBackQ,hFQ,
        ci,hCi,hCiCompact,hCiBall,hDeck,hRead,hSupport⟩
      have compactPacketP07L167 :=
        hAxis S hFrame hNu hGeom hP isR hRegular delta le_rfl
          s gc L Vsmall hNormalization R hR hQU hBackQ (chi i) (hChi i).continuous
          hSupport ci hCi hCiCompact hCiBall hDeck hRead N hN.measurableSet
          (fun z hz => hFQ ⟨z.val,Metric.ball_subset_closedBall hz,rfl⟩)
          k hk SX TY Pref hPref old x hLow f0 f2 hLocal0 hLocal2
      -- BEGIN SAME_PACKET_CANDIDATE P07L167
      let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) := compactPacketP07L167.choose
      have hHigh : (fun p => high.val 0 p) =ᵐ[S.measure]
          fun p => ((chi i p : ℝ) ^ (2 : ℕ)) • old.val 0 p := compactPacketP07L167.choose_spec.1
      have _hSupportHigh := compactPacketP07L167.choose_spec.2
      -- END SAME_PACKET_CANDIDATE P07L167
      exact ⟨high,hHigh⟩
    · have compactPacketP07L174 :=
        same_original_local_reference_equation_lifts_every_compact_regular_cutoff
          S hFrame hGeom (Nat.ne_of_gt hNu) hWeight hPositive N hN
          (chi i) (hChi i) hCompact hSupport k hk SX TY Pref hPref
          old x hLow f0 f2 hForcing
      -- BEGIN SAME_PACKET_CANDIDATE P07L174
      let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) := compactPacketP07L174.choose
      have hHigh : (fun p => high.val 0 p) =ᵐ[S.measure]
          fun p => ((chi i p : ℝ) ^ (2 : ℕ)) • old.val 0 p := compactPacketP07L174.choose_spec.1
      have _hSupportHigh := compactPacketP07L174.choose_spec.2
      -- END SAME_PACKET_CANDIDATE P07L174
      exact ⟨high,hHigh⟩
  choose patch hRead using hEach
  let Z := originalNativeSobolevSubmodule S 1 (k+1)
  let total : ASDDomains.JetSpace S.measure 1 (k+1) := ∑ i : Fin q,(patch i).val
  have hTotal : total ∈ Z := by
    apply Z.sum_mem
    intro i _
    change (patch i).val ∈ originalNativeSobolevSubmodule S 1 (k+1)
    exact Eq.mpr (congrArg
      (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) => (patch i).val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
      (patch i).property
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) := ⟨total,by
    exact Eq.mp (congrArg
      (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) => total ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1))) hTotal⟩
  let zeroRead := PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun j : Fin (k+2) => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) (0 : Fin (k+2))
  have hZero : zeroRead total=∑ i : Fin q,zeroRead (patch i).val := by
    dsimp only [total]
    rw [map_sum]
  refine ⟨high,?_⟩
  have hAll : ∀ᵐ p ∂S.measure,∀ i : Fin q,
      (patch i).val 0 p=((chi i p : ℝ) ^ (2 : ℕ)) • old.val 0 p := ae_all_iff.mpr hRead
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin q => zeroRead (patch i).val),hAll] with p hSum hLocal
  change zeroRead total p=_
  rw [hZero]
  calc
    _ = ∑ i : Fin q,(patch i).val 0 p := by
      simpa only [Finset.sum_apply,zeroRead,PiLp.proj_apply] using hSum
    _ = ∑ i : Fin q,(chi i p)^2 • old.val 0 p :=
      Finset.sum_congr rfl (fun i _ => hLocal i)
    _ = (∑ i : Fin q,(chi i p)^2) • old.val 0 p := by rw [Finset.sum_smul]
    _ = _ := by rw [hSquare p]

end Pro002V004.OriginalNeighborhoodNativeCells
end
end CompactLocalReferenceProofUnit3
