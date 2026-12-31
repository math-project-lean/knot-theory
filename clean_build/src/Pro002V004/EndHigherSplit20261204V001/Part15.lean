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
import Pro002V004.EndHigherSplit20261204V001.Part14

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit15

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
open Pro002V004.OriginalEndNeighborhoodNativePartition
open Pro002V004.OriginalNeighborhoodNativeCells
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalCompactPlateauSupportedNativeGain
universe u

/-- The same finite native neighborhood construction retains all jet support.
Every axis ball lies in W, and every ordinary cutoff is supported in W.
The actual original native sum therefore vanishes outside W in every slot. -/
theorem same_finite_actual_neighborhood_cells_lift_the_original_local_reference_equation_with_native_support :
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
      ((fun p => high.val 0 p) =ᵐ[S.measure] fun p => ((beta p : ℝ) ^ (2 : ℕ)) • old.val 0 p) ∧
      ∀ j : Fin (k+2), ∀ᵐ p ∂S.measure, p.val ∉ W → high.val j p = 0 := by
  classical
  have endHigherPacketP15L105 :=
    same_given_axis_cell_lifts_its_original_native_solution_from_a_local_reference_equation.{u}
  run_tac do
    let names : Array Lean.Name := #[`delta, `hDelta, `hDelta16, `hAxis]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP15L105).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P15L105_{i}"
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
      ((fun p => high.val 0 p) =ᵐ[S.measure] fun p => ((chi i p : ℝ) ^ (2 : ℕ)) • old.val 0 p) ∧
      ∀ j : Fin (k+2), ∀ᵐ p ∂S.measure, p.val ∉ W → high.val j p = 0 := by
    rcases hCell i with hAxisCell | ⟨hCompact,hSupport⟩
    · have endHigherPacketP15L134 := hAxisCell
      run_tac do
        let names : Array Lean.Name := #[`s, `gc, `L, `Vsmall, `hNormalization, `R, `hR, `hQU, `hBackQ, `hFQ, `ci, `hCi, `hCiCompact, `hCiBall, `hDeck, `hRead, `hSupport]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP15L134).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P15L134_{i}"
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
      have endHigherPacketP15L136 :=
        hAxis S hFrame hNu hGeom hP isR hRegular delta le_rfl
          s gc L Vsmall hNormalization R hR hQU hBackQ (chi i) (hChi i).continuous
          hSupport ci hCi hCiCompact hCiBall hDeck hRead N hN.measurableSet
          (fun z hz => hFQ ⟨z.val,Metric.ball_subset_closedBall hz,rfl⟩)
          k hk SX TY Pref hPref old x hLow f0 f2 hLocal0 hLocal2
      run_tac do
        let names : Array Lean.Name := #[`high, `hHigh, `hSupportHigh]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP15L136).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P15L136_{i}"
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
      refine ⟨high,hHigh,?_⟩
      intro j
      filter_upwards [hSupportHigh j] with p hp
      intro hOutside
      exact hp (fun hBall => hOutside (hFQ hBall))
    · have endHigherPacketP15L147 :=
        same_original_local_reference_equation_lifts_every_compact_regular_cutoff
          S hFrame hGeom (Nat.ne_of_gt hNu) hWeight hPositive N hN
          (chi i) (hChi i) hCompact hSupport k hk SX TY Pref hPref
          old x hLow f0 f2 hForcing
      run_tac do
        let names : Array Lean.Name := #[`high, `hHigh, `hSupportHigh]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP15L147).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P15L147_{i}"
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
      refine ⟨high,hHigh,?_⟩
      intro j
      filter_upwards [hSupportHigh j] with p hp
      intro hOutside
      exact hp (fun hCutoff => hOutside (hSupport hCutoff))
  choose patch hRead hSupported using hEach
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
  · filter_upwards [hSlot 0,ae_all_iff.mpr hRead] with p hSum hLocal
    rw [hSum]
    calc
      _ = ∑ i : Fin q,(chi i p)^2 • old.val 0 p :=
        Finset.sum_congr rfl (fun i _ => hLocal i)
      _ = (∑ i : Fin q,(chi i p)^2) • old.val 0 p := by rw [Finset.sum_smul]
      _ = _ := by rw [hSquare p]
  · intro j
    filter_upwards [hSlot j,ae_all_iff.mpr (fun i : Fin q => hSupported i j)]
      with p hSum hLocal
    intro hOutside
    rw [hSum]
    exact Finset.sum_eq_zero (fun i _ => hLocal i hOutside)

/-- The actual compact plateau gains one native order from the same local Pref
equation, with every returned jet supported in the same prescribed W.
No further admission, equation, or support hypothesis is required. -/
theorem same_original_compact_plateau_lifts_its_local_reference_equation_with_native_support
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
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p : P,0 < S.weight p) →
    ∀ (A W : Set (Completion.Ambient disk)),IsCompact A → IsOpen W → A ⊆ W →
    ∀ (beta : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ beta →
      (∀ p : P,0 ≤ beta p ∧ beta p ≤ 1) →
      (∀ p : P,p.val ∉ A → beta p=0) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ∃ b : Model 4 → ℝ,
          ContDiffOn ℝ ∞ b U ∧
          (∀ (d : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu d z)=b z) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
            b z.val=beta (ASDAdjoint.coverPoint nu C.chart z)) ∧
          (∀ z ∈ U,F z ∉ A → b z=0)) →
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
      ((fun p => high.val 0 p) =ᵐ[S.measure] fun p => ((beta p : ℝ) ^ (2 : ℕ)) • old.val 0 p) ∧
      ∀ j : Fin (k+2), ∀ᵐ p ∂S.measure, p.val ∉ W → high.val j p = 0 := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro isR hRegular hWeight hPositive A W hA hW hAW beta hBeta hRange hZero hLift
    k hk SX TY Pref hPref old x hLow f0 f2 hForcing
  have endHigherPacketP15L263 :=
    same_finite_actual_neighborhood_cells_lift_the_original_local_reference_equation_with_native_support.{u}
  run_tac do
    let names : Array Lean.Name := #[`delta, `hDelta, `hDelta16, `hGain]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP15L263).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P15L263_{i}"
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
  have endHigherPacketP15L265 :=
    same_original_compact_plateau_has_its_actual_native_cells_in_the_given_neighborhood
      S hGeom delta hDelta hDelta16 A W hA hW hAW beta hBeta hRange hZero hLift
  run_tac do
    let names : Array Lean.Name := #[`q, `chi, `hChi, `hSquare, `_hSupport, `_hOrbifold, `hCell]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP15L265).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P15L265_{i}"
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
  exact hGain S hFrame hNu hGeom hP isR hRegular hWeight hPositive W hW
    q chi beta (fun i => (hChi i).1) hSquare hCell k hk SX TY Pref hPref
    old x hLow f0 f2 hForcing

#print axioms same_finite_actual_neighborhood_cells_lift_the_original_local_reference_equation_with_native_support
#print axioms same_original_compact_plateau_lifts_its_local_reference_equation_with_native_support

end Pro002V004.OriginalCompactPlateauSupportedNativeGain
end
end EndHigherProofUnit15
