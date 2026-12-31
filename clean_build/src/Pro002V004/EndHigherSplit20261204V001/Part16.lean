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
import Pro002V004.EndHigherSplit20261204V001.Part15

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit16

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
open OriginalASDMeasuredPRO002GivenEndNonempty
open Pro002V004.OriginalEndUniformPlateauGain
open Pro002V004.OriginalEndTranslatedWindowGeometry
open Pro002V004.OriginalEndFixedNestedPlateaus
open Pro002V004.OriginalEndFixedOuterPlateau
open Pro002V004.OriginalEndMeasuredSupportedScalarMultipliers
open Pro002V004.OriginalEndFiniteOverlapEnergy
open Pro002V004.OriginalEndNativeHigherLinearPatchSum
open Pro002V004.OriginalCompactPlateauSupportedNativeGain
open Pro002V004.OriginalEndActualStripFamily
open Pro002V004.OriginalEndRetainedStripPartition
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace Pro002V004.OriginalEndHigherNativeGain
universe u

/-- The original reference solution gains one native order on both actual
retained ends. Fixed-window native pullbacks, the original bounded local
reference return, literal time isometries and finite-overlap summation are
all constructed internally. The original solution and cutoff are retained. -/
theorem same_original_reference_equation_lifts_both_actual_end_cutoffs_one_order
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : 0 < nu) :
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
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (chiEnd : Bool → P → ℝ),
      (∀ e, tsupport (chiEnd e) ⊆ endRegion e) →
      (∀ e q, q ∈ endRegion e →
        chiEnd e q = Real.sin ((Real.pi/2)*Real.smoothTransition (r e q-2))) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k)
      (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      (Pref x).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
    ∃ highEnd : Bool → ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      ∀ e,
        (fun q => (highEnd e : ASDDomains.JetSpace S.measure 1 (k+1)) 0 q) =ᵐ[S.measure]
          fun q => ((chiEnd e q : ℝ) ^ (2 : ℕ)) • (old : ASDDomains.JetSpace S.measure 1 k) 0 q := by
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
  intro isR hRegular endRegion r hOpen hRegion hR chiEnd hChiSupport hChiProfile
    SX TY hSX hTY Pref hPref k hk old x hLow f0 f2 hForcing
  have hOriginalWeightData :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  -- Read the same two conjunction clauses and the same two smoothness
  -- witnesses; the final all-order jet bound remains the original fifth clause.
  run_tac do
    let names : Array Lean.Name := #[`_hRegularEnd, `hPositive, `hWeight, `_hInverse, `_hWeightOrders]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hOriginalWeightData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"original_weight_tail_{i}"
        let h := Lean.mkFVar cursor
        -- whnf also resolves assigned type metavariables from the inferred have.
        -- The original physical-witness extraction uses this same outer-head step.
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        let head := ty.getAppFn
        let headName := if head.isConst then head.constName! else Lean.Name.anonymous
        Lean.logInfo m!"V004_END_HIGHER_ORIGINAL_WEIGHT_CLAUSE_CURSOR index={i} witness={name} head={headName} isForall={ty.isForall}"
        if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let p := ty.getAppArgs[1]!
          let level ← Lean.Meta.getLevel a
          let target ← goal.getType
          let continuationType ← Lean.Meta.withLocalDeclD name a fun witness => do
            Lean.Meta.withLocalDeclD tailName ((Lean.mkApp p witness).headBeta) fun spec => do
              Lean.Meta.mkForallFVars #[witness, spec] target
          let continuation ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
            continuationType (← goal.getTag)
          goal.assign (Lean.mkAppN (Lean.mkConst ``Exists.elim [level])
            #[a, p, target, h, continuation])
          let (_, g1) ← continuation.mvarId!.intro1P
          let (hid, g2) ← g1.intro1P
          pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let b := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, b, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, b, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some b)
          pure (g2, hid)
        else
          unless name == `_hWeightOrders do
            Lean.throwError m!"Unexpected actual original output at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  have endHigherAndPacketP16L191 := same_given_actual_end_charts_supply_points_in_the_original_complement
    S hGeom endRegion r hOpen hRegion hR
  have hP := endHigherAndPacketP16L191.1
  have hEndPoint := endHigherAndPacketP16L191.2
  let Time := ↥Completion.PositiveTime
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side
  let A := fun side (n : ℕ) => E side ''
    {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Icc (3/2+(n:ℝ)) (3+n)}
  let B := fun side (n : ℕ) => E side ''
    {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Ioo (5/4+(n:ℝ)) (13/4+n)}
  have endHigherPacketP16L199 :=
    same_actual_end_strip_family_retains_its_native_scalar_geometry
      S hGeom endRegion hOpen hRegion
  run_tac do
    let names : Array Lean.Name := #[`endWeight, `_bodyWeight, `localCut, `hBands, `hEndWeight, `hOff, `hCut, `hCutSum, `_hPartition, `hCutBounds]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP16L199).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P16L199_{i}"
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
  have endHigherAndPacketP16L240 :=
    same_retained_end_profile_has_the_literal_linear_strip_partition S endRegion r hRegion hR
      chiEnd hChiSupport hChiProfile endWeight localCut hEndWeight hOff hCutSum
  have _hChiEndSame := endHigherAndPacketP16L240.1
  have hActualSum := endHigherAndPacketP16L240.2
  have endHigherPacketP16L206 :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  run_tac do
    let names : Array Lean.Name := #[`_hPlateauBands, `plateau, `hPlateau, `hPlateauLift]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP16L206).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P16L206_{i}"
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
  let Native := fun p ell => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p ell
  have hLocalForcing (W : Set (Completion.Ambient disk)) :
      (fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
        (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict (Subtype.val ⁻¹' W : Set P)]
      fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q) := by
    apply Filter.Eventually.of_forall
    intro q
    exact congrArg (fun y : ASDLinearization.TargetSpace S.measure 1 =>
      WithLp.toLp 2 ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) hForcing
  have hEachEnd (side : Bool) : ∃ result : Native 1 (k+1),
      (fun q => result.val 0 q) =ᵐ[S.measure] fun q => ((chiEnd side q : ℝ) ^ (2 : ℕ)) • old.val 0 q := by
    have hLocalHigh (n : ℕ) : ∃ high : Native 1 (k+1),
        ((fun q => high.val 0 q) =ᵐ[S.measure]
          fun q => plateau side n q.val ^ 2 • old.val 0 q) ∧
        ∀ j : Fin (k+2),∀ᵐ q ∂S.measure,q.val ∉ B side n → high.val j q=0 := by
      apply same_original_compact_plateau_lifts_its_local_reference_equation_with_native_support
        S hFrame hNu hGeom hP isR hRegular hWeight hPositive
          (tsupport (plateau side n)) (B side n) (hPlateau side n).2.1
          (hBands side n).2.1 (hPlateau side n).2.2.1
          (fun q : P => plateau side n q.val) (hPlateau side n).2.2.2.2.2.2
          (fun q => (hPlateau side n).2.2.2.1 q.val)
          (fun q hq => image_eq_zero_of_notMem_tsupport hq) ?_
          k hk SX TY Pref hPref old x hLow f0 f2 (hLocalForcing (B side n))
      intro s C U F
      refine ⟨(plateau side n) ∘ F,(hPlateauLift s side n).1,?_,?_,?_⟩
      · intro j z hz
        exact (hPlateauLift s side n).2 j hz
      · intro z
        rfl
      · intro z _ hz
        change plateau side n (F z) = 0
        exact image_eq_zero_of_notMem_tsupport hz
    choose high hHighZero hHighSupport using hLocalHigh
    have endHigherPacketP16L242 :=
      same_original_end_has_fixed_nested_compact_full_axis_plateaus S hGeom side
    run_tac do
      let names : Array Lean.Name := #[`_hA2, `hW, `hO, `_hA2W, `hWO, `beta, `rho, `hBeta, `hRho, `hAxis, `hProfiles, `hOuterWindow]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP16L242).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"endhigher_tail_P16L242_{i}"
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
    let W := B side 2
    let O := (B side 1 ∪ B side 2) ∪ B side 3
    let V : Set P := Subtype.val ⁻¹' W
    let U : Set P := Subtype.val ⁻¹' O
    have hU : IsOpen U := hO.preimage continuous_subtype_val
    have hURegion : U ⊆ endRegion side := by
      apply same_actual_positive_end_window_lies_in_the_original_end_region G side
        (endRegion side) (hRegion side) O
      intro q hq
      obtain ⟨z,hz,hzq⟩ := hOuterWindow hq
      refine ⟨z,?_,hzq⟩
      change (1 : ℝ) < z.2.val
      exact lt_trans (by norm_num : (1 : ℝ) < 9/4) hz.1
    have endHigherPacketP16L255 :=
      same_fixed_outer_window_has_an_actual_smooth_end_plateau S hGeom side O hOuterWindow
    run_tac do
      let names : Array Lean.Name := #[`psi, `_hPsiContinuous, `_hPsiCompact, `hPsiSupport, `hPsi, `hPsiOne]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP16L255).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"endhigher_tail_P16L255_{i}"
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
    have hPsiRestriction : tsupport (fun q : P => psi q.val) ⊆
        Subtype.val ⁻¹' tsupport psi := by
      apply closure_minimal _ ((isClosed_tsupport psi).preimage continuous_subtype_val)
      intro q hq
      exact subset_tsupport psi hq
    have hPsiRegion : tsupport (fun q : P => psi q.val) ⊆ endRegion side := by
      refine hPsiRestriction.trans ?_
      exact same_actual_positive_end_window_lies_in_the_original_end_region G side
        (endRegion side) (hRegion side) (tsupport psi) hPsiSupport
    have endHigherPacketP16L266 :=
      same_fixed_native_return_bounds_each_actual_translated_plateau_solution
        S hFrame hNu hGeom hP isR hRegular hWeight hPositive endRegion r hOpen hRegion hR
          side W O hW hO hWO hURegion beta rho hBeta.2.1 hRho.2.1
          hBeta.2.2.1 hRho.2.2.1 hBeta.2.2.2.1 hRho.2.2.2.1 hRho.2.2.2.2.1
          hBeta.2.2.2.2.2 hRho.2.2.2.2.2
          (fun s => ⟨(hAxis s).1.1,fun j z hz => (hAxis s).1.2 j hz⟩)
          (fun s => ⟨(hAxis s).2.1,fun j z hz => (hAxis s).2.2 j hz⟩)
          (fun q : P => psi q.val) hPsi hPsiRegion (fun q hq => hPsiOne q.val hq)
          k hk SX TY hSX hTY Pref hPref
    let Cgain : ℝ := endHigherPacketP16L266.choose
    have hCgain : 0 < Cgain := endHigherPacketP16L266.choose_spec.1
    have hGainBound := endHigherPacketP16L266.choose_spec.2
    obtain ⟨q0,hq0,_hq0Time⟩ := hEndPoint side
    obtain ⟨z0,hz0,_ht0,_hz0q0⟩ := (hRegion side q0).mp hq0
    have hMaps (n : ℕ) :=
      original_actual_whole_end_has_smooth_partial_time_isometry G nu S.metricData
        hGeom.metric side (endRegion side) (hOpen side) (hRegion side) z0 hz0
          (n:ℝ) (Nat.cast_nonneg n)
    choose f hSource hMapsRegion hSmooth hSmoothInv hMetric hTime _hTimeInv using hMaps
    have hBandImage (n : ℕ) : f n '' V=(Subtype.val ⁻¹' B side (n+2) : Set P) := by
      have hImage := same_actual_positive_time_map_translates_each_fixed_open_band
        G side (n:ℝ) (Nat.cast_nonneg n) (f n) (hTime n)
          (5/4+(2:ℝ)) (13/4+(2:ℝ)) (by norm_num)
      have hLower : (5/4+(2:ℝ))+(n:ℝ)=5/4+((n+2:ℕ):ℝ) := by push_cast; ring
      have hUpper : (13/4+(2:ℝ))+(n:ℝ)=13/4+((n+2:ℕ):ℝ) := by push_cast; ring
      simpa only [V,W,B,E,hLower,hUpper,Nat.cast_ofNat] using hImage
    have hTranslate (n : ℕ) (q : P) (hq : q.val ∈ O) :
        plateau side (n+2) (f n q).val=beta q.val := by
      obtain ⟨z,hz,ht,hzq⟩ := (hRegion side q).mp (hURegion hq)
      rw [←hzq,hTime n z ht hz]
      change plateau side (n+2) (E side (originalCylinderTimeShift (n:ℝ) (Nat.cast_nonneg n) z))=
        beta (E side z)
      rw [(hPlateau side (n+2)).2.2.2.2.2.1,(hProfiles z).1]
      change Real.smoothTransition (8*((z.2.val+(n:ℝ))-((n+2:ℕ):ℝ)-11/8))*
          Real.smoothTransition (8*(25/8-((z.2.val+(n:ℝ))-((n+2:ℕ):ℝ)))) =
        Real.smoothTransition (8*((z.2.val-2)-11/8))*
          Real.smoothTransition (8*(25/8-(z.2.val-2)))
      have hReal : (z.2.val+(n:ℝ))-((n+2:ℕ):ℝ)=z.2.val-2 := by push_cast; ring
      rw [hReal]
    have hHighImageSupport (n : ℕ) (j : Fin (k+2)) :
        ∀ᵐ q ∂S.measure,q ∉ f n '' V → (high (n+2)).val j q=0 := by
      filter_upwards [hHighSupport (n+2) j] with q hq hqOut
      rw [hBandImage n] at hqOut
      exact hq hqOut
    let energyPatch := fun n : ℕ => f n '' U
    have hEnergyMeas (n : ℕ) : MeasurableSet (energyPatch n) :=
      ((f n).isOpen_image_of_subset_source hU (by simpa only [hSource n] using hURegion)).measurableSet
    have hEnergyOverlap : ∀ (q : P) (indices : Finset ℕ),
        (∀ n ∈ indices,q ∈ energyPatch n) → indices.card ≤ 4 :=
      same_actual_translated_outer_windows_have_overlap_four G side (r side) (hR side)
        O hOuterWindow (fun n => f n) hTime
    have hHighTailBound (n : ℕ) : ‖(high (n+2)).val‖^2 ≤ Cgain^2*
        ((∑ j : Fin (k+1),∫ q in energyPatch n,‖old.val j q‖^2 ∂S.measure)+
         (∑ j : Fin (k+1),∫ q in energyPatch n,‖f0.val j q‖^2 ∂S.measure)+
         (∑ j : Fin (k+1),∫ q in energyPatch n,‖f2.val j q‖^2 ∂S.measure)) :=
      hGainBound (n:ℝ) (Nat.cast_nonneg n) (f n) (hSource n) (hMapsRegion n)
        (hSmooth n) (hSmoothInv n) (hMetric n) (hTime n)
        (fun q : P => plateau side (n+2) q.val) (hTranslate n)
        old x hLow f0 f2 hForcing (high (n+2)) (hHighZero (n+2)) (hHighImageSupport n)
    have hTailSummable : Summable fun n : ℕ => ‖(high (n+2)).val‖^2 :=
      (same_three_finite_overlap_native_energy_bounds_make_the_high_returns_square_summable
        S ℕ energyPatch hEnergyMeas 4 hEnergyOverlap k old.val f0.val f2.val
          (ASDDomains.JetSpace S.measure 1 (k+1)) (fun n => (high (n+2)).val)
          Cgain hHighTailBound).1
    have hHighSummable : Summable fun n : ℕ => ‖(high n).val‖^2 :=
      (summable_nat_add_iff 2).mp hTailSummable
    let Z := originalNativeSobolevSubmodule S 1 (k+1)
    have hZ : (Z : Set (ASDLinearization.SourceSpace S.measure (k+1)))=
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint (k+1) :=
      originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)
    let closedStrip := fun n : ℕ => (Subtype.val ⁻¹' A side n : Set P)
    let openStrip := fun n : ℕ => (Subtype.val ⁻¹' B side n : Set P)
    let phi := fun (n : ℕ) (q : P) => localCut side (1 : Fin 2) n q.val
    have hPhi (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (phi n) := (hCut side 1 n).1
    have hClosed (n : ℕ) : IsClosed (closedStrip n) :=
      (hBands side n).1.isClosed.preimage continuous_subtype_val
    have hOpenStrip (n : ℕ) : IsOpen (openStrip n) :=
      (hBands side n).2.1.preimage continuous_subtype_val
    have endHigherPacketP16L343 := hCutBounds side (1 : Fin 2) (k+1)
    let Cscalar : ℝ := endHigherPacketP16L343.choose
    have hCscalar : 0 < Cscalar := endHigherPacketP16L343.choose_spec.1
    have hScalarBounds := endHigherPacketP16L343.choose_spec.2
    have hScalar (n j : ℕ) (hj : j ≤ k+1) (q : P)
        (v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q)
        (hv : ∀ i,S.metricData.metric.tensor q (v i) (v i) ≤ 1) :
        ‖originalRealScalarJet S.metricData.metric (phi n) (hPhi n) j q v‖ ≤ Cscalar := by
      obtain ⟨hSmoothScalar,hBound⟩ := hScalarBounds n
      exact hBound j hj q v hv
    have endHigherPacketP16L350 :=
      same_uniform_physical_scalar_jet_bounds_supply_supported_original_source_multipliers
        S hFrame hGeom (k+1) Z hZ ℕ phi hPhi (fun n => (hCut side 1 n).2.1)
          closedStrip openStrip hClosed (fun n => (hOpenStrip n).measurableSet)
          (fun n q hq => (hBands side n).2.2 hq)
          (fun n q hq => (hCut side 1 n).2.2.2.2 q.val hq)
          (fun n q => by
            rw [Real.norm_eq_abs,abs_of_nonneg ((hCut side 1 n).2.2.1 q.val).1]
            exact ((hCut side 1 n).2.2.1 q.val).2)
          Cscalar hCscalar.le hScalar
    let Dmult : ℝ := endHigherPacketP16L350.choose
    have hDmult : 0 < Dmult := endHigherPacketP16L350.choose_spec.1
    have hMultiplier := endHigherPacketP16L350.choose_spec.2
    choose M hMNorm _hMCore hM using hMultiplier
    let nativeHigh (n : ℕ) : Z := ⟨(high n).val,by
      exact Eq.mpr (congrArg (fun T : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
        (high n).val ∈ T)
        (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
        (high n).property⟩
    let piece (n : ℕ) : Native 1 (k+1) := ⟨(M n (nativeHigh n)).val,by
      exact Eq.mp (congrArg (fun T : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
        (M n (nativeHigh n)).val ∈ T)
        (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
        (M n (nativeHigh n)).property⟩
    have hPieceNorm (n : ℕ) : ‖(piece n).val‖ ≤ Dmult*‖(high n).val‖ := by
      exact ((M n).le_opNorm (nativeHigh n)).trans
        (mul_le_mul_of_nonneg_right (hMNorm n) (norm_nonneg _))
    have hPieceSquare (n : ℕ) : ‖(piece n).val‖^2 ≤ Dmult^2*‖(high n).val‖^2 := by
      have h := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hDmult.le (norm_nonneg _))).mpr (hPieceNorm n)
      simpa only [mul_pow] using h
    have hPieceSummable : Summable fun n : ℕ => ‖(piece n).val‖^2 :=
      Summable.of_nonneg_of_le (fun n => sq_nonneg _) hPieceSquare
        (hHighSummable.mul_left (Dmult^2))
    have hPieceSupport (n : ℕ) (j : Fin (k+2)) :
        ∀ᵐ q ∂S.measure,q ∉ openStrip n → (piece n).val j q=0 :=
      (hM n (nativeHigh n)).2.1 j
    have hPieceZero (n : ℕ) : (fun q => (piece n).val 0 q) =ᵐ[S.measure]
        fun q => phi n q • old.val 0 q := by
      filter_upwards [(hM n (nativeHigh n)).1,hHighZero n] with q hMq hHighq
      change (piece n).val 0 q=phi n q • (high n).val 0 q at hMq
      rw [hMq,hHighq]
      by_cases hqA : q.val ∈ A side n
      · rw [(hPlateau side n).2.2.2.2.1 q.val hqA,one_pow,one_smul]
      · have hPhiZero : phi n q=0 := (hCut side 1 n).2.2.2.2 q.val hqA
        rw [hPhiZero,zero_smul,zero_smul]
    have hStripOverlap : ∀ (q : P) (indices : Finset ℕ),
        (∀ n ∈ indices,q ∈ openStrip n) → indices.card ≤ 2 := by
      intro q indices hIndices
      apply same_one_end_open_time_strips_have_overlap_two (endRegion side) (r side) q indices
      intro n hn
      have hSame := same_physical_open_end_strip_is_the_original_time_strip
        S side (endRegion side) (r side) (hRegion side) (hR side) n
      have hq := hIndices n hn
      change q ∈ (Subtype.val ⁻¹' B side n : Set P) at hq
      rw [hSame] at hq
      exact hq
    have endHigherPacketP16L404 :=
      same_actual_linear_strip_partition_returns_the_original_retained_solution
        S hGeom (k+1) k old (chiEnd side) phi (hActualSum side)
          openStrip (fun n => (hOpenStrip n).measurableSet) 2 hStripOverlap
          piece hPieceSupport hPieceSummable hPieceZero
    run_tac do
      let names : Array Lean.Name := #[`result, `_hResultBound, `hResultZero]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP16L404).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"endhigher_tail_P16L404_{i}"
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
    exact ⟨result,hResultZero⟩
  choose highEnd hHighEnd using hEachEnd
  exact ⟨highEnd,hHighEnd⟩

#print axioms same_original_reference_equation_lifts_both_actual_end_cutoffs_one_order

end Pro002V004.OriginalEndHigherNativeGain
end
end EndHigherProofUnit16
