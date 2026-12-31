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
import Pro002V004.EndHigherSplit20261204V001.Part01

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit2

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDMeasuredPRO002AxisHigherAffineWeakTransport hiding V F Word
open OriginalASDMeasuredPRO002AxisHigherNativeCutoff
open OriginalASDMeasuredPRO002ActualAxisHigherDeckGroup
open OriginalASDMeasuredPRO002AxisHigherActualNativePointRows hiding V
open OriginalASDMeasuredPRO002AxisHigherNativeCutoffQuantitative
open Pro002V004.OriginalEndQuantitativeAffineWeakRead hiding V F Word Slots
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 250000

namespace Pro002V004.OriginalEndFixedAxisNativeCarrier
universe u
abbrev V := Model 4
abbrev Word := List (Fin 4)

/-- The literal return comparison needs only a genuine zero-slot L2
function.  It does not presuppose the native Sobolev carrier being built. -/
theorem same_literal_centered_tensor_read_returns_its_given_original_L2_zero
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (s : Completion.Surface disk) (p r : ℕ),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := FullRead p
      let Ar := EuclideanSpace ℝ (Fin r)
    ∀ (coord : Fc ≃L[ℝ] A) (e : A ≃ₗᵢ[ℝ] Ar)
      (center : V) (scale radius : ℝ),0 < scale →
    ∀ (Q : Set V),IsCompact Q → Q ⊆ Metric.ball 0 radius →
      (fun z : V => center+scale • z) '' Metric.ball 0 radius ⊆ U →
      (∀ (j : ℤ) z,z ∈ (fun z : V => center+scale • z) '' Q →
        ASDAdjoint.deckCoordinates nu j z ∈ (fun z : V => center+scale • z) '' Q) →
      let flat := (volume : Measure V).restrict (Metric.ball 0 radius)
      let originalQ := (fun z : V => center+scale • z) '' Q
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' originalQ)
    ∀ (low : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p 0) 2 S.measure)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      ((fun z : Z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis (T (pc z))) =ᵐ[cover]
          fun z => low (pc z)) →
    ∀ value : Lp Ar 2 flat,
      ((fun z => value z) =ᵐ[flat] fun z => e (coord
        (actualOriginalNativeTensorRawCoverRead S.bundle C p T (center+scale • z)))) →
      (fun z : Z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z p
          (coord.symm (e.symm (value (scale⁻¹ • (z.val-center))))))) =ᵐ[cover]
        fun z => low (pc z) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro s p r C U Z pc Fc A Ar coord e center scale radius hScale
    Q hQ hQB hBall hInv flat originalQ rho cover low T hT value hValue
  have hQMP := same_actual_scalar_cover_coordinate_is_nonsingular_on_its_native_patch
    S hGeom hP s center scale radius hScale Q hQ hQB hBall hInv
  have hReturn := same_literal_full_cover_read_returns_the_original_tensor_at_its_point
    S hGeom s p T (actualOriginalNativeTensorRawCoverRead S.bundle C p T)
      (by intro z v; rw [actual_original_native_tensor_raw_cover_read_apply])
  filter_upwards [hQMP.ae hValue,hT] with z hz hTz
  rw [hz,e.symm_apply_apply,coord.symm_apply_apply]
  have hBase : center+scale • (scale⁻¹ • (z.val-center)) = z.val := by
    rw [smul_smul,mul_inv_cancel₀ hScale.ne',one_smul]
    abel
  rw [hBase,hReturn]
  exact hTz

/-- A fixed actual axis cutoff returns arbitrary all-rank ordered weak
jets to the original native space with one bound chosen before the input.
The comparison datum is only an L2 zero code, so this applies to a genuine
finite-window time pullback before native membership has been established. -/
theorem same_fixed_axis_cutoff_returns_all_original_weak_fields_with_one_native_bound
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
    ∀ (chart : Completion.Surface disk) (p k : ℕ),
      let C := S.atlas.charts chart
      let U := ASDGeometry.uniformizingSource G nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := G) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let center := C.chart.chart.symm (Completion.surfaceMap disk chart)
    ∀ R : ℝ,0 < R → Metric.closedBall center R ⊆ U →
    ∀ chi : P → ℝ,Continuous chi →
      tsupport chi ⊆ Subtype.val ⁻¹'
        (ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R) →
    ∀ ci : V → ℝ,ContDiff ℝ ∞ ci → HasCompactSupport ci →
      tsupport ci ⊆ Metric.ball center R →
      (∀ (j : ℤ) z,z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z)=ci z) →
      (∀ z : Z,ci z.val=chi (pc z)) →
      let flat := (volume : Measure V).restrict (Metric.ball center R)
      ∃ Cbound : ℝ,0 < Cbound ∧
      ∀ (low : Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) p 0) 2 S.measure)
        (T : ASDAdjoint.CovariantTensor S.bundle p),
        ((fun q : P => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q))
            =ᵐ[S.measure.restrict (Subtype.val ⁻¹'
              (ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R))]
          fun q => low q) →
      ∀ jets : Word → Lp (FullRead p) 2 flat,
        OrderedWeakJets (Metric.ball center R) k jets →
        ((fun z => jets [] z) =ᵐ[flat] fun z => fullTensorCoefficients p
          (actualOriginalNativeTensorRawCoverRead S.bundle C p T z)) →
        ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
          ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi q : ℝ) ^ (2 : ℕ)) • low q) ∧
          (∀ j : Fin (k+1),∀ᵐ q ∂S.measure,
            q.val ∉ ASDGeometry.uniformizingMap G nu C.chart '' Metric.closedBall center R →
              high.val j q=0) ∧
          ‖high.val‖ ≤ Cbound *
            ∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,‖jets (List.ofFn i)‖ := by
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
  intro chart p k C U Z pc center R hR hRU chi hChi hChiSupport
    ci hCi hCiCompact hCiSupport hCiDeck hCiPhysical flat
  let I := TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p
  let n := Fintype.card I
  let Ar := EuclideanSpace ℝ (Fin n)
  let e : FullRead p ≃ₗᵢ[ℝ] Ar :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I)
  let eCLM := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eLp := eCLM.compLpL 2 flat
  have endHigherPacketP02L212 :=
    same_original_positive_radius_has_a_box_sized_scalar_coordinate R hR
  run_tac do
    let names : Array Lean.Name := #[`scale, `hScale, `hScaled, `hBox]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L212).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L212_{i}"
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
  let scaleMap := scalarCoordinate scale hScale.ne'
  let base := fun z : V => center+scale • z
  have hBase : (fun z : V => center+scaleMap z)=base := by
    funext z
    rfl
  have hDomain : (fun z : V => center+scaleMap z) ⁻¹' Metric.ball center R =
      Metric.ball 0 (R/scale) := by
    rw [hBase]
    exact same_positive_homothety_has_its_actual_ball_preimage center scale R hScale
  have hTransport := same_fixed_affine_coordinate_returns_all_weak_jets_with_one_bound
    n center scaleMap (Metric.ball center R) Metric.isOpen_ball k
  rw [hDomain] at hTransport
  have endHigherPacketP02L226 := hTransport
  let Caff : ℝ := endHigherPacketP02L226.choose
  have hCaff : 0 < Caff := endHigherPacketP02L226.choose_spec.1
  have hAffine := endHigherPacketP02L226.choose_spec.2
  have endHigherPacketP02L227 :=
    actual_source_frames_return_all_same_centered_axis_weak_jets_with_one_native_bound
      S hFrame hGeom hP chart p k n
  run_tac do
    let names : Array Lean.Name := #[`tensorCoord, `hTensorCoord, `hNative]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L227).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L227_{i}"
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
  have hTensorCoordEq (A : ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel) :
      tensorCoord A=fullTensorCoefficients p A := by
    apply PiLp.ext
    intro i
    exact hTensorCoord A i
  have endHigherPacketP02L235 :=
    same_actual_axis_chart_supplies_its_finite_higher_tensor_deck_group
      S chart p n tensorCoord hTensorCoord e
  run_tac do
    let names : Array Lean.Name := #[`Gamma, `hFinite, `hFix, `hActual, `hIntegers]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L235).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L235_{i}"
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
  letI : Fintype Gamma := hFinite
  have hBall : base '' Metric.ball 0 (R/scale) ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    apply hRU
    apply Metric.ball_subset_closedBall
    exact (Set.ext_iff.mp
      (same_positive_homothety_has_its_actual_ball_preimage center scale R hScale) z).mpr hz
  have endHigherPacketP02L245 :=
    same_compact_cover_support_has_an_original_strict_inner_radius
      center R hR (tsupport ci) hCiCompact hCiSupport
  run_tac do
    let names : Array Lean.Name := #[`r0, `hr0, `hr0R, `hCi0]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L245).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L245_{i}"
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
  let Q := Metric.closedBall (0 : V) (r0/scale)
  have hQ : IsCompact Q := isCompact_closedBall 0 (r0/scale)
  have hQB : Q ⊆ Metric.ball 0 (R/scale) :=
    Metric.closedBall_subset_ball ((div_lt_div_iff_of_pos_right hScale).mpr hr0R)
  have hQInv (h : Gamma) : MapsTo (h.val.1 : V → V) Q Q := by
    intro z hz
    change dist (h.val.1 z) 0 ≤ r0/scale
    rw [dist_zero_right,h.val.1.norm_map]
    simpa only [Q,Metric.mem_closedBall,dist_zero_right] using hz
  let originalQ := base '' Q
  have hBaseBack (z : V) : base (scale⁻¹ • (z-center))=z := by
    change center+scale • (scale⁻¹ • (z-center))=z
    rw [smul_smul,mul_inv_cancel₀ hScale.ne',one_smul]
    abel
  have hCiOriginalQ : tsupport ci ⊆ originalQ := by
    intro z hz
    refine ⟨scale⁻¹ • (z-center),?_,hBaseBack z⟩
    have hPre := Set.ext_iff.mp
      (same_positive_homothety_has_its_actual_closed_ball_preimage center scale r0 hScale)
        (scale⁻¹ • (z-center))
    apply hPre.mp
    change base (scale⁻¹ • (z-center)) ∈ Metric.closedBall center r0
    rw [hBaseBack]
    exact Metric.ball_subset_closedBall (hCi0 hz)
  let psi := fun z : V => (ci (base z))^2
  have hBaseSmooth : ContDiff ℝ ∞ base := by
    fun_prop
  have hPsi : ContDiff ℝ ∞ psi := (hCi.comp hBaseSmooth).pow 2
  have hPsiSupport : tsupport psi ⊆ Q := by
    have hPreSupport : tsupport psi ⊆ base ⁻¹' tsupport ci := by
      apply closure_minimal _ ((isClosed_tsupport ci).preimage hBaseSmooth.continuous)
      intro z hz
      apply subset_tsupport ci
      intro hzero
      apply hz
      change (ci (base z))^2=0
      rw [hzero,zero_pow (by decide : 2 ≠ 0)]
    intro z hz
    exact (Set.ext_iff.mp
      (same_positive_homothety_has_its_actual_closed_ball_preimage center scale r0 hScale) z).mp
        (Metric.ball_subset_closedBall (hCi0 (hPreSupport hz)))
  have hCiLarge : tsupport ci ⊆ Metric.closedBall center R :=
    hCiSupport.trans Metric.ball_subset_closedBall
  have hGlobalCi (h : Gamma) (z : V) : ci (h.val.1 z)=ci z := by
    apply same_supported_cover_cutoff_has_its_global_deck_symmetry U
      (Metric.closedBall center R) hRU ci hCiLarge h.val.1
    · intro v hv
      change dist (h.val.1.symm v) center ≤ R
      have hFixInv : h.val.1.symm center=center := by
        apply h.val.1.injective
        rw [h.val.1.apply_symm_apply,hFix]
      rw [←hFixInv,LinearIsometryEquiv.dist_map]
      exact hv
    · intro v hv
      have endHigherPacketP02L303 := hActual h
      run_tac do
        let names : Array Lean.Name := #[`j, `rho, `hD, `_hRho, `_hAction]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L303).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L303_{i}"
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
      rw [hD]
      exact hCiDeck j v hv
  have hPsiInv (h : Gamma) (z : V) : psi (h.val.1 z)=psi z := by
    have hBaseDeck : base (h.val.1 z)=h.val.1 (base z) := by
      change center+scale • h.val.1 z=h.val.1 (center+scale • z)
      rw [map_add,map_smul,hFix]
    change (ci (base (h.val.1 z)))^2=(ci (base z))^2
    rw [hBaseDeck,hGlobalCi]
  have hOriginalInv (j : ℤ) (z : V) (hz : z ∈ originalQ) :
      ASDAdjoint.deckCoordinates nu j z ∈ originalQ := by
    obtain ⟨v,hv,rfl⟩ := hz
    have endHigherPacketP02L315 := hIntegers j
    run_tac do
      let names : Array Lean.Name := #[`h, `rho, `hD, `_hRho, `_hAction]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L315).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L315_{i}"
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
    refine ⟨h.val.1 v,hQInv h hv,?_⟩
    rw [←hD]
    change center+scale • h.val.1 v=h.val.1 (center+scale • v)
    rw [map_add,map_smul,hFix]
  have endHigherPacketP02L320 := hNative e Gamma center hFix hIntegers scale hScale
    (R/scale) hScaled hBox hBall Q hQ hQB hQInv psi hPsi hPsiSupport hPsiInv
  let Cnative : ℝ := endHigherPacketP02L320.choose
  have hCnative : 0 < Cnative := endHigherPacketP02L320.choose_spec.1
  have hReturn := endHigherPacketP02L320.choose_spec.2
  let Cbound := Cnative*Caff*‖eLp‖+1
  have hCproduct : 0 ≤ Cnative*Caff*‖eLp‖ :=
    mul_nonneg (mul_nonneg hCnative.le hCaff.le) (norm_nonneg _)
  refine ⟨Cbound,add_pos_of_nonneg_of_pos hCproduct zero_lt_one,?_⟩
  intro low T hT jets hWeak hZero
  let finiteJets := fun word => eLp (jets word)
  have hFiniteWeak : OrderedWeakJets (Metric.ball center R) k finiteJets :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
      eCLM (Metric.ball center R) k jets hWeak
  have hFiniteZero : (fun z => finiteJets [] z) =ᵐ[flat] fun z =>
      e (fullTensorCoefficients p (actualOriginalNativeTensorRawCoverRead S.bundle C p T z)) := by
    filter_upwards [eCLM.coeFn_compLpL (jets []),hZero] with z hf hz
    change eLp (jets []) z=_
    rw [hf,hz]
    rfl
  have endHigherPacketP02L337 := hAffine finiteJets hFiniteWeak
  run_tac do
    let names : Array Lean.Name := #[`auxJets, `hAuxWeak, `hAuxZero, `hAuxBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L337).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L337_{i}"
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
  have hAuxQMP := same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
    center scaleMap (Metric.ball center R)
  rw [hDomain] at hAuxQMP
  have hAuxPhysical : (fun z => auxJets [] z) =ᵐ[
      (volume : Measure V).restrict (Metric.ball 0 (R/scale))] fun z =>
        e (tensorCoord (actualOriginalNativeTensorRawCoverRead S.bundle C p T (base z))) := by
    filter_upwards [hAuxZero,hAuxQMP.ae hFiniteZero] with z hz hf
    rw [hz,hf,hTensorCoordEq]
    rfl
  have hEquiv := same_actual_physical_tensor_read_has_its_centered_scalar_deck_law
    S hNu chart p n tensorCoord e Gamma center hFix hActual scale (R/scale) hScale
      hBall T (auxJets []) hAuxPhysical
  have endHigherPacketP02L350 := hReturn auxJets hEquiv hAuxWeak
  run_tac do
    let names : Array Lean.Name := #[`high, `hHighSupport, `hHighCover, `hHighBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L350).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L350_{i}"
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
  have hOriginalCompact : IsCompact originalQ :=
    hQ.image hBaseSmooth.continuous
  have hOriginalU : originalQ ⊆ U := (Set.image_mono hQB).trans hBall
  have hOriginalLarge : originalQ ⊆ Metric.closedBall center R := by
    rintro _ ⟨z,hz,rfl⟩
    have hPre := Set.ext_iff.mp
      (same_positive_homothety_has_its_actual_closed_ball_preimage center scale r0 hScale) z
    exact Metric.closedBall_subset_closedBall hr0R.le (hPre.mpr hz)
  have hSat := same_actual_deck_invariant_cover_support_is_saturated
    S chart originalQ hOriginalU hOriginalInv
  have endHigherAndPacketP02L671 :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP chart originalQ hOriginalCompact hOriginalU hSat
  have hCoverMap := endHigherAndPacketP02L671.1
  have _hCoverBound := endHigherAndPacketP02L671.2.1
  have _hCoordinateMap := endHigherAndPacketP02L671.2.2
  have hTsmall := ae_mono (Measure.restrict_mono
    (show Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G nu C.chart '' originalQ) ⊆
        Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G nu C.chart ''
          Metric.closedBall center R) from fun _ h => Set.image_mono hOriginalLarge h)
    le_rfl) hT
  have hTcover := hCoverMap.quasiMeasurePreserving.ae hTsmall
  have hNativeZero := same_literal_centered_tensor_read_returns_its_given_original_L2_zero
    S hGeom hP chart p n tensorCoord e center scale (R/scale) hScale Q hQ hQB
      hBall hOriginalInv low T hTcover (auxJets []) hAuxPhysical
  let square := fun q : P => (chi q)^2
  have hSquare : Continuous square := hChi.pow 2
  have hOutside : ∀ q : P,q.val ∉ ASDGeometry.uniformizingMap G nu C.chart '' originalQ →
      square q=0 := by
    intro q hq
    have hc := same_actual_axis_cutoff_lift_retains_its_smaller_physical_support
      S chart (Metric.closedBall center R) originalQ hRU chi ci hChiSupport hCiOriginalQ
        hCiPhysical q hq
    change (chi q)^2=0
    rw [hc,zero_pow (by decide : 2 ≠ 0)]
  have hPsiPhysical (z : Z) : psi (scale⁻¹ • (z.val-center))=square (pc z) := by
    change (ci (base (scale⁻¹ • (z.val-center))))^2=(chi (pc z))^2
    rw [hBaseBack,hCiPhysical]
  have endHigherPacketP02L386 := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom chart p tensorCoord
  run_tac do
    let names : Array Lean.Name := #[`ret, `hRet]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP02L386).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P02L386_{i}"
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
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics chart)
    (S.metricData.normalConnections chart)
  let cover := (Measure.comap (Subtype.val : Z → V)
    ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
      (Subtype.val ⁻¹' originalQ)
  have hCutoffRead : (fun z : Z => high.val 0 (pc z)) =ᵐ[cover]
      fun z => square (pc z) • low (pc z) := by
    filter_upwards [hHighCover,hNativeZero] with z hh hn
    have hRetLow : ret z (e.symm (auxJets [] (scale⁻¹ • (z.val-center)))) =
        low (pc z) := (hRet z _).trans hn
    calc
      _ = ret z (psi (scale⁻¹ • (z.val-center)) •
          e.symm (auxJets [] (scale⁻¹ • (z.val-center)))) := hh.trans (hRet z _).symm
      _ = square (pc z) • low (pc z) := by
        rw [map_smul,hRetLow,hPsiPhysical]
  have hGlobal := same_actual_axis_cutoff_native_limit_has_its_global_original_zero_slot
    S hGeom hP chart originalQ hOriginalCompact hOriginalU hOriginalInv p k square
      hSquare hOutside high low (hHighSupport 0) hCutoffRead
  let E : ℝ := ∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,‖jets (List.ofFn i)‖
  have hE : 0 ≤ E := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hFiniteBound : (∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,
      ‖finiteJets (List.ofFn i)‖) ≤ ‖eLp‖*E := by
    calc
      _ ≤ ∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,‖eLp‖*‖jets (List.ofFn i)‖ :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => eLp.le_opNorm _))
      _ = ‖eLp‖*E := by simp only [E,Finset.mul_sum]
  refine ⟨high,hGlobal,?_,?_⟩
  · intro j
    filter_upwards [hHighSupport j] with q hq
    intro hOutsideLarge
    apply hq
    intro hInsideSmall
    exact hOutsideLarge (Set.image_mono hOriginalLarge hInsideSmall)
  · calc
      ‖high.val‖ ≤ Cnative * (∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,
          ‖auxJets (List.ofFn i)‖) := hHighBound
      _ ≤ Cnative * (Caff * (∑ j : Fin (k+1),∑ i : Fin j.val → Fin 4,
          ‖finiteJets (List.ofFn i)‖)) := mul_le_mul_of_nonneg_left hAuxBound hCnative.le
      _ ≤ Cnative * (Caff * (‖eLp‖*E)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hFiniteBound hCaff.le) hCnative.le
      _ = (Cnative*Caff*‖eLp‖)*E := by ring
      _ ≤ Cbound*E := mul_le_mul_of_nonneg_right (by dsimp [Cbound]; linarith) hE

end Pro002V004.OriginalEndFixedAxisNativeCarrier
end -- close original file-level anonymous section
end EndHigherProofUnit2
