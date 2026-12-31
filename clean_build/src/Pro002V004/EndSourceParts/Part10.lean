import Pro002V004.EndSourceParts.Part09
import Pro002V004.OriginalFixedStripNativeHessianAssembly
import Pro002V004.OriginalEndAuxiliaryFrameTools

section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory Matrix
open scoped Manifold BigOperators ContDiff InnerProductSpace ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDMeasuredPRO002SameReferenceCoreValues
open Pro002V004.OriginalEndActualTargetPointIsometry
open Pro002V004.OriginalEndPositiveTargetPairing
open Pro002V004.OriginalEndLiteralReferenceRead
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalEndJetCoefficientMaps
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows cutoffTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace Pro002V004.OriginalEndGivenReferenceHalfRead
open scoped Classical
universe u v w

/-- The native first-array contraction is exactly the already fixed
temporal row and the already fixed boundary Hessian row. -/
theorem same_literal_principal_matrix_is_the_original_two_native_contractions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (J : FirstArray (E := E)) :
    principalMatrix sigma (fun i j => J ![i,j]) =
      sigma • timeMap sigma hSign J + hessianMap sigma hSign J := by
  exact (same_signed_temporal_and_boundary_rows_have_the_exact_four_dimensional_matrix
    sigma hSign (fun i j => J ![i,j])).symm

/-- The actual reference realizer on the given IX and IY has its literal
signed native end matrix, including the prescribed logarithmic weight
shift derived on the same actual end frame. -/
theorem same_given_reference_core_has_its_literal_original_end_target_read
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool) (anchor : Circle)
    (C : Type v) [MeasurableSpace C] (mu : Measure C)
    (p : C → ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hFar : ∀ c, 1 < (p c).2.val)
    (hOff : ∀ c, ASDGeometry.openEndMap (K := K) (d := disk) side (p c) ∉
      Set.range (Completion.surfaceMap disk)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let q := fun c => ASDGeometry.endPoint S.completion side (p c) (hOff c)
    let directions := fun c => actualEndMetricFrame S side (p c) (hOff c) anchor
    let color := fun c =>
      AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q c))
    let sigma := ASDGeometry.endTimeSign side
    let phi := S.weight
    let d : ∀ x : P, TangentSpace (𝓡 4) x →L[ℝ] ℝ :=
      fun x => (phi x)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) phi x
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 1
    let TY0 := ASDLinearization.TargetSpace S.measure 1
    let targetRead := fun (y : TY0) (x : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 x,(WithLp.ofLp y).2 0 x)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e x, x ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = x) →
    ∀ (U : Set P), MeasurePreserving q mu (S.measure.restrict U) →
    ∀ (R0 : C → NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : C → NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ c (a : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4))
          (ASDAdjoint.Fiber S.bundle (q c))),
        R0 c (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun alpha => color c (a (fun j => directions c (alpha j))))) →
      (∀ c (a : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4))
          (ASDAdjoint.Fiber S.bundle (q c))),
        R2 c (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun alpha => color c (a (fun j => directions c (alpha j))))) →
    let kappa := if isR side then -S.delta side else 0
    ∀ (TY : Submodule ℝ TY0)
      (hTY : (TY : Set TY0) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (frame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue),
      (∀ y, targetRead (IY y) =ᵐ[S.measure] fun x => frame x (y x)) →
    ∀ (half : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure →L[ℝ]
        Lp SU2OneForm.RealForm 2 mu),
      (∀ y, (fun c => half y c) =ᵐ[mu] fun c =>
        pointTargetRead sigma (R0 c) (R2 c) (frame (q c) (y (q c)))) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (X : Type w) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX)
      (PRef : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 phi 0 SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
    ∀ (b : Core) (x : X), (IX x : ASDLinearization.SourceSpace S.measure 1) = jet b →
      (fun c => half (PRef x) c) =ᵐ[mu] fun c =>
        principalMatrix sigma (fun i j => color c
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val b.val.val 1 (q c) ![directions c i,directions c j])) +
        (sigma*kappa) • temporalSignedRead sigma
          (WithLp.toLp 2 (fun i : Fin 4 => color c (b.val.val (q c) ![directions c i]))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro _P q directions color sigma phi d Core jet TY0 targetRead
    isR hRegular endRegion hOpen hRegion U hMP R0 R2 hR0 hR2 kappa
    TY hTY IY frame hFrame half hHalf SX X _ _ IX PRef hPRef b x hX
  have hDrift (c : C) (i : Fin 4) :
      d (q c) (directions c i) = if i = 0 then kappa else 0 := by
    exact Pro002V004.OriginalEndActualLogWeight.same_original_regular_weight_has_its_literal_actual_end_frame_drift
        S isR hRegular side
          (ASDGeometry.endBoundaryPoint S.completion side (p c) (hOff c),(p c).2)
          (hFar c) anchor i
  have hRows := (same_given_reference_realizer_returns_each_original_core_with_the_same_two_jets
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY frame hFrame
      SX X IX PRef hPRef b x hX).2
  have hOriginalWeightData :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  -- Read the same two conjunction clauses and the same two smoothness
  -- witnesses; the final all-order jet bound remains the original fifth clause.
  run_tac do
    let names : Array Lean.Name := #[`_hEnd, `hPositive, `hPhi, `hInversePhi, `_hWeightBounds]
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
        Lean.logInfo m!"V004_END_SOURCE_ORIGINAL_WEIGHT_CLAUSE_CURSOR index={i} witness={name} head={headName} isForall={ty.isForall}"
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
          goal.assign (Lean.mkAppN (Lean.mkConst ``_root_.Exists.elim [level])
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
          unless name == `_hWeightBounds do
            Lean.throwError m!"Unexpected actual original output at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  have endSourcePacketE10L245 :=
    same_weight_has_the_actual_smooth_normalized_first_tensor
      S hGeom phi hPhi hInversePhi hPositive b.val.val b.val.property.1
  -- BEGIN SAME_PACKET_CANDIDATE E10L245
  run_tac do
    let names : Array Lean.Name := #[`Tb, `Tn, `_hTb, `_hTn, `hTbValue, `_hTnValue, `hProduct]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE10L245).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E10L245_{i}"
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
  -- END SAME_PACKET_CANDIDATE E10L245
  have hNative : (fun z => targetRead (IY (PRef x)) z) =ᵐ[S.measure] fun z =>
      nativeFirstRows (preferredOrientationSign S.completion z)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric z ASDDomains.coefficientBasis (Tn z)) := by
    have h0 := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
    have h1 := (b.val.property.2 (1 : Fin 2)).coeFn_toLp
    filter_upwards [hRows,h0,h1] with z hr hz0 hz1
    change jet b (0 : Fin 2) z = _ at hz0
    change jet b (1 : Fin 2) z = _ at hz1
    exact hr.trans ((congrArg₂ (fun v1 v0 =>
      nativeFirstRows (preferredOrientationSign S.completion z) v1 +
        modelRows (preferredOrientationSign S.completion z)
          (fun i => d z (CovariantSobolev.metricFrame S.metricData.metric z i)) v0)
      hz1 hz0).trans (same_normalized_first_rows_are_the_actual_two_jet_formula
        S d b.val.val Tb Tn hTbValue hProduct z).symm)
  have hNativeEnd := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae hNative)
  have hFrameEnd := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae (hFrame (PRef x)))
  filter_upwards [hHalf (PRef x),hNativeEnd,hFrameEnd] with c hh hn hf
  rw [hh,←hf,hn]
  have hOrientation :
      (if 0 < ASDGeometry.orientationForm S.completion (q c) (directions c)
        then (1 : ℝ) else -1) = sigma :=
    OriginalASDMeasuredPRO002ActualEndOrientationSign.same_actual_end_metric_frame_has_the_original_end_time_orientation
      S hNu side (p c) (hOff c) anchor
  have hPoint := same_actual_normalized_end_tensor_has_the_prescribed_signed_reference_shift
    S hGeom hNu side (p c) (hFar c) (hOff c) anchor
      (R0 c) (R2 c) (hR0 c) (hR2 c) b.val.val Tb Tn (d (q c)) kappa
        (hProduct (q c)) (hDrift c)
  change pointTargetRead
      (if 0 < ASDGeometry.orientationForm S.completion (q c) (directions c)
        then (1 : ℝ) else -1) (R0 c) (R2 c)
      (nativeFirstRows (preferredOrientationSign S.completion (q c))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis (Tn (q c)))) = _ at hPoint
  rw [hOrientation] at hPoint
  refine hPoint.trans ?_
  have hJ : (fun i j : Fin 4 => color c (Tb (q c) ![directions c i,directions c j])) =
      fun i j : Fin 4 => color c
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b.val.val 1 (q c) ![directions c i,directions c j]) := by
    funext i j
    exact congrArg (color c) (hTbValue (q c) ![directions c i,directions c j])
  exact congrArg (fun J => principalMatrix sigma J +
    (sigma*kappa) • temporalSignedRead sigma
      (WithLp.toLp 2 (fun i : Fin 4 => color c (b.val.val (q c) ![directions c i])))) hJ

/-- Literal reference rows on the original dense cores determine the
same completed reference output through its native zero and first reads.
The three contractions are continuous maps on the original L2 classes. -/
theorem same_dense_reference_end_rows_keep_the_original_completed_native_reads
    {Core X C E : Type*} [MeasurableSpace C]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mu : Measure C) (core : Core → X) (hDense : DenseRange core)
    (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) (shift : ℝ)
    (read0 : X →L[ℝ] Lp (ValueArray (E := E)) 2 mu)
    (read1 : X →L[ℝ] Lp (FirstArray (E := E)) 2 mu)
    (reference : X →L[ℝ] Lp (ValueArray (E := E)) 2 mu)
    (hCore : ∀ a, (fun c => reference (core a) c) =ᵐ[mu] fun c =>
      principalMatrix sigma (fun i j => read1 (core a) c ![i,j]) +
        shift • temporalSignedRead sigma (read0 (core a) c)) :
    let Time := (timeMap (E := E) sigma hSign).compLpL 2 mu
    let Hess := (hessianMap (E := E) sigma hSign).compLpL 2 mu
    let Sign := (temporalSignedIsometry (E := E) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu
    reference = sigma • (Time.comp read1) + Hess.comp read1 + shift • (Sign.comp read0) := by
  intro Time Hess Sign
  let rhs := sigma • (Time.comp read1) + Hess.comp read1 + shift • (Sign.comp read0)
  have hCoreEq (a : Core) : reference (core a) = rhs (core a) := by
    apply Lp.ext
    let t := Time (read1 (core a))
    let h := Hess (read1 (core a))
    let s := Sign (read0 (core a))
    filter_upwards [hCore a,
      (timeMap (E := E) sigma hSign).coeFn_compLpL (read1 (core a)),
      (hessianMap (E := E) sigma hSign).coeFn_compLpL (read1 (core a)),
      (temporalSignedIsometry (E := E) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (read0 (core a)),
      Lp.coeFn_add (sigma • t + h) (shift • s),Lp.coeFn_add (sigma • t) h,
      Lp.coeFn_smul sigma t,Lp.coeFn_smul shift s]
      with c hr ht hh hs ha hb hc hd
    simp only [Pi.add_apply,Pi.smul_apply] at ha hb hc hd
    change reference (core a) c = (sigma • t + h + shift • s) c
    rw [ha,hb,hc,hd,ht,hh,hs,hr]
    exact congrArg (fun v => v + shift • temporalSignedRead sigma (read0 (core a) c))
      (same_literal_principal_matrix_is_the_original_two_native_contractions
        sigma hSign (read1 (core a) c))
  exact DFunLike.ext' (hDense.equalizer reference.continuous rhs.continuous (funext hCoreEq))

end Pro002V004.OriginalEndGivenReferenceHalfRead
end

end -- isolated original source unit
