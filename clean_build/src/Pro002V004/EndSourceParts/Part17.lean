import Pro002V004.EndSourceParts.Part06
import Pro002V004.EndSourceParts.Part08
import Pro002V004.EndSourceParts.Part13
import Pro002V004.EndSourceParts.Part14
import Pro002V004.EndSourceParts.Part15
import Pro002V004.EndSourceParts.Part16
import Pro002V004.OriginalEndAuxiliaryFrameTools

section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory Matrix
open scoped Topology Manifold ContDiff BigOperators ENNReal InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalHalfLineContinuousGraphReads
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalEndGivenNativeSourcePair
open Pro002V004.OriginalEndGivenNativeTargetPair
open Pro002V004.OriginalEndGivenReferenceEntrance
open Pro002V004.OriginalActualEndNativeRoundtrip
open Pro002V004.OriginalEndReferenceSupport
open Pro002V004.OriginalEndTargetCutoffRows
open Pro002V004.OriginalEndTargetCylinderReturn
open Pro002V004.OriginalEndRetainedReferenceAbsorption
open Pro002V004.OriginalCylinderLiteralTensorProfiles
open Pro002V004.OriginalEndAuxiliaryCutoffRows
open Pro002V004.OriginalEndCylinderLocalSlot
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndGivenLocalSlot
open OriginalASDLinearizationToNativeFredholm
open scoped Classical
universe u v

/-- The original body estimate and retained physical cutoff data produce
an actual end local slot for the unchanged reference operator. Both native
source maps, both Borel target maps, the complete signed cylinder and both
reference identities are constructed from the original data. The sharp
compact commutator supplied by the same partition is retained literally.
The four base maps and every cutoff factorization remain explicit, so the
same local packet transfers to the original frozen P0 without changing Pi. -/
theorem same_original_body_estimate_and_end_cutoff_supply_the_actual_native_local_slot
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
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
    letI : MeasurableSpace P := borel P
    let Time := HalfTime
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, nativeRead (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (PRef value : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      (∀ x : X, (fun q => value x q) =ᵐ[S.measure] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 =>
          ((IX x : XT) (0 : Fin 2) q) (sourceIndex.symm j)) :
            EuclideanSpace ℝ (Fin 12))) →
      (∀ e, ∃ Cg : ℝ, 0 < Cg ∧ ∀ x : X,
        (∀ᵐ q ∂S.measure, value x q ≠ 0 → q ∈ endRegion e ∧ readTime e q < 2) →
        ‖x‖ ≤ Cg * (‖PRef x‖ + ‖value x‖)) →
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let mu := SphereIntegration.patchedConeMeasure Kb (nu : ℝ)
      letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
      let H := FixedCone.H Kb (nu : ℝ)
      let L := TimeL2 H
      let Tend := FixedCone.minimalHessian Kb hNu anchor
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      let sigma := ASDGeometry.endTimeSign side
      let kappa := if isR side then -S.delta side else 0
      IsSelfAdjoint Tend →
    ∀ (XE : ClosedSubmodule ℝ (L × L × L)),
      (∀ w : L × L × L, w ∈ XE.toSubmodule ↔
        WeakTimeDerivative H w.1 w.2.1 ∧ ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (w.1 t,w.2.2 t) ∈ Tend.graph) →
    ∀ (Pi : XE →L[ℝ] L) (PiInv : L →L[ℝ] XE),
      (∀ w : XE, Pi w = sigma • w.val.2.1 + w.val.2.2 + (sigma*kappa) • w.val.1) →
      PiInv.comp Pi = ContinuousLinearMap.id ℝ XE →
      Pi.comp PiInv = ContinuousLinearMap.id ℝ L →
    ∀ (chi : P → ℝ) (Ksharp : Set P)
      (M : X →L[ℝ] X) (MY D : Y →L[ℝ] Y) (Jsharp : X →L[ℝ] Y),
      (∀ q, chi q ≠ 0 → q ∈ endRegion side ∧ 2 ≤ readTime side q) →
      (∀ x, (fun q => value (M x) q) =ᵐ[S.measure] fun q => chi q • value x q) →
      (∀ x, (fun q => (IX (M x) : XT) (0 : Fin 2) q) =ᵐ[S.measure]
        fun q => chi q • (IX x : XT) (0 : Fin 2) q) →
      (∀ (b : NativeCore) (x : X),
        (IX x : XT) = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 1 b →
        ∃ bchi : NativeCore,
          bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 1 bchi) →
      (∀ y, (fun q => MY y q) =ᵐ[S.measure] fun q => chi q • y q) →
      PRef.comp M = MY.comp PRef + D.comp Jsharp →
      IsCompactOperator Jsharp →
      (∀ x, (fun q => Jsharp x q) =ᵐ[S.measure] Ksharp.indicator (fun q => value x q)) →
    ∃ (I : X →L[ℝ] XE) (R : XE →L[ℝ] X) (T : Y →L[ℝ] L) (N : L →L[ℝ] Y),
      OriginalActualCutoffLocalSlot.LocalRows S.measure value PRef chi Ksharp Pi
        (I.comp M) (M.comp R) (T.comp MY) (MY.comp N)
        (value.comp R) N Jsharp (Jsharp.comp R) (T.comp D) D := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time XT YT Y NativeCore nativeRead isR hRegular endRegion readTime
    hOpen hRegion hTime SX TY hSX hTY X _ _ IX IY sourceIndex targetFrame hTargetRead
    PRef value hPRef hValue hGarding side anchor Kb B mu
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  intro H L Tend sigma kappa hSelf XE hXE Pi PiInv hPi hInvPi hPiInv
    chi Ksharp M MY D Jsharp hChi hM hNativeM hCoreM hMY hComm hJ hJRead
  have endSourcePacketE17L205 :=
    one_original_auxiliary_cutoff_supplies_both_end_rows
  -- BEGIN SAME_PACKET_CANDIDATE E17L205
  run_tac do
    let names : Array Lean.Name := #[`rho, `hRho, `hRhoSupport, `hRhoZero, `hRhoOne, `hDerivZero, `hRhoBound, `Cderiv, `hCderiv, `hDerivBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE17L205).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E17L205_{i}"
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
  -- END SAME_PACKET_CANDIDATE E17L205
  have endSourcePacketE17L207 :=
    same_given_original_source_and_reference_supply_both_native_end_maps
      S hFrame hGeom hNu isR hRegular endRegion readTime hOpen hRegion hTime
        SX TY hSX hTY X IX IY sourceIndex targetFrame hTargetRead
        PRef value hPRef hValue hGarding
  -- BEGIN SAME_PACKET_CANDIDATE E17L207
  run_tac do
    let names : Array Lean.Name := #[`cyl, `hCylinder, `hCylinderTime, `hMeasure, `hMaps]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE17L207).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E17L207_{i}"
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
  -- END SAME_PACKET_CANDIDATE E17L207
  have endSourcePacketE17L212 :=
    hMaps side anchor rho hRho hRhoSupport hRhoZero hRhoBound
      Cderiv hCderiv.le hDerivBound (sigma*kappa) hSelf XE hXE Pi PiInv hPi hInvPi hPiInv
  -- BEGIN SAME_PACKET_CANDIDATE E17L212
  run_tac do
    let names : Array Lean.Name := #[`read0, `read1, `Rnative, `Inative, `W, `hRead0, `hRead1, `hReadNorm, `hReadCutoff, `hW, `hRnative, `hInative, `hROff, `hICore]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE17L212).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E17L212_{i}"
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
  -- END SAME_PACKET_CANDIDATE E17L212
  have endSourcePacketE17L216 :=
    same_given_actual_end_and_target_frame_supply_both_literal_target_maps
      S hFrame hGeom hNu endRegion readTime hOpen hRegion hTime cyl hCylinder
        (fun e => ⟨(hMeasure e).1,(hMeasure e).2.1⟩)
        TY hTY IY targetFrame hTargetRead side anchor
  -- BEGIN SAME_PACKET_CANDIDATE E17L216
  run_tac do
    let names : Array Lean.Name := #[`R0, `R2, `F, `T, `N, `half, `ReturnTime, `hR0, `hR2, `hBorel0, `hReverse0, `hBorel2, `hReverse2, `hF, `hFMeas, `hFInvMeas, `hHalf, `hT, `hReturnTime, `hN, `hNOff, `hNT, `hAdj, `hTN]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE17L216).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E17L216_{i}"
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
  -- END SAME_PACKET_CANDIDATE E17L216
  let U : TopologicalSpace.Opens P := ⟨endRegion side,hOpen side⟩
  let C := B × HalfTime
  let muC := mu.prod halfTimeMeasure
  let pos := fun t : HalfTime =>
    (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
  let q := fun p : C => Pro002Resume.OriginalEndSmoothMap.actualEndMap
    S.completion side (p.1,pos p.2)
  let j := fun p : C => (cyl side p).val
  have hPoint (p : C) : j p = q p := by
    apply Subtype.ext
    exact hCylinder side p
  have hMP : MeasurePreserving j muC (S.measure.restrict (endRegion side)) :=
    ⟨(hMeasure side).1.measurable,(hMeasure side).2.1⟩
  have hMPq : MeasurePreserving q muC (S.measure.restrict (endRegion side)) := by
    have hjq : j = q := funext hPoint
    exact (congrArg (fun f : C → P =>
      MeasurePreserving f muC (S.measure.restrict (endRegion side))) hjq).mp hMP
  have hSign : sigma = 1 ∨ sigma = -1 := by
    cases side <;> simp [sigma,ASDGeometry.endTimeSign]
  let sign : SU2OneForm.RealForm →L[ℝ] SU2OneForm.RealForm :=
    (temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap
  let Sign : H →L[ℝ] H := sign.compLpL 2 mu
  let SignTime : L →L[ℝ] L := Sign.compLpL 2 (volume : Measure ℝ)
  let I : X →L[ℝ] XE := Inative.comp IX.toContinuousLinearMap
  let R : XE →L[ℝ] X := IX.symm.toContinuousLinearMap.comp Rnative
  let Mnative : SX →L[ℝ] SX := IX.toContinuousLinearMap.comp
    (M.comp IX.symm.toContinuousLinearMap)
  let nativeValue : X →L[ℝ] L := fullCylinderLinearProfile.toContinuousLinearMap.comp
    ((sign.compLpL 2 muC).comp (read0.comp IX.toContinuousLinearMap))
  have hNativeM' (x : SX) : (fun z => (Mnative x : XT) (0 : Fin 2) z) =ᵐ[S.measure]
      fun z => chi z • (x : XT) (0 : Fin 2) z := by
    simpa only [Mnative,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      IX.apply_symm_apply] using hNativeM (IX.symm x)
  have hReadM := hReadCutoff chi Mnative hNativeM'
  have hMnativeIX (x : X) : Mnative (IX x) = IX (M x) := by
    change IX (M (IX.symm (IX x))) = IX (M x)
    exact congrArg (fun z : X => IX (M z)) (IX.symm_apply_apply x)
  have hReadMX (x : X) : (fun p => read0 (IX (M x)) p) =ᵐ[muC]
      fun p => chi (j p) • read0 (IX x) p := by
    have h : (fun p : C => read0 (Mnative (IX x)) p) =ᵐ[muC]
        fun p : C => chi (j p) • read0 (IX x) p := hReadM (IX x)
    exact (congrArg
      (fun z : SX => (fun p : C => read0 z p) =ᵐ[muC]
        fun p : C => chi (j p) • read0 (IX x) p)
      (hMnativeIX x)).mp h
  have hOff (z : P) (hz : z ∉ U) : chi z = 0 := by
    by_contra hn
    exact hz (hChi z hn).1
  have hRhoUnit (p : C) (hp : chi (j p) ≠ 0) : rho p.2.val = 1 := by
    apply hRhoOne
    simpa only [j,hCylinderTime] using (hChi (j p) hp).2
  have hDrho (p : C) : chi (j p)*deriv rho p.2.val = 0 := by
    by_cases hp : chi (j p) = 0
    · rw [hp,zero_mul]
    · have ht : 2 ≤ p.2.val := by simpa only [j,hCylinderTime] using (hChi (j p) hp).2
      rw [hDerivZero _ ht,mul_zero]
  let valueCyl : XE →L[ℝ] L :=
    (ContinuousLinearMap.fst ℝ L (L × L)).comp XE.toSubmodule.subtypeL
  have hNativeRoundtrip : Rnative.comp (Inative.comp Mnative) = Mnative :=
    same_actual_end_entrance_and_return_have_the_given_native_cutoff_roundtrip
      S hGeom hNu SX hSX side U (cyl side) read0 hReadNorm chi Mnative hOff hNativeM' hReadM
        rho W hW hRhoUnit XE valueCyl Rnative Inative hRnative hInative (fun v => hROff v 0)
  have hRIM : R.comp (I.comp M) = M := by
    apply ContinuousLinearMap.ext
    intro x
    change IX.symm (Rnative (Inative (IX (M x)))) = M x
    have h : Rnative (Inative (Mnative (IX x))) = Mnative (IX x) :=
      congrArg (fun A : SX →L[ℝ] SX => A (IX x)) hNativeRoundtrip
    have h' : Rnative (Inative (IX (M x))) = IX (M x) :=
      (congrArg (fun z : SX => Rnative (Inative z) = z) (hMnativeIX x)).mp h
    exact (congrArg (fun z : SX => IX.symm z) h').trans (IX.symm_apply_apply (M x))
  have hSignInvolution (f : L) : SignTime (SignTime f) = f := by
    apply Lp.ext
    filter_upwards [Sign.coeFn_compLpL (SignTime f),Sign.coeFn_compLpL f] with t ht0 ht1
    rw [ht0,ht1]
    apply Lp.ext
    filter_upwards [sign.coeFn_compLpL (Sign (f t)),sign.coeFn_compLpL (f t)] with b hb0 hb1
    rw [hb0,hb1]
    exact temporalSignedRead_involution sigma hSign (f t b)
  have hValue (v : XE) : (I (R v)).val.1 = W (W v.val.1) := by
    change (Inative (IX (IX.symm (Rnative v)))).val.1 = _
    exact (congrArg (fun z : SX => (Inative z).val.1)
      (IX.apply_symm_apply (Rnative v))).trans
      ((hInative (Rnative v)).trans
        ((congrArg (fun f : L => W (SignTime f)) (hRnative v)).trans
          (congrArg W (hSignInvolution (W v.val.1)))))
  have endSourcePacketE17L294 := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := H) (volume : Measure ℝ) (deriv rho)
      (hRho.continuous_deriv (by simp)).aestronglyMeasurable Cderiv
      (Eventually.of_forall hDerivBound)
  -- BEGIN SAME_PACKET_CANDIDATE E17L294
  let DW : L →L[ℝ] L := endSourcePacketE17L294.choose
  have hDW : ∀ f : L, (fun t => DW f t) =ᵐ[(volume : Measure ℝ)]
      fun t => deriv rho t • f t := endSourcePacketE17L294.choose_spec
  -- END SAME_PACKET_CANDIDATE E17L294
  have hEntrance (x : X) : Pi (I x) = W (T (PRef x)) + sigma • DW (nativeValue x) := by
    have hLiteral : Pi (I x) =
        W (fullCylinderLinearProfile (half (PRef x))) + sigma • DW (nativeValue x) :=
      same_original_given_reference_and_native_entrance_have_the_literal_cylinder_row
        S hGeom hNu isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
          hTargetRead PRef hPRef side anchor (fun p => (R0 p).toLinearIsometry)
          (fun p => (R2 p).toLinearIsometry) hR0 hR2 hMPq half hHalf read0 read1 hRead0 hRead1
          rho hRho 1 Cderiv hRhoBound hDerivBound W DW hW hDW XE Inative Pi hPi hICore x
    exact hLiteral.trans ((congrArg
      (fun f : L => W f + sigma • DW (nativeValue x)) (hT (PRef x))).symm)
  have hNTMY : N.comp (T.comp MY) = MY :=
    same_end_indicator_roundtrip_returns_the_original_target_cutoff
      S.measure (endRegion side) T N hNT chi MY hMY hOff
  have hMYNT : MY.comp (N.comp T) = MY :=
    same_end_indicator_roundtrip_is_identity_after_the_original_target_cutoff
      S.measure (endRegion side) T N hNT chi MY hMY hOff
  have hHalfF (y : Y) : (fun p => half y p) =ᵐ[muC] fun p => F p (y (j p)) := by
    filter_upwards [hHalf y,hF] with p hh hf
    rw [hh,hPoint]
    exact (hf (y (q p))).symm
  have hHalfMY := same_actual_end_target_read_keeps_the_given_cutoff
    S.measure muC (endRegion side) j hMP F half hHalfF chi MY hMY
  have hTargetTimeRows :=
    same_retained_target_cutoff_absorbs_both_auxiliary_time_rows
      mu half MY (fun p => chi (j p)) hHalfMY rho (deriv rho) hRhoUnit hDrho W DW hW hDW
  have hTargetAbsorb := hTargetTimeRows.1
  have hTargetZero := hTargetTimeRows.2
  have hTargetAbsorb' (y : Y) : W (T (MY y)) = T (MY y) := by
    simpa only [hT] using hTargetAbsorb y
  have hTargetZero' (y : Y) : DW (T (MY y)) = 0 := by
    simpa only [hT] using hTargetZero y
  have hMYSym := same_literal_scalar_L2_cutoff_is_symmetric S.measure chi MY hMY
  have hWSym := same_literal_scalar_L2_cutoff_is_symmetric
    (volume : Measure ℝ) rho W hW
  have hDWSym := same_literal_scalar_L2_cutoff_is_symmetric
    (volume : Measure ℝ) (deriv rho) DW hDW
  have hReturnAbsorb : MY.comp (N.comp W) = MY.comp N :=
    same_symmetric_cutoff_absorption_passes_to_the_actual_return T N hAdj MY W
      hMYSym hWSym hTargetAbsorb'
  have hReturnZero : MY.comp (N.comp DW) = 0 :=
    same_symmetric_cutoff_annihilation_passes_to_the_actual_return T N hAdj MY DW
      hMYSym hDWSym hTargetZero'
  let core := fun a : NativeCore => IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX a)
  have hDense : DenseRange core := IX.symm.surjective.denseRange.comp
    (actual_original_core_in_source_submodule_denseRange S 1 SX hSX) IX.symm.continuous
  have hCoreSupport (a : NativeCore) : ∀ᵐ z ∂S.measure,
      chi z = 0 → PRef (M (core a)) z = 0 := by
    have hX : (IX (core a) : XT) = ASDDomains.jetMap S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1 a := by
      change (IX (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX a)) : XT) = _
      rw [IX.apply_symm_apply]
      rfl
    have endSourcePacketE17L345 := hCoreM a (core a) hX
    -- BEGIN SAME_PACKET_CANDIDATE E17L345
    run_tac do
      let names : Array Lean.Name := #[`bchi, `hTensor, `hMap]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE17L345).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"end_source_tail_E17L345_{i}"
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
    -- END SAME_PACKET_CANDIDATE E17L345
    have hSupport := same_given_reference_core_output_keeps_its_actual_native_support
      S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hTargetRead
        SX X IX PRef hPRef {z : P | chi z ≠ 0} bchi (M (core a)) hMap (by
          intro z hz
          have hchi : chi z = 0 := Classical.byContradiction (fun hne => hz hne)
          rw [congrFun hTensor z,hchi,zero_smul])
    filter_upwards [hSupport] with z hz
    intro hchi
    exact hz (fun hne => hne hchi)
  have hEntranceAbsorb (x : X) : W (T (PRef (M x))) = T (PRef (M x)) := by
    simpa only [hT] using same_native_cutoff_core_support_absorbs_the_auxiliary_reference_return
      mu S.measure (endRegion side) j hMP
        (fun p => (F p).toContinuousLinearEquiv.toContinuousLinearMap)
        half hHalfF core hDense M PRef chi hCoreSupport rho hRhoUnit W hW x
  have hEntranceZero (x : X) : DW (nativeValue (M x)) = 0 := by
    apply same_annihilated_halfline_coefficient_has_zero_full_time_product
      mu (deriv rho) DW hDW (sign.compLpL 2 muC (read0 (IX (M x))))
    filter_upwards [sign.coeFn_compLpL (read0 (IX (M x))),hReadMX x] with p hs hp
    rw [hs,hp,map_smul,smul_smul,mul_comm,hDrho,zero_smul]
  refine ⟨I,R,T,N,?_⟩
  exact same_original_cylinder_and_native_values_supply_the_actual_end_local_slot
    S.measure value PRef H Tend XE hXE I R T N sigma (sigma*kappa) Pi hPi
      rho hRho W DW hW hDW nativeValue hEntrance hValue chi Ksharp M MY D Jsharp
      hM hMY hRIM hNTMY hMYNT hComm hEntranceAbsorb hEntranceZero hReturnAbsorb hReturnZero hJ hJRead

end Pro002V004.OriginalEndGivenLocalSlot
end

end -- isolated original source unit
