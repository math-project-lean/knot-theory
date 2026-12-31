import Pro002V004.OriginalEndAuxiliaryFrameTools
import Pro002V004.OriginalGlobalAndEndReferenceFoundation

section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002HigherNativeTarget
open Pro002Resume.OriginalEndSmoothMap
open Pro002V004.OriginalEndActualTargetPointIsometry
open Pro002V004.OriginalEndPositiveTargetPairing
open Pro002V004.OriginalActualSignedEndTargetPacket
open Pro002V004.OriginalEndTargetCylinderReturn
open Pro002V004.OriginalEndGivenAllRankFrames
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndGivenNativeTargetPair
open scoped Classical
universe u

/-- The retained actual chart and unchanged supplied native target frame
produce both cylinder target maps. The original rank-zero/rank-two CFC
frames, their two Borel directions, and the literal signed target read are
retained together with the exact regional roundtrip and adjoint identity. -/
theorem same_given_actual_end_and_target_frame_supply_both_literal_target_maps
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
    let B := fun e => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let mu := fun e => SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (nu : ℝ)
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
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
    ∀ (cyl : ∀ e, B e × Time ≃ₜ ↥(endRegion e)),
      (∀ e p, ((cyl e p).val).val = ASDGeometry.openEndMap (K := K) (d := disk) e
        (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) →
      (∀ e, let j := fun p => (cyl e p).val
        MeasurableEmbedding j ∧ Measure.map j ((mu e).prod halfTimeMeasure) =
          S.measure.restrict (endRegion e)) →
    ∀ (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue),
      (∀ f : Y, nativeRead (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (side : Bool) (anchor : Circle),
      letI : IsFiniteMeasure (mu side) := SphereIntegration.patchedConeMeasure_isFinite
        (ASDGeometry.endKnot (K := K) side) hNu
      let C := B side × Time
      let muC := (mu side).prod halfTimeMeasure
      let L := Lp (Lp SU2OneForm.RealForm 2 (mu side)) 2 (volume : Measure ℝ)
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
      let q := fun p : C => actualEndMap S.completion side (p.1,pos p.2)
      let directions := fun p : C => actualEndMetricFrame S side (p.1.val,pos p.2)
        (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) anchor
      let color := fun p : C =>
        AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (originalActualAdjointEndCoefficientLinear S.bundle side (q p))
      let sigma := ASDGeometry.endTimeSign side
      ∃ (R0 : C → NativeZeroValue ≃ₗᵢ[ℝ] EndZero)
        (R2 : C → NativeTwoValue ≃ₗᵢ[ℝ] EndTwo)
        (F : C → EuclideanSpace ℝ (Fin 12) ≃ₗᵢ[ℝ] SU2OneForm.RealForm)
        (T : Y →L[ℝ] L) (N : L →L[ℝ] Y)
        (half : Y →L[ℝ] Lp SU2OneForm.RealForm 2 muC)
        (ReturnTime : L →L[ℝ] Lp SU2OneForm.RealForm 2 muC),
        (∀ p (a : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4))
          (ASDAdjoint.Fiber S.bundle (q p))),
          R0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (q p) ASDDomains.coefficientBasis a) =
              WithLp.toLp 2 (fun alpha => color p (a (fun j => directions p (alpha j))))) ∧
        (∀ p (a : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4))
          (ASDAdjoint.Fiber S.bundle (q p))),
          R2 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (q p) ASDDomains.coefficientBasis a) =
              WithLp.toLp 2 (fun alpha => color p (a (fun j => directions p (alpha j))))) ∧
        (∀ v, Measurable (fun p => R0 p v)) ∧
        (∀ w, Measurable (fun p => (R0 p).symm w)) ∧
        (∀ v, Measurable (fun p => R2 p v)) ∧
        (∀ w, Measurable (fun p => (R2 p).symm w)) ∧
        (∀ᵐ p ∂muC, ∀ v, F p v =
          pointTargetRead sigma (R0 p).toLinearIsometry (R2 p).toLinearIsometry (targetFrame (q p) v)) ∧
        AEStronglyMeasurable (fun p => (F p).toContinuousLinearEquiv.toContinuousLinearMap) muC ∧
        AEStronglyMeasurable (fun p => (F p).symm.toContinuousLinearEquiv.toContinuousLinearMap) muC ∧
        (∀ y, (fun p => half y p) =ᵐ[muC] fun p =>
          pointTargetRead sigma (R0 p).toLinearIsometry (R2 p).toLinearIsometry
            (targetFrame (q p) (y (q p)))) ∧
        (∀ y, T y = fullCylinderLinearProfile (half y)) ∧
        (∀ y, ReturnTime (fullCylinderLinearProfile y) = y) ∧
        (∀ f, (fun p => N f (cyl side p).val) =ᵐ[muC]
          fun p => (F p).symm (ReturnTime f p)) ∧
        (∀ f, ∀ᵐ q ∂S.measure, q ∉ endRegion side → N f q = 0) ∧
        (∀ y, (fun q => N (T y) q) =ᵐ[S.measure] (endRegion side).indicator y) ∧
        (∀ y f, inner ℝ (T y) f = inner ℝ y (N f)) ∧
        (∀ y, T (N (fullCylinderLinearProfile y)) = fullCylinderLinearProfile y) := by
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
  intro _P Time B mu YT Y nativeRead endRegion readTime hOpen hRegion hTime
    cyl hCylinder hMeasure TY hTY IY targetFrame hTarget side anchor
  letI : IsFiniteMeasure (mu side) := SphereIntegration.patchedConeMeasure_isFinite
    (ASDGeometry.endKnot (K := K) side) hNu
  intro C muC L pos q directions color sigma
  have endSourcePacketE08L185 :=
    same_given_actual_end_chart_has_its_two_way_Borel_tensor_frames
      S hFrame hGeom hNu endRegion readTime hOpen hRegion hTime cyl hCylinder side anchor 0
  -- BEGIN SAME_PACKET_CANDIDATE E08L185
  run_tac do
    let names : Array Lean.Name := #[`R0, `hR0, `hBorel0, `hReverse0]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE08L185).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E08L185_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``Exists 2 then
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
  -- END SAME_PACKET_CANDIDATE E08L185
  have endSourcePacketE08L188 :=
    same_given_actual_end_chart_has_its_two_way_Borel_tensor_frames
      S hFrame hGeom hNu endRegion readTime hOpen hRegion hTime cyl hCylinder side anchor 2
  -- BEGIN SAME_PACKET_CANDIDATE E08L188
  run_tac do
    let names : Array Lean.Name := #[`R2, `hR2, `hBorel2, `hReverse2]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE08L188).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E08L188_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``Exists 2 then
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
  -- END SAME_PACKET_CANDIDATE E08L188
  have hPoint (p : C) : (cyl side p).val = q p := by
    apply Subtype.ext
    exact hCylinder side p
  have hActual0 (p : C)
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q p))) :
      R0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (q p) ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun alpha => color p (a (fun j => directions p (alpha j)))) := by
    let aGlobal : ASDAdjoint.CovariantTensor S.bundle 0 := Function.update (fun _ => 0) (q p) a
    have h := hR0 p (aGlobal (cyl side p).val)
    rw [hPoint p] at h
    simpa only [aGlobal,Function.update_self] using h
  have hActual2 (p : C)
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q p))) :
      R2 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (q p) ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun alpha => color p (a (fun j => directions p (alpha j)))) := by
    let aGlobal : ASDAdjoint.CovariantTensor S.bundle 2 := Function.update (fun _ => 0) (q p) a
    have h := hR2 p (aGlobal (cyl side p).val)
    rw [hPoint p] at h
    simpa only [aGlobal,Function.update_self] using h
  have hMP : MeasurePreserving (fun p => (cyl side p).val) muC
      (S.measure.restrict (endRegion side)) := ⟨(hMeasure side).1.measurable,(hMeasure side).2⟩
  have hMPq : MeasurePreserving q muC (S.measure.restrict (endRegion side)) := by
    simpa only [hPoint] using hMP
  have endSourcePacketE08L218 :=
    same_original_target_and_completion_supply_the_signed_end_isometry
      S hGeom hNu side anchor C muC (fun p => (p.1.val,pos p.2))
        (fun p => p.2.property)
        (fun p => actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2))
        (fun p => (R0 p).toLinearIsometry) (fun p => (R2 p).toLinearIsometry)
        hActual0 hActual2 (fun v => (hBorel0 v).aestronglyMeasurable)
        (fun v => (hBorel2 v).aestronglyMeasurable)
        (endRegion side) hMPq TY IY targetFrame hTY hTarget
  -- BEGIN SAME_PACKET_CANDIDATE E08L218
  run_tac do
    let names : Array Lean.Name := #[`F, `A, `hF, `hFMeas, `hInvMeas, `hA, `hAinv]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE08L218).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E08L218_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``Exists 2 then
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
  -- END SAME_PACKET_CANDIDATE E08L218
  have hAFrame (x : Lp (EuclideanSpace ℝ (Fin 12)) 2 muC) :
      (fun p => A x p) =ᵐ[muC] fun p => F p (x p) := by
    filter_upwards [hA x,hF] with p ha hf
    exact ha.trans (hf (x p)).symm
  have endSourcePacketE08L231 :=
    same_actual_target_read_and_inverse_give_the_full_cylinder_pair
      S.measure muC (endRegion side) (hOpen side).measurableSet
        (cyl side).toEquiv (hMeasure side).1 hMP F A hAFrame hAinv fullCylinderLinearProfile
  -- BEGIN SAME_PACKET_CANDIDATE E08L231
  run_tac do
    let names : Array Lean.Name := #[`T, `N, `half, `ReturnTime, `hHalf, `hT, `hReturn, `hN, `hNOff, `hNT, `hAdj, `hTN]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endSourcePacketE08L231).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"end_source_tail_E08L231_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``Exists 2 then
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
  -- END SAME_PACKET_CANDIDATE E08L231
  refine ⟨R0,R2,F,T,N,half,ReturnTime,hActual0,hActual2,hBorel0,hReverse0,
    hBorel2,hReverse2,hF,hFMeas,hInvMeas,?_,hT,hReturn,hN,hNOff,hNT,hAdj,hTN⟩
  intro y
  filter_upwards [hHalf y,hF] with p hh hf
  have hValue : y ((cyl side).toEquiv p).val = y (q p) :=
    congrArg (fun z : P => y z) (hPoint p)
  exact hh.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 12) => F p v)
    hValue).trans (hf (y (q p))))

end Pro002V004.OriginalEndGivenNativeTargetPair
end

end -- isolated original source unit
