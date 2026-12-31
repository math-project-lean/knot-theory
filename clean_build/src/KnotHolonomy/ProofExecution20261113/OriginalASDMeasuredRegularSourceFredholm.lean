import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich
import Pro002V004.OriginalEndNativeSourceAndLocalSlot
import Pro002V004.OriginalEndFrozenReferenceRows
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCompactLocalCorrectionAssembly
import Pro002V004.OriginalActualBodyLowAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalEnds
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualMeasures
import Pro002V004.OriginalGlobalAndEndReferenceFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SourceAndHigherDataAtOne
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenFrozenReferenceComparison
import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.OriginalEndHigherNativeGain
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002HigherConsumer

/-! V004 final source candidate. No successful build, contract audit, or reimport is claimed. -/

/- Preserved proof unit: Pro002V004.OriginalEndActualFrozenLocalSlot -/
section V004FinalProofUnit1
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

namespace Pro002V004.OriginalEndActualFrozenLocalSlot
open scoped Classical
universe u v

/-- Keep the actual signed cylinder and both inverse equations while passing
from the reference operator to the supplied original frozen P0. Locality and
vanishing are derived from the original regular source and retained cutoff.
The public-universe carrier transport preserves every literal map. -/
theorem same_actual_end_slot_keeps_the_original_frozen_operator_and_inverse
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
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
    ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) →
    ∀ (P0 : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun p => freeze p • a p) SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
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
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
      (∀ p, chi p ≠ 0 → freeze p = 0) →
      (∀ y : Y, nativeRead (IY (MY y)) =ᵐ[S.measure]
        fun p => chi p • nativeRead (IY y) p) →
    let ex : ULift.{v} XE ≃L[ℝ] XE := ContinuousLinearEquiv.ulift
    let ey : ULift.{v} L ≃L[ℝ] L := ContinuousLinearEquiv.ulift
    let PiU := ey.symm.toContinuousLinearMap.comp (Pi.comp ex.toContinuousLinearMap)
    let InvU := ex.symm.toContinuousLinearMap.comp (PiInv.comp ey.toContinuousLinearMap)
    ∃ (sIn : X →L[ℝ] ULift.{v} XE) (sOut : ULift.{v} XE →L[ℝ] X)
      (tIn : Y →L[ℝ] ULift.{v} L) (tOut : ULift.{v} L →L[ℝ] Y)
      (readL : ULift.{v} XE →L[ℝ] Y) (readN : ULift.{v} L →L[ℝ] Y)
      (Jh : ULift.{v} XE →L[ℝ] Y) (Dg : Y →L[ℝ] ULift.{v} L),
      OriginalActualCutoffLocalSlot.LocalRows S.measure value P0 chi Ksharp PiU
        sIn sOut tIn tOut readL readN Jsharp Jh Dg D ∧
      InvU.comp PiU = ContinuousLinearMap.id ℝ (ULift.{v} XE) ∧
      PiU.comp InvU = ContinuousLinearMap.id ℝ (ULift.{v} L) ∧
      (∀ x : XE, ey (PiU (ex.symm x)) =
        sigma • x.val.2.1 + x.val.2.2 + (sigma*kappa) • x.val.1) := by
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
    PRef value hPRef hValue hGarding a aHigher ha freeze hFreeze hBounds P0 hP0
    side anchor Kb B mu
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  intro H L Tend sigma kappa hSelf XE hXE Pi PiInv hPi hInvPi hPiInv
    chi Ksharp M MY D Jsharp hChi hM hNativeM hCoreM hMY hComm hJ hJRead
    hChiSmooth hFreezeZero hMYNative ex ey PiU InvU
  have finalRawPacketL261 :=
    OriginalEndGivenLocalSlot.same_original_body_estimate_and_end_cutoff_supply_the_actual_native_local_slot
      S hFrame hGeom hNu isR hRegular endRegion readTime hOpen hRegion hTime
        SX TY hSX hTY X IX IY sourceIndex targetFrame hTargetRead
        PRef value hPRef hValue hGarding side anchor hSelf XE hXE Pi PiInv
        hPi hInvPi hPiInv chi Ksharp M MY D Jsharp hChi hM hNativeM hCoreM
        hMY hComm hJ hJRead
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L261
  run_tac do
    let names : Array Lean.Name := #[`I, `R, `T, `N, `hRows]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL261).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L261_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L261
  have hLocal :=
    OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff.same_regular_source_proves_the_given_frozen_reference_cutoff_locality
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY
        targetFrame hTargetRead a aHigher ha freeze hFreeze hBounds
        P0 PRef hP0 hPRef chi hChiSmooth M MY hCoreM hMYNative
  have hZero :=
    OriginalASDMeasuredPRO002GivenFrozenEndDifference.same_regular_frozen_source_has_zero_difference_on_the_actual_end_cutoff
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY
        targetFrame hTargetRead a aHigher ha freeze hFreeze hBounds
        P0 PRef hP0 hPRef chi MY hFreezeZero hMYNative
  have hOriginal :=
    OriginalEndFrozenReferenceRows.same_actual_end_vanishing_preserves_the_literal_reference_local_rows
      S.measure value P0 PRef chi Ksharp M MY (I.comp M) R T N Pi Jsharp D
        hLocal hZero hRows
  have hLifted := OriginalActualCutoffLocalSlot.same_local_rows_transport_by_the_given_equivalences
    S.measure value P0 chi Ksharp Pi (I.comp M) (M.comp R) (T.comp MY) (MY.comp N)
      (value.comp R) N Jsharp (Jsharp.comp R) (T.comp D) D hOriginal ex ey
  have hInverse := OriginalActualCutoffLocalSlot.same_end_inverse_transports_on_both_sides
    Pi PiInv PiInv rfl hInvPi hPiInv ex ey
  refine ⟨ex.symm.toContinuousLinearMap.comp (I.comp M),
    (M.comp R).comp ex.toContinuousLinearMap,
    ey.symm.toContinuousLinearMap.comp (T.comp MY),
    (MY.comp N).comp ey.toContinuousLinearMap,
    (value.comp R).comp ex.toContinuousLinearMap,
    N.comp ey.toContinuousLinearMap,
    (Jsharp.comp R).comp ex.toContinuousLinearMap,
    ey.symm.toContinuousLinearMap.comp (T.comp D),
    hLifted,hInverse.2.1,hInverse.2.2,?_⟩
  intro x
  simpa only [PiU,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hPi x

#print axioms same_actual_end_slot_keeps_the_original_frozen_operator_and_inverse
end Pro002V004.OriginalEndActualFrozenLocalSlot
end
end V004FinalProofUnit1

/- Preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGlobalAtlas -/
section V004FinalProofUnit2
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualAxisLocalSlot
open OriginalASDMeasuredPRO002ActualOrdinaryLocalSlot
open OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff
open OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
open OriginalASDMeasuredPRO002GivenEndNonempty
open Pro002V004.OriginalActualCutoffLocalSlot
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

open KnotHolonomy.ProofExecution20261021
open scoped InnerProductSpace Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGlobalAtlas
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The same once selected native partition and original body estimates
supply the body and both actual end slots for the supplied original P0.
Both compact body defects and both literal end inverse equations are kept.
The mesh is selected only after all numerical thresholds are supplied. -/
theorem same_original_body_and_two_ends_supply_one_actual_global_atlas :
    ∃ deltaAxis > (0 : ℝ),deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNuR : 0 < (nu : ℝ)) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (p : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 p,(WithLp.ofLp y).2 0 p)
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY) (value : X →L[ℝ] H)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective value →
      (∀ x : X,(fun p => value x p) =ᵐ[mu] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun p => targetFrame p (y p)) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    Disjoint (endRegion false) (endRegion true) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
    ∀ (freeze : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
      (∀ p,0 ≤ freeze p ∧ freeze p ≤ 1) →
    ∀ (P0 Pref Kref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight (fun p => freeze p • a p) SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
      Kref = P0-Pref → IsCompactOperator Kref →
    ∀ (zEnd : Bool → Circle) (etaEnd : Bool → ℝ),
    letI : ∀ e : Bool, Decidable (isR e) := fun _ => Classical.propDecidable _
    let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e
    let EndH := fun e : Bool =>
      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (nu : ℝ)
    let EndT := fun e : Bool =>
      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
        (EndK e) hNuR (zEnd e) (S.boundary e).val
          (S.boundary e).property.1 (S.boundary e).property.2
    let sigma := ASDGeometry.endTimeSign
    let shift := fun e : Bool => if isR e then -(sigma e) * S.delta e else 0
    (∀ e : Bool,
      (EndT e).adjoint = EndT e ∧ 0 < etaEnd e ∧
      (∀ x : (EndT e).domain,
        (∀ z : (EndT e).domain, EndT e z = 0 →
          inner ℝ (x : EndH e) (z : EndH e) = 0) →
        etaEnd e * ‖(x : EndH e)‖ ≤ ‖EndT e x‖) ∧
      (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
      (isR e → S.delta e < etaEnd e / 2)) →
    (∀ e p, p ∈ endRegion e → (2 : ℝ) ≤ r e p → freeze p = 0) →
    ∃ deltaOrdinary > (0 : ℝ),
    ∀ (delta : ℝ),0 < delta → delta ≤ deltaAxis → delta ≤ deltaOrdinary →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,
        let c := extChartAt (𝓡 4) a
        let coord := fun z : Model 4 => c a+L a z
        let qMap := fun z : Model 4 => c.symm (coord z)
        let dir := fun (z : Model 4) (i : Fin 4) =>
          mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i 1)
        let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
          S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
        IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧ IsCompact (closure (Uhat a)) ∧
        closure (Uhat a) ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
        closure (Uhat a) ⊆ physicalOpenBox ∧
        (∀ z ∈ Uhat a,coord z ∈ c.target) ∧
        ∀ z ∈ closure (Uhat a),(gram z).PosDef ∧ ‖gram z-1‖ < delta ∧
          (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
          ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
            Matrix.det (fun i j : Fin 4 =>
              (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i) =
                Real.sqrt (Matrix.det (gram z))) →
    ∃ (q : ℕ) (V : Fin q → Set P) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ j : Fin q,IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
      (∀ p : P,(∃ j : Fin q,p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i) ∧
        ∀ p : P,0 ≤ chi i p ∧ chi i p ≤ 1) ∧
      (∀ p : P,∑ i : Fin q ⊕ Bool,(chi i p)^2 = 1) ∧
      (∀ j : Fin q,tsupport (chi (.inl j)) ⊆ V j) ∧
      (∀ e : Bool,tsupport (chi (.inr e)) ⊆ endRegion e) ∧
      (∀ e p,p ∈ endRegion e → (3 : ℝ) ≤ r e p →
        chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0) ∧
      (∀ i : Fin q ⊕ Bool,ASDDomains.OrbifoldScalar S.bundle S.atlas (chi i)) ∧
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) ∧
      (∀ e p,chi (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) ∧
      (∀ (e : Bool) (p : P),p ∈ endRegion e →
        chi (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))) ∧
    ∃ (B : Set P) (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
      (MY Dcut : (Fin q ⊕ Bool) → H →L[ℝ] H)
      (Jsharp : (Fin q ⊕ Bool) → X →L[ℝ] H),
      MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => value (M i x) p) =ᵐ[mu]
        fun p => chi i p • value x p) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => (IX (M i x) : XT) 0 p) =ᵐ[mu]
        fun p => chi i p • (IX x : XT) 0 p) ∧
      (∀ (i : Fin q ⊕ Bool) (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M i x) : XT) = jet bchi) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),(fun p => MY i y p) =ᵐ[mu]
        fun p => chi i p • y p) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),nativeRead (IY (MY i y)) =ᵐ[mu]
        fun p => chi i p • nativeRead (IY y) p) ∧
      (∑ i : Fin q ⊕ Bool,(M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
      (∑ i : Fin q ⊕ Bool,(MY i).comp (MY i)) = ContinuousLinearMap.id ℝ H ∧
      (∀ i : Fin q ⊕ Bool,IsCompactOperator (Jsharp i) ∧
        (∀ x : X,(fun p => Jsharp i x p) =ᵐ[mu] B.indicator (fun p => value x p)) ∧
        Pref.comp (M i) = (MY i).comp Pref+(Dcut i).comp (Jsharp i)) ∧
      (∀ j : Fin q,SameOrdinaryCutoffHilbertLeftBounds Pref Pref (M (.inl j))) ∧
      ∃ Cg : ℝ,0 < Cg ∧ (∀ (e : Bool) (x : X),
        (∀ᵐ p ∂mu,value x p ≠ 0 → p ∈ endRegion e ∧ r e p < 2) →
        ‖x‖ ≤ Cg * (‖Pref x‖+‖value x‖)) ∧
    let LE := fun e => Task0606TimeConvolution.TimeL2 (EndH e)
    ∃ (XE : ∀ e, ClosedSubmodule ℝ (LE e × LE e × LE e)),
      (∀ e z, z ∈ (XE e).toSubmodule ↔
        Task0606GenericRegularity.WeakTimeDerivative (EndH e) z.1 z.2.1 ∧
        ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (z.1 t,z.2.2 t) ∈ (EndT e).graph) ∧
    let XL : (Fin q ⊕ Bool) → Type v :=
      Sum.elim (fun _ => ULift.{v} actualRieszFirstBodyGraph) (fun e => ULift.{v} (XE e))
    let YL : (Fin q ⊕ Bool) → Type v :=
      Sum.elim (fun _ => ULift.{v} PeriodicBodyL2) (fun e => ULift.{v} (LE e))
    letI gXL : ∀ i, NormedAddCommGroup (XL i) := fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
    letI gYL : ∀ i, NormedAddCommGroup (YL i) := fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
    letI : ∀ i, TopologicalSpace (XL i) :=
      fun i => (gXL i).toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : ∀ i, TopologicalSpace (YL i) :=
      fun i => (gYL i).toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : ∀ i, IsTopologicalAddGroup (XL i) :=
      fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
    letI : ∀ i, IsTopologicalAddGroup (YL i) :=
      fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
    letI sXL : ∀ i, NormedSpace ℝ (XL i) := fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
    letI sYL : ∀ i, NormedSpace ℝ (YL i) := fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
    letI : ∀ i, Module ℝ (XL i) := fun i => (sXL i).toModule
    letI : ∀ i, Module ℝ (YL i) := fun i => (sYL i).toModule
    ∃ (Pi : ∀ i, XL i →L[ℝ] YL i) (Ai Bi : ∀ i, YL i →L[ℝ] XL i)
      (sIn : ∀ i, X →L[ℝ] XL i) (sOut : ∀ i, XL i →L[ℝ] X)
      (tIn : ∀ i, H →L[ℝ] YL i) (tOut : ∀ i, YL i →L[ℝ] H)
      (readL : ∀ i, XL i →L[ℝ] H) (readN : ∀ i, YL i →L[ℝ] H)
      (Jh : ∀ i, XL i →L[ℝ] H) (Dg : ∀ i, H →L[ℝ] YL i),
      (∀ i,LocalRows mu value P0 (chi i) B (Pi i) (sIn i) (sOut i)
        (tIn i) (tOut i) (readL i) (readN i) (Jsharp i) (Jh i) (Dg i) (Dcut i)) ∧
      (∀ j : Fin q,IsCompactOperator
        (ContinuousLinearMap.id ℝ (XL (.inl j))-(Ai (.inl j)).comp (Pi (.inl j)) :
          XL (.inl j) →L[ℝ] XL (.inl j)) ∧
        IsCompactOperator
        (ContinuousLinearMap.id ℝ (YL (.inl j))-(Pi (.inl j)).comp (Bi (.inl j)) :
          YL (.inl j) →L[ℝ] YL (.inl j))) ∧
      (∀ e : Bool,
        ∃ (ix : XE e ≃L[ℝ] XL (.inr e)) (iy : LE e ≃L[ℝ] YL (.inr e)),
          ∀ x : XE e, iy.symm (Pi (.inr e) (ix x)) =
            sigma e • x.val.2.1 + x.val.2.2 + shift e • x.val.1) ∧
      (∀ e : Bool, Ai (.inr e) = Bi (.inr e) ∧
        (Ai (.inr e)).comp (Pi (.inr e)) = ContinuousLinearMap.id ℝ (XL (.inr e)) ∧
        (Pi (.inr e)).comp (Bi (.inr e)) = ContinuousLinearMap.id ℝ (YL (.inr e))) := by
  classical
  have finalRawPacketL534 :=
    OriginalASDMeasuredPRO002ActualBodyLocalSlots.same_actual_body_partition_supplies_both_inner_strip_bounds_and_all_local_rows.{u,v}
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L534
  run_tac do
    let names : Array Lean.Name := #[`deltaAxis, `hDeltaAxis, `hDeltaAxis16, `hBody]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL534).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L534_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L534
  refine ⟨deltaAxis,hDeltaAxis,hDeltaAxis16,?_⟩
  intro K disk nu omega S hFrame hNuR hGeom G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu H XT YT Core jet nativeRead SX TY hSX hTY X _ _ _
    IX IY value sourceIndex targetFrame hInjective hValue hTargetFrame isR hRegular
    endRegion r hOpen hRegion hR hDisjoint a aHigher ha freeze hFreeze hBounds
    P0 Pref Kref hP0 hPref hKref hKCompact zEnd etaEnd EndK EndH EndT sigma shift
    hSpectral hFreezeFar
  have hNu : 0 < nu := by exact_mod_cast hNuR
  have finalRawPacketL552 :=
    hBody S hFrame hNu hGeom SX TY hSX hTY X IX IY value sourceIndex targetFrame
      hInjective hValue hTargetFrame isR hRegular endRegion r hOpen hRegion hR hDisjoint
      a aHigher ha freeze hFreeze hBounds P0 Pref Kref hP0 hPref hKref hKCompact
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L552
  run_tac do
    let names : Array Lean.Name := #[`deltaOrdinary, `hDeltaOrdinary, `hPartition]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL552).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L552_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L552
  refine ⟨deltaOrdinary,hDeltaOrdinary,?_⟩
  intro delta hDelta hAxisWindow hOrdinaryWindow L Uhat hCells
  have finalRawPacketL558 :=
    hPartition delta hDelta hAxisWindow hOrdinaryWindow L Uhat hCells
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L558
  run_tac do
    let names : Array Lean.Name := #[`q, `V, `chi, `hV, `hCover, `hChi, `hSquare, `hBodySupport, `hEndSupport, `hTail, `hOrb, `hKinds, `hEndStart, `hEndProfile, `B, `M, `MY, `Dcut, `Jsharp, `hB, `hBC, `hMValue, `hMZero, `hMCore, `hMYValue, `hMYNative, `hMapSum, `hYMapSum, `hSharp, `hLocal, `Cg, `hCg, `hStrip, `bPi, `bAi, `bBi, `bsIn, `bsOut, `btIn, `btOut, `breadL, `breadN, `bJh, `bDg, `hBodyRows, `hBodyLeft, `hBodyRight]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL558).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L558_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L558
  refine ⟨q,V,chi,hV,hCover,hChi,hSquare,hBodySupport,hEndSupport,hTail,hOrb,hKinds,hEndStart,hEndProfile,
    B,M,MY,Dcut,Jsharp,hB,hBC,hMValue,hMZero,hMCore,hMYValue,hMYNative,hMapSum,hYMapSum,
    hSharp,hLocal,Cg,hCg,hStrip,?_⟩
  intro LE
  have hEnd : S.EndWeightConditions isR :=
    (OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion).1
  have hCyl :=
    OriginalASDLinearizationToNativeFredholmPRO002LocalEnds.original_two_end_hessians_supply_their_exact_closed_cylinders
      S isR hEnd hNuR zEnd etaEnd hSpectral
  choose XE hXE PEnd REnd hPEnd hRPEnd hPREnd hEndBound hEndCompactX hEndCompactY using hCyl
  let eX (e : Bool) : ULift.{v} (XE e) ≃L[ℝ] XE e := ContinuousLinearEquiv.ulift
  let eY (e : Bool) : ULift.{v} (LE e) ≃L[ℝ] LE e := ContinuousLinearEquiv.ulift
  let ePi (e : Bool) := (eY e).symm.toContinuousLinearMap.comp
    ((PEnd e).comp (eX e).toContinuousLinearMap)
  let eInv (e : Bool) := (eX e).symm.toContinuousLinearMap.comp
    ((REnd e).comp (eY e).toContinuousLinearMap)
  have hShift (e : Bool) : shift e = sigma e * (if isR e then -S.delta e else 0) := by
    by_cases he : isR e <;> simp only [shift,he,ite_true,ite_false,mul_zero,mul_neg,neg_mul]
  have hEndData (e : Bool) :=
    Pro002V004.OriginalEndActualFrozenLocalSlot.same_actual_end_slot_keeps_the_original_frozen_operator_and_inverse
      S hFrame hGeom hNuR isR hRegular endRegion r hOpen hRegion hR
        SX TY hSX hTY X IX IY sourceIndex targetFrame hTargetFrame
        Pref value hPref hValue (fun e => ⟨Cg,hCg,hStrip e⟩)
        a aHigher ha freeze hFreeze hBounds P0 hP0 e (zEnd e)
        (LinearPMap.isSelfAdjoint_def.mpr (hSpectral e).1)
        (XE e) (hXE e) (PEnd e) (REnd e)
        (fun x => by
          have hx : (PEnd e) x = sigma e • x.val.2.1 + x.val.2.2 +
              shift e • x.val.1 := hPEnd e x
          simpa only [hShift e] using hx)
        (hRPEnd e) (hPREnd e) (chi (.inr e)) B
        (M (.inr e)) (MY (.inr e)) (Dcut (.inr e)) (Jsharp (.inr e))
        (hEndStart e) (hMValue (.inr e)) (hMZero (.inr e)) (hMCore (.inr e))
        (hMYValue (.inr e)) (hSharp (.inr e)).2.2 (hSharp (.inr e)).1
        (hSharp (.inr e)).2.1 (hChi (.inr e)).1
        (fun p hp => hFreezeFar e p (hEndStart e p hp).1 (hEndStart e p hp).2)
        (hMYNative (.inr e))
  choose esIn esOut etIn etOut ereadL ereadN eJh eDg hEndRows hEndLeft hEndRight hEndFormula
    using hEndData
  refine ⟨XE,hXE,?_⟩
  intro XL YL
  letI gXL : ∀ i, NormedAddCommGroup (XL i) := fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
  letI gYL : ∀ i, NormedAddCommGroup (YL i) := fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
  letI : ∀ i, TopologicalSpace (XL i) :=
    fun i => (gXL i).toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : ∀ i, TopologicalSpace (YL i) :=
    fun i => (gYL i).toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : ∀ i, IsTopologicalAddGroup (XL i) :=
    fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
  letI : ∀ i, IsTopologicalAddGroup (YL i) :=
    fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
  letI sXL : ∀ i, NormedSpace ℝ (XL i) := fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
  letI sYL : ∀ i, NormedSpace ℝ (YL i) := fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
  letI : ∀ i, Module ℝ (XL i) := fun i => (sXL i).toModule
  letI : ∀ i, Module ℝ (YL i) := fun i => (sYL i).toModule
  let Pi (i : Fin q ⊕ Bool) : XL i →L[ℝ] YL i := by
    cases i with
    | inl j => exact bPi j
    | inr e => exact ePi e
  let Ai (i : Fin q ⊕ Bool) : YL i →L[ℝ] XL i := by
    cases i with
    | inl j => exact bAi j
    | inr e => exact eInv e
  let Bi (i : Fin q ⊕ Bool) : YL i →L[ℝ] XL i := by
    cases i with
    | inl j => exact bBi j
    | inr e => exact eInv e
  let sIn (i : Fin q ⊕ Bool) : X →L[ℝ] XL i := by
    cases i with
    | inl j => exact bsIn j
    | inr e => exact esIn e
  let sOut (i : Fin q ⊕ Bool) : XL i →L[ℝ] X := by
    cases i with
    | inl j => exact bsOut j
    | inr e => exact esOut e
  let tIn (i : Fin q ⊕ Bool) : H →L[ℝ] YL i := by
    cases i with
    | inl j => exact btIn j
    | inr e => exact etIn e
  let tOut (i : Fin q ⊕ Bool) : YL i →L[ℝ] H := by
    cases i with
    | inl j => exact btOut j
    | inr e => exact etOut e
  let readL (i : Fin q ⊕ Bool) : XL i →L[ℝ] H := by
    cases i with
    | inl j => exact breadL j
    | inr e => exact ereadL e
  let readN (i : Fin q ⊕ Bool) : YL i →L[ℝ] H := by
    cases i with
    | inl j => exact breadN j
    | inr e => exact ereadN e
  let Jh (i : Fin q ⊕ Bool) : XL i →L[ℝ] H := by
    cases i with
    | inl j => exact bJh j
    | inr e => exact eJh e
  let Dg (i : Fin q ⊕ Bool) : H →L[ℝ] YL i := by
    cases i with
    | inl j => exact bDg j
    | inr e => exact eDg e
  refine ⟨Pi,Ai,Bi,sIn,sOut,tIn,tOut,readL,readN,Jh,Dg,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl j => exact hBodyRows j
    | inr e => exact hEndRows e
  · intro j
    exact ⟨hBodyLeft j,hBodyRight j⟩
  · intro e
    refine ⟨(eX e).symm,(eY e).symm,?_⟩
    intro x
    change (eY e) ((eY e).symm ((PEnd e) ((eX e) ((eX e).symm x)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hPEnd e x
  · intro e
    exact ⟨rfl,hEndLeft e,hEndRight e⟩

#print axioms same_original_body_and_two_ends_supply_one_actual_global_atlas
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGlobalAtlas
end
end V004FinalProofUnit2

/- Preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGlobalPhysicalLow -/
section V004FinalProofUnit3
noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002LowAlgebraicAssembly
open OriginalASDMeasuredPRO002GivenEndNonempty
open OriginalASDMeasuredPRO002NativeHigherPatchAssembly
open scoped Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGlobalPhysicalLow
universe u v

/-- The original measured regular source supplies every physical witness
on one retained partition, including the genuine lift through the given iX.
No analytic estimate or regularity premise is added to the V004 contract. -/
theorem same_original_regular_source_supplies_its_complete_physical_low_data :
    PhysicalLowOnMeasuredFrame.{u,v} := by
  classical
  have hSource := @OriginalASDMeasuredPRO002SourceAndHigherDataAtOne.measured_source_keeps_the_same_operators_with_the_separated_end_freeze.{u,v}
  intro K disk ν omega S hFrame A hGeom hFlat isR hR hWeights
    hν zEnd ηEnd EndK EndH EndT σEnd shiftEnd hEnd P
    μ g E D J φ m XT YT lowX lowY a ha aHigher haHigher X Xm Ym
    iNGX iIPX iCX iNGXm iIPXm iCXm iNGYm iIPYm iCYm F N H Y J0 J2
    D0 Kbody Kinput move b Zlin Hzm HΩm hKbody hKinput hcBody hcInput ifin
    wmin wmax moveBound matrixBound hwmin hwmax hwminBound hwmaxBound hBoundPos hSummable
    hMoveMeas hBMeas hMap hMoveBody signedR tailNorm hsignedR hTailLim hTailEstimate hphi
    endRegion r hOpen hSignedR hDisjoint hEndRegion hRValue
    SX₁ TY₁ SXm TYm IX IY IXm IYm value sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm
    hValueInjective hValue hTarget body restrictX₁ restrictY₁ hHigherSteps hHigherMem hHigherComp
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let nextGoal ← goal.withContext do
      let h ← Lean.Meta.getLocalDeclFromUserName `hSource
      let mut args : Array Lean.Expr := #[]
      for decl in (← Lean.getLCtx) do
        if h.index < decl.index && !(decl.isLet (allowNondep := true)) then
          args := args.push decl.toExpr
      Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType h.toExpr) fun xs _ => do
        unless xs.size == args.size do
          Lean.throwError "Low/Higher telescope count differs: {xs.size} versus {args.size}"
      let val := Lean.mkAppN h.toExpr args
      let (_, nextGoal) ← goal.note `hData val
      pure nextGoal
    Lean.Elab.Tactic.replaceMainGoal [nextGoal]
  run_tac do
    let names : Array Lean.Name := #[`T, `freeze, `hTOne, `hT, `hSmooth, `hBounds, `hOff, `hNear, `hFar, `P₀, `Pa, `Pam, `hP₀, `hPa, `hPam, `core, `corem, `hcore, `hcorem, `hCoreIff, `hCoremIff, `Dfreeze, `Omega, `hDiff, `hOmega, `hSum, `hQDiff, `hCCompact, `Tmh, `hTmh, `iX, `iY, `hiXValue, `hiYValue, `hiX, `hiY, `hc, `hd]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"pro002_tail_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if ty.isAppOfArity ``Exists 2 then
          let a := ty.getAppArgs[0]!
          let p := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, p, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp p (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, p, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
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
          unless name == `hd do
            Lean.throwError "Unexpected original output shape at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]

  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  have hNu : 0 < ν := by exact_mod_cast hν
  have hm4 : 4 ≤ m := hGeom.order_admissible
  have hm : 1 ≤ m := by omega
  let Q : X →L[ℝ] Y := Pa + Zlin.comp value + ∑' j : ℕ, Omega j
  let C : X →L[ℝ] Y := Dfreeze + Zlin.comp value + ∑' j : ℕ, Omega j
  let Qm : Xm →L[ℝ] Ym := Pam + Tmh
  have finalRawPacketL784 :=
    OriginalASDMeasuredPRO002GivenFrozenReferenceComparison.same_given_original_frozen_pair_has_its_actual_compact_reference
      S hNu hGeom isR hWeights endRegion hOpen hEndRegion
        SX₁ TY₁ hSX₁ hTY₁ X IX IY targetFrame hTarget
        a aHigher haHigher freeze hSmooth hBounds P₀ Pa hP₀ hPa
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L784
  run_tac do
    let names : Array Lean.Name := #[`_hFreezeCompact, `Pref, `Kref, `hPref, `hKref, `hKrefCompact, `_hP0Reference]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL784).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L784_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L784
  have hFreezeFar (e : Bool) (p : P) (hp : p ∈ endRegion e)
      (ht : (2 : ℝ) ≤ r e p) : freeze p = 0 := by
    apply hFar e p hp
    simpa only [hTOne,one_add_one_eq_two] using ht

  have finalRawPacketL794 :=
    OriginalASDMeasuredPRO002ActualGlobalAtlas.same_original_body_and_two_ends_supply_one_actual_global_atlas.{u,v}
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L794
  run_tac do
    let names : Array Lean.Name := #[`deltaAxisLow, `hDeltaAxisLow, `_hDeltaAxisLow16, `hGlobalAtlas]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL794).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L794_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L794
  have finalRawPacketL796 :=
    hGlobalAtlas S hFrame hν hGeom SX₁ TY₁ hSX₁ hTY₁ X IX IY value
      sourceIndex targetFrame hValueInjective hValue hTarget isR hWeights
      endRegion r hOpen hEndRegion hRValue hDisjoint
      a aHigher haHigher freeze hSmooth hBounds P₀ Pref Kref hP₀ hPref
      hKref hKrefCompact zEnd ηEnd hEnd hFreezeFar
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L796
  run_tac do
    let names : Array Lean.Name := #[`deltaOrdLow, `hDeltaOrdLow, `hAtlas]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL796).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L796_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L796
  have finalRawPacketL802 :=
    OriginalASDMeasuredPRO002ActualBodyHigherFamily.same_retained_body_family_lifts_its_given_original_native_solution_one_order.{u}
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L802
  run_tac do
    let names : Array Lean.Name := #[`deltaAxisHigh, `hDeltaAxisHigh, `_hDeltaAxisHigh16, `hBodyFamily]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL802).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L802_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L802
  have finalRawPacketL804 :=
    hBodyFamily S hFrame hNu hGeom isR hWeights endRegion r hOpen hEndRegion hRValue
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L804
  run_tac do
    let names : Array Lean.Name := #[`deltaOrdHigh, `hDeltaOrdHigh, `_hDeltaOrdHigh16, `hBodyGain]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL804).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L804_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L804
  let delta := min deltaAxisLow (min deltaAxisHigh (min deltaOrdLow deltaOrdHigh))
  have hDelta : 0 < delta :=
    lt_min_iff.mpr ⟨hDeltaAxisLow,lt_min_iff.mpr
      ⟨hDeltaAxisHigh,lt_min_iff.mpr ⟨hDeltaOrdLow,hDeltaOrdHigh⟩⟩⟩
  have hDeltaLowAxis : delta ≤ deltaAxisLow := min_le_left _ _
  have hDeltaHighAxis : delta ≤ deltaAxisHigh :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hDeltaLowOrd : delta ≤ deltaOrdLow :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hDeltaHighOrd : delta ≤ deltaOrdHigh :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCellsExist (anchor : P) :=
    OriginalASDMeasuredPRO002ActualOrdinaryRetainedBallCells.same_original_ordinary_point_supplies_its_retained_inverse_small_ball
      S hGeom anchor delta hDelta
  choose L hCenter hGramZero radius hRadius hCellOpen hCellZero hCellCompact
    hCellChart hCellBox hCellSmooth hCellTarget hCellMetric using hCellsExist
  let Uhat := fun anchor : P => Metric.ball (0 : Model 4) (radius anchor)
  have finalRawPacketL823 :=
    hAtlas delta hDelta hDeltaLowAxis hDeltaLowOrd L Uhat (by
      intro anchor
      refine ⟨hCellOpen anchor,hCellZero anchor,hCellCompact anchor,
        hCellChart anchor,hCellBox anchor,hCellTarget anchor,?_⟩
      intro z hz
      have h := hCellMetric anchor z (Metric.closure_ball_subset_closedBall hz)
      exact ⟨h.1,h.2.1,(fun i j => (h.2.2.1 i j).le),h.2.2.2⟩)
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L823
  run_tac do
    let names : Array Lean.Name := #[`q, `V, `chi, `hV, `hCover, `hChi, `hSquare, `hBodySupport, `hEndSupport, `hTail, `hOrb, `hKinds, `hEndStart, `hEndProfile, `B, `M, `MY, `Dcut, `Jsharp, `hB, `hBC, `hMValue, `hMZero, `hMCore, `hMYValue, `hMYNative, `hMapSum, `hYMapSum, `hSharp, `hLocal, `Cg, `hCg, `hStrip, `XE, `hXE, `Pi, `Ai, `Bi, `sIn, `sOut, `tIn, `tOut, `readL, `readN, `Jh, `Dg, `hRows, `hBodyDefect, `hEndFormula, `hEndInverse]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL823).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L823_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L823
  let I := Fin q ⊕ Bool
  let LE := fun e => KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2 (EndH e)
  let XL : I → Type v :=
    Sum.elim (fun _ => ULift.{v} actualRieszFirstBodyGraph) (fun e => ULift.{v} (XE e))
  let YL : I → Type v :=
    Sum.elim (fun _ => ULift.{v} PeriodicBodyL2) (fun e => ULift.{v} (LE e))
  let gxl : ∀ i, NormedAddCommGroup (XL i) := fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
  let gyl : ∀ i, NormedAddCommGroup (YL i) := fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
  letI : ∀ i, NormedAddCommGroup (XL i) := gxl
  letI : ∀ i, NormedAddCommGroup (YL i) := gyl
  let sxl : ∀ i, NormedSpace ℝ (XL i) := fun i => by cases i <;> dsimp only [XL, Sum.elim] <;> infer_instance
  let syl : ∀ i, NormedSpace ℝ (YL i) := fun i => by cases i <;> dsimp only [YL, Sum.elim] <;> infer_instance
  letI : ∀ i, NormedSpace ℝ (XL i) := sxl
  letI : ∀ i, NormedSpace ℝ (YL i) := syl
  have finalRawPacketL850 :=
    OriginalASDLinearizationToNativeFredholmPRO002ActualMeasures.same_original_atlas_has_its_literal_pullback_measures
      S q V endRegion (fun j => (hV j).1) hOpen
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L850
  run_tac do
    let names : Array Lean.Name := #[`nuLoc, `hNuLoc, `hMeasurePreserving]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL850).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L850_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L850

  have finalRawPacketL854 :=
    OriginalASDRegularSourcePRO002RealizationHigherWeightCore.same_regular_weight_acts_on_every_original_completed_source
      S hGeom isR hWeights endRegion hOpen hEndRegion
        TY₁ hTY₁ IY targetFrame hTarget m SXm hSXm
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L854
  run_tac do
    let names : Array Lean.Name := #[`Mweight, `_hWeightCore, `hWeightZero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL854).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L854_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L854
  have finalRawPacketL858 :=
    OriginalASDRegularSourcePRO002RealizationScalarCoreExtension.same_completed_weight_map_returns_the_same_unweighted_physical_tensor
      S m SXm hSXm φ Mweight hWeightZero aHigher a haHigher
  -- BEGIN SAME_PACKET_CANDIDATE FINAL_L858
  run_tac do
    let names : Array Lean.Name := #[`aNative, `haNative]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL858).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L858_{i}"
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
  -- END SAME_PACKET_CANDIDATE FINAL_L858
  have hNonempty : Nonempty P :=
    (same_given_actual_end_charts_supply_points_in_the_original_complement
      S hGeom endRegion r hOpen hEndRegion hRValue).1
  let q0 : P := Classical.choice hNonempty
  let Native := fun p k => ASDDomains.Sobolev E J S.atlas g μ
    S.reference.val.val D p k
  let NativePa := IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)
  let NativePref := IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)
  have hLift : ∀ (x : X) (f : Ym),Q x = iY f → ∃ u : Xm,iX u = x := by
    apply Pro002V004.OriginalActualNativeStepsLiftTheGivenSolution.same_actual_native_steps_lift_the_given_Q_solution
      S hGeom m hm X Xm Ym SX₁ TY₁ SXm TYm IX IY IXm IYm hSX₁ hSXm hTYm
      value Pa Zlin Omega (fun j x => body j (value x)) hOmega hSum hHigherSteps
      iX iY hiXValue hiYValue
    intro k hk hkm old x hRestriction f0 f2 hForcing
    have hNativeForcing : (NativePa (IX x) : YT 1) = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := by
      change (IY (Pa (IX.symm (IX x))) : YT 1) = _
      simpa only [IX.symm_apply_apply] using hForcing
    have finalRawPacketL880 :=
      hBodyGain delta hDelta hDeltaHighAxis hDeltaHighOrd L radius (by
        intro anchor
        refine ⟨hRadius anchor,hCellCompact anchor,hCellChart anchor,hCellBox anchor,?_⟩
        intro z hz
        have h := hCellMetric anchor z (Metric.closure_ball_subset_closedBall hz)
        exact ⟨h.1,(fun i j => (h.2.2.1 i j).le),h.2.2.2⟩)
        q chi (fun i => (hChi i).1) hKinds m k hm4 hk hkm
        aNative a haNative SX₁ TY₁ NativePa hPa old (IX x) hRestriction.symm
        f0 f2 hNativeForcing
    -- BEGIN SAME_PACKET_CANDIDATE FINAL_L880
    run_tac do
      let names : Array Lean.Name := #[`bodyHigh, `hBodyHigh]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL880).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L880_{i}"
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
    -- END SAME_PACKET_CANDIDATE FINAL_L880
    have finalRawPacketL890 :=
      OriginalASDMeasuredPRO002ActualHigherReferenceForcing.same_actual_higher_Pa_forcing_supplies_original_higher_reference_forcing
        S hGeom q0 isR hWeights endRegion hOpen hEndRegion SX₁ TY₁ hTY₁
          IY targetFrame hTarget m k hm4 hk hkm aNative a haNative
          NativePa NativePref hPa hPref old (IX x) hRestriction.symm
          f0 f2 hNativeForcing
    -- BEGIN SAME_PACKET_CANDIDATE FINAL_L890
    run_tac do
      let names : Array Lean.Name := #[`g0, `g2, `hReferenceForcing]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL890).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L890_{i}"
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
    -- END SAME_PACKET_CANDIDATE FINAL_L890
    have finalRawPacketL896 :=
      Pro002V004.OriginalEndHigherNativeGain.same_original_reference_equation_lifts_both_actual_end_cutoffs_one_order
        S hFrame hGeom hNu isR hWeights endRegion r hOpen hEndRegion hRValue
          (fun e => chi (.inr e)) hEndSupport hEndProfile
          SX₁ TY₁ hSX₁ hTY₁ NativePref hPref k hk old (IX x) hRestriction.symm
          g0 g2 hReferenceForcing
    -- BEGIN SAME_PACKET_CANDIDATE FINAL_L896
    run_tac do
      let names : Array Lean.Name := #[`endHigh, `hEndHigh]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `finalRawPacketL896).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"final_raw_tail_FINAL_L896_{i}"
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
    -- END SAME_PACKET_CANDIDATE FINAL_L896
    let patch : I → Native 1 (k+1) := Sum.elim bodyHigh endHigh
    have hPatch (i : I) :
        (fun p => (patch i : ASDDomains.JetSpace μ 1 (k+1)) 0 p) =ᵐ[μ]
          fun p => ((chi i p : ℝ) ^ (2 : ℕ)) • (old : ASDDomains.JetSpace μ 1 k) 0 p := by
      cases i with
      | inl j => exact hBodyHigh j
      | inr e => exact hEndHigh e
    have finalRawPacketL909 :=
      same_native_square_patches_sum_in_the_original_source
        S (k+1) k old chi hSquare patch hPatch
    -- BEGIN SAME_PACKET_CANDIDATE FINAL_L909
    let high : Native 1 (k+1) := finalRawPacketL909.choose
    have _hExactSum : (high : ASDDomains.JetSpace μ 1 (k+1)) =
        ∑ i : I, (patch i : ASDDomains.JetSpace μ 1 (k+1)) := finalRawPacketL909.choose_spec.1
    have hHigh : (high : ASDDomains.JetSpace μ 1 (k+1)) 0 =
        (old : ASDDomains.JetSpace μ 1 k) 0 := finalRawPacketL909.choose_spec.2
    -- END SAME_PACKET_CANDIDATE FINAL_L909
    exact ⟨high,hHigh⟩

  have hFarChi (e : Bool) (p : P) (hp : p ∈ endRegion e)
      (ht : T+2 ≤ r e p) :
      chi (.inr e) p = 1 ∧ ∀ i : I,i ≠ .inr e → chi i p = 0 := by
    apply hTail e p hp
    linarith [hTOne]
  refine ⟨T,freeze,hT,hSmooth,hBounds,hOff,hNear,hFar,
    P₀,Pa,Pam,hP₀,hPa,hPam,core,corem,hcore,hcorem,hCoreIff,hCoremIff,
    Dfreeze,Omega,hDiff,hOmega,hSum,hQDiff,hCCompact,Tmh,hTmh,
    q,V,chi,hV,hCover,hChi,hSquare,hBodySupport,hEndSupport,hFarChi,
    nuLoc,hNuLoc,hMeasurePreserving,XL,YL,gxl,gyl,sxl,syl,
    (fun _ => Set.univ),Pi,sIn,sOut,tIn,tOut,Ai,Bi,readL,readN,
    (fun _ => B),Jsharp,Jh,Dg,Dcut,(fun _ => dense_univ),
    (fun _ => ⟨hB,hBC⟩),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hBodyDefect,?_,hEndInverse,iX,iY,hiXValue,hiYValue,hiX,hiY,hd,hc,hLift⟩
  · exact fun i => (hRows i).1
  · exact fun i => (hRows i).2.1
  · exact fun i => (hRows i).2.2.1
  · exact fun i => (hRows i).2.2.2.1
  · exact fun i => (hRows i).2.2.2.2.1
  · exact fun i => (hRows i).2.2.2.2.2.1
  · exact fun i x _ => (hRows i).2.2.2.2.2.2.1 x
  · exact fun i => (hRows i).2.2.2.2.2.2.2.1
  · exact fun i x _ => (hRows i).2.2.2.2.2.2.2.2.1 x
  · exact fun i x _ => (hRows i).2.2.2.2.2.2.2.2.2.1 x
  · exact fun i => ⟨(hRows i).2.2.2.2.2.2.2.2.2.2.1,
      (hRows i).2.2.2.2.2.2.2.2.2.2.2⟩
  · exact fun e => ⟨XE e,hXE e,hEndFormula e⟩

#print axioms same_original_regular_source_supplies_its_complete_physical_low_data
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGlobalPhysicalLow
end
end V004FinalProofUnit3

/- Preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm -/
section V004FinalProofUnit4
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm

universe u v

theorem regular_source_asd_weak_graph_and_actual_atlas_supply_the_same_global_fredholm_witness :
    OriginalASDMeasuredSourceRegularCaller.LowOnMeasuredFrame.{u,v} :=
  OriginalASDMeasuredPRO002LowAlgebraicAssembly.same_physical_local_data_supplies_the_full_low_postconditions
    OriginalASDMeasuredPRO002ActualGlobalPhysicalLow.same_original_regular_source_supplies_its_complete_physical_low_data.{u,v}

theorem regular_source_asd_weak_graph_supplies_the_same_higher_range_and_fredholm_index :
    OriginalASDMeasuredSourceRegularCaller.HighOnMeasuredFrame.{u,v} :=
  OriginalASDMeasuredPRO002HigherConsumer.measured_full_contract_with_same_agy21_consumer
    regular_source_asd_weak_graph_and_actual_atlas_supply_the_same_global_fredholm_witness.{u,v}

#print axioms regular_source_asd_weak_graph_and_actual_atlas_supply_the_same_global_fredholm_witness
#print axioms regular_source_asd_weak_graph_supplies_the_same_higher_range_and_fredholm_index

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm
end V004FinalProofUnit4


namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm
namespace FocusedExpected_PRO002V004
universe u v
theorem check_0 :
KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller.LowOnMeasuredFrame.{u,v}
 := @KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_and_actual_atlas_supply_the_same_global_fredholm_witness
end FocusedExpected_PRO002V004
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm
namespace FocusedExpected_PRO002V004
universe u v
theorem check_1 :
KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller.HighOnMeasuredFrame.{u,v}
 := @KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_supplies_the_same_higher_range_and_fredholm_index
end FocusedExpected_PRO002V004
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm

run_elab do
  let env ← Lean.getEnv
  let infos : Array Lean.ConstantInfo := env.toKernelEnv.constants.foldStage2
    (fun acc _ info => acc.push info) #[]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Lean.Json := #[]
  let mut newAxioms : Array String := #[]
  let mut sorries : Array String := #[]
  let mut badDeps : Array String := #[]
  for ci in infos do
    let deps ← Lean.collectAxioms ci.name
    let hasSorry := ci.type.hasSorry ||
      (ci.value? (allowOpaque := true)).any (fun value => value.hasSorry)
    if ci.isAxiom then newAxioms := newAxioms.push ci.name.toString
    if hasSorry || deps.contains ``sorryAx then sorries := sorries.push ci.name.toString
    if deps.any (fun dep => !allowed.contains dep) then badDeps := badDeps.push ci.name.toString
    rows := rows.push <| Lean.Json.mkObj [
      ("name", Lean.toJson ci.name.toString), ("new_axiom", Lean.toJson ci.isAxiom),
      ("has_sorry", Lean.toJson hasSorry),
      ("universe_params", Lean.toJson (ci.levelParams.map Lean.Name.toString)),
      ("axioms", Lean.toJson (deps.toList.map Lean.Name.toString))]
  let pairs : Array (Lean.Name × Lean.Name) := #[(``KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_and_actual_atlas_supply_the_same_global_fredholm_witness, ``KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.FocusedExpected_PRO002V004.check_0), (``KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_supplies_the_same_higher_range_and_fredholm_index, ``KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.FocusedExpected_PRO002V004.check_1)]
  let mut checks : Array Lean.Json := #[]
  for (actual, expected) in pairs do
    unless infos.any (fun ci => ci.name == actual) do
      throwError "focused public declaration is not in current kernel module: {actual}"
    unless infos.any (fun ci => ci.name == expected) do
      throwError "focused expected-type application was not kernel checked: {expected}"
    checks := checks.push <| Lean.Json.mkObj [
      ("declaration", Lean.toJson actual.toString),
      ("kernel_application_declaration", Lean.toJson expected.toString)]
  let result := Lean.Json.mkObj [
    ("method", Lean.toJson ("kernel_environment_declaration_audit" : String)),
    ("declarations", Lean.Json.arr rows), ("expected_checks", Lean.Json.arr checks),
    ("new_axiom_declarations", Lean.toJson newAxioms), ("sorry_declarations", Lean.toJson sorries),
    ("bad_axiom_declarations", Lean.toJson badDeps)]
  liftM <| IO.FS.writeFile ".lake/build/log_f4e22d5c5439_declaration_audit.json" result.compress
  if !newAxioms.isEmpty || !sorries.isEmpty || !badDeps.isEmpty then
    throwError "focused declaration audit rejected current-module declarations"
  Lean.logInfo m!"Focused audit: {infos.size} current-module declarations, {checks.size} expected-type applications"
#print axioms KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_and_actual_atlas_supply_the_same_global_fredholm_witness
#print axioms KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_supplies_the_same_higher_range_and_fredholm_index
