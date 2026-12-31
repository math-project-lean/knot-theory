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
import Pro002V004.EndHigherSplit20261204V001.Part07

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit8

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open OriginalASDMeasuredPRO002AllRankCompletedTimeTransport
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open OriginalASDLinearizationToNativeFredholm
open Pro002V004.OriginalEndNativeReferenceTimeRows
open Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndNativeReferenceTimeRowsWithoutTargetFrame
universe u

/-- Actual completed time pullbacks preserve the local original reference
relation. The reference row is read directly from the given realization,
so no coordinate target isomorphism or target-frame choice is required. -/
theorem same_actual_time_native_carriers_satisfy_the_original_local_reference_equation_without_target_frame
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e q,q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (K := K) (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz=q) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT)=ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (side : Bool) (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
      f.source=endRegion side → MapsTo f (endRegion side) (endRegion side) →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q∈f.source,∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w=S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G side z hz)=
          ASDGeometry.endPoint G side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
    ∀ (U : Set P),IsOpen U → U ⊆ endRegion side →
    ∀ (k : ℕ) (hk : 1 ≤ k) (old pulled : Native 1 k) (x pulledX : SX),
      x.val=actualOriginalJetRestriction S 1 1 k hk old.val →
      pulledX.val=actualOriginalJetRestriction S 1 1 k hk pulled.val →
    ∀ (f0 pulled0 : Native 0 k) (f2 pulled2 : Native 2 k),
      (Pref x).val=WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      ((fun q => pulled.val 0 q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f 1 q (old.val 0 (f q))) →
      ((fun q => pulled0.val 0 q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f 0 q (f0.val 0 (f q))) →
      ((fun q => pulled2.val 0 q) =ᵐ[S.measure.restrict U]
        fun q => sameActualNativePointTimeRead S side f 2 q (f2.val 0 (f q))) →
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (Pref pulledX : YT)).1 0 q,(WithLp.ofLp (Pref pulledX : YT)).2 0 q))
          =ᵐ[S.measure.restrict U] fun q => WithLp.toLp 2 (pulled0.val 0 q,pulled2.val 0 q) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro XT YT Native isR hRegular endRegion hOpen hRegion SX TY hTY Pref hPref side shift hShift f hSource hMap hf hfinv hMetric hTime
    U hU hURegion k hk old pulled x pulledX hLow hLowPull f0 pulled0 f2 pulled2
    hForcing hZero hZero0 hZero2
  let d : ∀ q : P,TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => (S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q
  let row := fun q : P => fun (v0 : NativeCoordinate 1) (v1 : NativeCoordinate 2) =>
    nativeFirstRows (preferredOrientationSign G q) v1+
      actualOriginalCutoffRows (preferredOrientationSign G q)
        (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) v0
  let rowMap := fun q : P => sameNativeTargetPairTimeRead
    (sameActualNativePointTimeRead S side f 0 q) (sameActualNativePointTimeRead S side f 2 q)
  let targetZero := fun (y : TY) (q : P) => WithLp.toLp 2
    ((WithLp.ofLp (y : YT)).1 0 q,(WithLp.ofLp (y : YT)).2 0 q)
  have hTwo (z : SX) : targetZero (Pref z) =ᵐ[S.measure]
      fun q => row q (z.val (0 : Fin 2) q) (z.val (1 : Fin 2) q) := by
    exact same_original_reference_realization_has_its_actual_native_two_term_rows
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hTY Pref hPref z
  let j1 : Fin (k+1) := ⟨1,by omega⟩
  have hX0 (q : P) : x.val (0 : Fin 2) q=old.val 0 q :=
    congrArg (fun z : XT => z (0 : Fin 2) q) hLow
  have hX1 (q : P) : x.val (1 : Fin 2) q=old.val j1 q :=
    congrArg (fun z : XT => z (1 : Fin 2) q) hLow
  have hPullX0 (q : P) : pulledX.val (0 : Fin 2) q=pulled.val 0 q :=
    congrArg (fun z : XT => z (0 : Fin 2) q) hLowPull
  have hPullX1 (q : P) : pulledX.val (1 : Fin 2) q=pulled.val j1 q :=
    congrArg (fun z : XT => z (1 : Fin 2) q) hLowPull
  have hOriginal : (fun q => row q (old.val 0 q) (old.val j1 q)) =ᵐ[S.measure]
      fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q) := by
    filter_upwards [hTwo x] with q hq
    have hEq : targetZero (Pref x) q=WithLp.toLp 2 (f0.val 0 q,f2.val 0 q) :=
      congrArg (fun y : YT => WithLp.toLp 2
        ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) hForcing
    exact ((congrArg₂ (row q) (hX0 q) (hX1 q)).symm.trans hq.symm).trans hEq
  have hPullRow : targetZero (Pref pulledX) =ᵐ[S.measure]
      fun q => row q (pulled.val 0 q) (pulled.val j1 q) := by
    filter_upwards [hTwo pulledX] with q hq
    exact hq.trans (congrArg₂ (row q) (hPullX0 q) (hPullX1 q))
  have hJets := (same_actual_time_map_transports_every_original_completed_native_tensor_slot
    S hGeom side (endRegion side) (hOpen side) (hRegion side) shift hShift f
      hSource hMap hf hfinv hMetric hTime 1 k U hU hURegion pulled old hZero).1
  have hFirst : (fun q => pulled.val j1 q) =ᵐ[S.measure.restrict U]
      fun q => sameActualNativePointTimeRead S side f 2 q (old.val j1 (f q)) := hJets j1
  have hUSource : U ⊆ f.source := by simpa only [hSource] using hURegion
  have endHigherPacketP08L180 := same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
    S hGeom f hf hMetric U hU hUSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hg, `hgf]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP08L180).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P08L180_{i}"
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
  have hOriginalPull := hg.quasiMeasurePreserving.ae (ae_restrict_of_ae hOriginal)
  have hSmoothAt (q : P) (hq : q∈U) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q :=
    (hf q (hUSource hq)).contMDiffAt (f.open_source.mem_nhds (hUSource hq))
  have hLiteral (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
        Set.range (Completion.surfaceMap disk))
      (hzu : ASDGeometry.endPoint G side z hz ∈ U) :=
    hTime z ((original_actual_end_region_membership_reads_exact_time
      G side (endRegion side) (hRegion side) z hz).mp (hURegion hzu)) hz
  have hPointRow (q : P) (hq : q∈U) (v0 : NativeCoordinate 1) (v1 : NativeCoordinate 2) :
      row q (sameActualNativePointTimeRead S side f 1 q v0)
        (sameActualNativePointTimeRead S side f 2 q v1)=rowMap q (row (f q) v0 v1) := by
    obtain ⟨z,hz,ht,hzq⟩ := (hRegion side q).mp (hURegion hq)
    have hzU : ASDGeometry.endPoint G side z hz ∈ U := hzq.symm ▸ hq
    have hPoint := hTime z ht hz
    have hCov := same_actual_end_time_map_transports_the_complete_original_reference_point_row
      S hGeom hNu isR hRegular side shift hShift f U hU hSmoothAt hLiteral
        z ht hz hzU (1 : Circle) v0 v1
    have hCov' :
        row (ASDGeometry.endPoint G side z hz)
          (sameActualNativePointTimeRead S side f 1 (ASDGeometry.endPoint G side z hz) v0)
          (sameActualNativePointTimeRead S side f 2 (ASDGeometry.endPoint G side z hz) v1)=
        rowMap (ASDGeometry.endPoint G side z hz)
          (row (f (ASDGeometry.endPoint G side z hz)) v0 v1) := by
      simpa only [hPoint] using hCov
    simpa only [hzq] using hCov'
  filter_upwards [ae_restrict_of_ae hPullRow,hOriginalPull,hgf,hZero,hFirst,hZero0,hZero2,
    ae_restrict_mem hU.measurableSet] with q hRowq hOriginalq hgfq hZeroq hFirstq hZero0q hZero2q hqU
  have hOriginalq' : row (f q) (old.val 0 (f q)) (old.val j1 (f q))=
      WithLp.toLp 2 (f0.val 0 (f q),f2.val 0 (f q)) := by
    simpa only [hgfq] using hOriginalq
  calc
    targetZero (Pref pulledX) q=row q (pulled.val 0 q) (pulled.val j1 q) := hRowq
    _=row q (sameActualNativePointTimeRead S side f 1 q (old.val 0 (f q)))
        (sameActualNativePointTimeRead S side f 2 q (old.val j1 (f q))) :=
      congrArg₂ (row q) hZeroq hFirstq
    _=rowMap q (row (f q) (old.val 0 (f q)) (old.val j1 (f q))) :=
      hPointRow q hqU _ _
    _=rowMap q (WithLp.toLp 2 (f0.val 0 (f q),f2.val 0 (f q))) :=
      congrArg (rowMap q) hOriginalq'
    _=WithLp.toLp 2 (pulled0.val 0 q,pulled2.val 0 q) :=
      congrArg (fun z : NativeCoordinate 0 × NativeCoordinate 2 => WithLp.toLp 2 z)
        (Prod.ext hZero0q.symm hZero2q.symm)


#print axioms same_actual_time_native_carriers_satisfy_the_original_local_reference_equation_without_target_frame

end Pro002V004.OriginalEndNativeReferenceTimeRowsWithoutTargetFrame
end
end EndHigherProofUnit8
