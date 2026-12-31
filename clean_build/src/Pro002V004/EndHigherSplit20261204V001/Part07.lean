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
import Pro002V004.EndHigherSplit20261204V001.Part06

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit7

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open OriginalASDMeasuredPRO002AllRankCompletedTimeTransport
open OriginalASDMeasuredPRO002AllRankSupportedTimeNorm
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Pro002V004.OriginalEndNativePullbackComparison
universe u

/-- A genuine native cutoff pullback preserves the full native norm of a
field supported in the translated plateau.  The cutoff disappears because
it is one on the original support window, and the remaining zero identity
then forces every completed native jet to be the actual time pullback. -/
theorem same_native_plateau_pullback_preserves_every_supported_native_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (side : Bool) (region : Set P),IsOpen region →
      (∀ q,q ∈ region ↔ ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz=q) →
    ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
      f.source=region → MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source,∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz)=ASDGeometry.endPoint S.completion side
          (originalCylinderTimeShift shift hShift z)
          (original_actual_end_time_shift_preserves_complement S.completion side z hz shift hShift)) →
    ∀ (p k : ℕ) (U V : Set P),IsOpen U → U ⊆ region → V ⊆ U →
    ∀ rho : P → ℝ,(∀ q ∈ V,rho q=1) →
    ∀ (pulled original : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      ((fun q => pulled.val 0 q) =ᵐ[S.measure] fun q => ((rho q : ℝ) ^ (2 : ℕ)) •
        sameActualNativePointTimeRead S side f p q (original.val 0 (f q))) →
      (∀ j : Fin (k+1),∀ᵐ q ∂S.measure,q ∉ U → pulled.val j q=0) →
      (∀ j : Fin (k+1),∀ᵐ q ∂S.measure,q ∉ f '' V → original.val j q=0) →
      ‖pulled.val‖=‖original.val‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro side region hOpen hRegion shift hShift f hSource hMap hf hfinv hMetric hTime
    p k U V hU hURegion hVU rho hRhoOne pulled original hZero hPulledSupport hOriginalSupport
  have hUSource : U ⊆ f.source := by simpa only [hSource] using hURegion
  have endHigherPacketP07L108 :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric U hU hUSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hMeasure, `hG]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP07L108).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P07L108_{i}"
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
  have hLocal : (fun q => pulled.val 0 q) =ᵐ[S.measure.restrict U]
      fun q => sameActualNativePointTimeRead S side f p q (original.val 0 (f q)) := by
    filter_upwards [ae_restrict_of_ae hZero,
      hMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae (hOriginalSupport 0)),
      hG,ae_restrict_mem hU.measurableSet] with q hq hOut hg hqU
    rw [hg] at hOut
    rw [hq]
    by_cases hqV : q ∈ V
    · rw [hRhoOne q hqV,one_pow,one_smul]
    · have hNotImage : f q ∉ f '' V := by
        rintro ⟨z,hz,hzq⟩
        have hzSource := hUSource (hVU hz)
        have hqSource := hUSource hqU
        have hSame : z=q := by
          calc
            z=f.symm (f z) := (f.left_inv hzSource).symm
            _=f.symm (f q) := congrArg f.symm hzq
            _=q := f.left_inv hqSource
        exact hqV (hSame ▸ hz)
      rw [hOut hNotImage,map_zero,smul_zero]
  have endHigherAndPacketP07L169 :=
    same_actual_time_map_transports_every_original_completed_native_tensor_slot
      S hGeom side region hOpen hRegion shift hShift f hSource hMap hf hfinv hMetric hTime
        p k U hU hURegion pulled original hLocal
  have _hAll := endHigherAndPacketP07L169.1
  have hNorm := endHigherAndPacketP07L169.2
  apply same_actual_time_matching_supported_native_jets_have_the_same_full_native_norm
    S hGeom f hf hMetric p k U hU hUSource pulled original hNorm hPulledSupport
  intro j
  filter_upwards [hOriginalSupport j] with q hq hqOut
  exact hq (fun h => hqOut (Set.image_mono hVU h))

/-- The actual translated cutoff solution and the pulled original data
have exactly the same fixed-plateau zero value.  This is the comparison used
by the injective original native zero read in the closed-graph return; no
new solution is selected at this step. -/
theorem same_actual_time_pullbacks_keep_the_original_cutoff_square_relation
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (side : Bool) (f : OpenPartialHomeomorph P P),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source,∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
    ∀ U : Set P,IsOpen U → U ⊆ f.source →
    ∀ (p k ell : ℕ) (rho beta translatedBeta : P → ℝ),
      (∀ q ∉ U,rho q=0) → (∀ q ∉ U,beta q=0) →
      (∀ q ∈ U,translatedBeta (f q)=beta q) →
    ∀ (old pulledOld : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (high pulledHigh : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p ell),
      ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((translatedBeta q : ℝ) ^ (2 : ℕ)) • old.val 0 q) →
      ((fun q => pulledOld.val 0 q) =ᵐ[S.measure] fun q => ((rho q : ℝ) ^ (2 : ℕ)) •
        sameActualNativePointTimeRead S side f p q (old.val 0 (f q))) →
      ((fun q => pulledHigh.val 0 q) =ᵐ[S.measure] fun q => ((rho q : ℝ) ^ (2 : ℕ)) •
        sameActualNativePointTimeRead S side f p q (high.val 0 (f q))) →
      (fun q => pulledHigh.val 0 q) =ᵐ[S.measure] fun q => ((beta q : ℝ) ^ (2 : ℕ)) • pulledOld.val 0 q := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro side f hf hMetric U hU hUSource p k ell rho beta translatedBeta
    hRhoZero hBetaZero hTranslate old pulledOld high pulledHigh hHigh hPullOld hPullHigh
  have endHigherPacketP07L185 :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric U hU hUSource
  run_tac do
    let names : Array Lean.Name := #[`g, `hMeasure, `hG]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP07L185).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P07L185_{i}"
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
  have hLocal : (fun q => high.val 0 (f q)) =ᵐ[S.measure.restrict U]
      fun q => ((translatedBeta (f q) : ℝ) ^ (2 : ℕ)) • old.val 0 (f q) := by
    filter_upwards [hMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hHigh),hG]
      with q hq hg
    simpa only [hg] using hq
  filter_upwards [hPullOld,hPullHigh,ae_imp_of_ae_restrict hLocal] with q hOld hNew hq
  rw [hNew,hOld]
  by_cases hqU : q ∈ U
  · rw [hq hqU,hTranslate q hqU,map_smul,smul_smul,smul_smul]
    congr 1
    ring
  · rw [hRhoZero q hqU,hBetaZero q hqU,zero_pow (by decide : 2 ≠ 0),zero_smul,zero_smul]

end Pro002V004.OriginalEndNativePullbackComparison
end
end EndHigherProofUnit7
