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
import Pro002V004.CompactSplit20261204V001.Part01

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit2
section OrdinaryLocalProofUnit1
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002OrdinaryNativeClosure
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
open OriginalASDRegularSourcePRO002HigherVanishingJets
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private ae_eq_from_two_lp_limits from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankWeakReturn
universe u

abbrev V := Model 4
abbrev Word := List (Fin 4)

local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

/-- At every tensor rank, the actual anchored tangent and adjoint inverse
returns a smooth original tensor after the supplied physical cutoff. The
proof tests every local smooth tangent field, so it does not impose a new
preferred-frame regularity condition. -/
theorem same_actual_all_rank_ordinary_tensor_return_is_original_smooth
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (anchor : P) (chi : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
      tsupport chi ⊆ (extChartAt (𝓡 4) anchor).source ∩
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet →
    ∀ theta : Model 4 → TensorModel p, ContDiff ℝ ∞ theta →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => chi q • actualOrdinaryTensorReturn S p anchor
          (theta ((extChartAt (𝓡 4) anchor) q)) q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p anchor chi hChi hChiU theta hTheta
  let e := extChartAt (𝓡 4) anchor
  let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
  let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
  let U := e.source ∩ tF.baseSet
  have hU : IsOpen U := (isOpen_extChartAt_source anchor).inter tF.open_baseSet
  have hUT : U ⊆ tT.baseSet := by
    intro q hq
    simpa only [tT,TangentBundle.trivializationAt_baseSet,e,extChartAt_source] using hq.1
  have hUF : U ⊆ tF.baseSet := Set.inter_subset_right
  have hCoord : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ e U := by
    apply (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := anchor)).mono
    intro q hq
    simpa only [e,extChartAt_source] using hq.1
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations
    S.bundle S.adjoint _).mpr
  intro W hW Y hY
  let V := W ∩ U
  have hV : IsOpen V := hW.inter hU
  have hVT : V ⊆ tT.baseSet := Set.inter_subset_right.trans hUT
  have hVF : V ⊆ tF.baseSet := Set.inter_subset_right.trans hUF
  let yRead : Fin p → P → Model 4 := fun i q => tT.continuousLinearMapAt ℝ q (Y i q)
  have hYRead (i : Fin p) : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ (yRead i) V := by
    have h := (tT.contMDiffOn_section_iff hV hVT).mp
      ((hY i).mono Set.inter_subset_left)
    apply h.congr
    intro q hq
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (F := Model 4) (E := TangentSpace (𝓡 4)) ℝ tT (hVT hq) (Y i q)
  let Ei : Fin (p+1) → Type := Fin.cases (TensorModel p) (fun _ => Model 4)
  letI : ∀ i, NormedAddCommGroup (Ei i) :=
    fun i => Fin.cases (inferInstance : NormedAddCommGroup (TensorModel p))
      (fun _ => (inferInstance : NormedAddCommGroup (Model 4))) i
  letI : ∀ i, NormedSpace ℝ (Ei i) :=
    fun i => Fin.cases (inferInstance : NormedSpace ℝ (TensorModel p))
      (fun _ => (inferInstance : NormedSpace ℝ (Model 4))) i
  let ev : ContinuousMultilinearMap ℝ Ei ASDAdjoint.AdjointModel :=
    (ContinuousLinearMap.id ℝ (TensorModel p)).uncurryLeft
  let inputs : P → ∀ i, Ei i :=
    fun q => Fin.cons (theta (e q)) (fun i => yRead i q)
  have hInputs : ContMDiffOn (𝓡 4) 𝓘(ℝ,∀ i, Ei i) ∞ inputs V := by
    apply contMDiffOn_pi_space.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hTheta.contMDiff.comp_contMDiffOn (hCoord.mono Set.inter_subset_right)
    · exact hYRead j
  have hValue : ContMDiffOn (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
      (fun q => theta (e q) (fun i => yRead i q)) V := by
    apply (ev.contDiff.contMDiff.comp_contMDiffOn hInputs).congr
    intro q hq
    change theta (e q) (fun i => yRead i q) = ev (inputs q)
    simp only [ev,inputs,ContinuousLinearMap.uncurryLeft_apply,
      ContinuousLinearMap.id_apply,Fin.cons_zero,Fin.tail_cons]
    rfl
  have hReturn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,actualOrdinaryTensorReturn S p anchor (theta (e q)) q
        (fun i => Y i q)⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) V := by
    apply (tF.contMDiffOn_section_iff hV hVF).mpr
    apply hValue.congr
    intro q hq
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (F := ASDAdjoint.AdjointModel) (E := ASDAdjoint.Fiber S.bundle) ℝ tF (hVF hq)]
    change tF.continuousLinearMapAt ℝ q (tF.symmL ℝ q
      (theta (e q) (fun i => yRead i q))) = _
    exact tF.continuousLinearMapAt_symmL (R := ℝ) (hVF hq) _
  have hProduct := (hChi.contMDiffOn (s := V)).smul_section hReturn
  intro q hq
  by_cases hqChi : q ∈ tsupport chi
  · exact ((hProduct q ⟨hq,hChiU hqChi⟩).contMDiffAt
      (hV.mem_nhds ⟨hq,hChiU hqChi⟩)).contMDiffWithinAt
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_zeroSection (𝕜 := ℝ) (F := ASDAdjoint.AdjointModel)
      (E := ASDAdjoint.Fiber S.bundle)).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport chi).isOpen_compl.mem_nhds hqChi] with x hx
    have hZero : chi x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hTensorZero :
        (0 : ℝ) • actualOrdinaryTensorReturn S p anchor (theta (e x)) x = 0 :=
      zero_smul ℝ (actualOrdinaryTensorReturn S p anchor (theta (e x)) x)
    change (⟨x, (chi x • actualOrdinaryTensorReturn S p anchor (theta (e x)) x)
      (fun j => Y j x)⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)) = ⟨x, 0⟩
    rw [hZero, hTensorZero] <;> rfl

/-- The given compact ordinary approximants return at arbitrary tensor
rank. One native norm constant is fixed before every approximation and
every weak jet. The global zero and support remain literal original reads. -/
theorem actual_source_frames_return_all_same_compact_ordinary_approximations
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : nu ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ V →
    ∃ C : ℝ, 0 < C ∧
      ∀ (theta : ℕ → Model 4 → TensorModel p), (∀ n, ContDiff ℝ ∞ (theta n)) →
      ∀ (approx : List (Fin 4) → ℕ → Lp (TensorModel p) 2 flat)
        (jets : List (Fin 4) → Lp (TensorModel p) 2 flat),
        (∀ word, word.length ≤ k → ∀ n,
          (fun z => approx word n z) =ᵐ[flat] sameOrdinaryWord word (theta n)) →
        (∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) →
        ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
          ((fun q => x.val 0 q) =ᵐ[S.measure]
            fun q => chi q • actualOrdinaryNativeReturn S p anchor q (jets [] (e q))) ∧
          (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport chi → x.val j q = 0) ∧
          ‖x.val‖ ≤ C * ∑ j : Fin (k+1),
            ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro p k anchor Q hQ hQU e V flat chi hChi hChiV
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
  let C0 : Model 4 → TensorModel p →L[ℝ] MetricRows p :=
    fun z => chi (e.symm z) • actualOrdinaryTensorMetricRead S.completion S.metricData.metric p anchor z
  have hC0 : ContDiffOn ℝ ∞ C0 U := by
    have hInv : ContMDiffOn (𝓘(ℝ,Model 4)) (𝓡 4) ∞ e.symm U :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) anchor).mono Set.inter_subset_left
    exact ((hChi.comp_contMDiffOn hInv).contDiffOn).smul
      ((actualOrdinaryTensorMetricRead_smooth S.completion S.metricData.metric p anchor).mono
        Set.inter_subset_left)
  have compactPacketP02L232 := actual_source_frames_close_the_same_given_coordinate_approximations
    S hFrame hGeom hNu p k anchor Q hQ hQU (TensorModel p) C0 hC0
  -- BEGIN SAME_PACKET_CANDIDATE P02L232
  run_tac do
    let names : Array Lean.Name := #[`D, `hClose]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L232).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L232_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L232
  let C : ℝ := max 1 D
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro theta hTheta approx jets hRead hLim
  let T : ℕ → ASDAdjoint.CovariantTensor S.bundle p :=
    fun n q => chi q • actualOrdinaryTensorReturn S p anchor (theta n (e q)) q
  have hChiChart : tsupport chi ⊆ e.source ∩
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet := by
    intro q hq
    have hqV := hChiV hq
    refine ⟨hqV.1,?_⟩
    have hqF := (hQU hqV.2).2
    change e.symm (e q) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet at hqF
    simpa only [e.left_inv hqV.1] using hqF
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n) :=
    same_actual_all_rank_ordinary_tensor_return_is_original_smooth
      S p anchor chi hChi hChiChart (theta n) (hTheta n)
  have hTZero (n : ℕ) (q : P) (hq : q ∉ V) : T n q = 0 := by
    have hn : q ∉ tsupport chi := fun h => hq (hChiV h)
    change chi q • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hn]
    exact zero_smul ℝ (actualOrdinaryTensorReturn S p anchor (theta n (e q)) q)
  have hTRead (n : ℕ) (z : Model 4) (hz : z ∈ U) :
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (T n) z = C0 z (theta n z) := by
    rw [AdjointTensorChartReadout.localReadout_full_value]
    change _ = chi (e.symm z) • actualOrdinaryTensorMetricRead
      S.completion S.metricData.metric p anchor z (theta n z)
    have hScalar := same_actual_ordinary_tensor_return_has_its_literal_metric_rows
      S p anchor (theta n z) z hz
    rw [AdjointTensorChartReadout.localReadout_full_value] at hScalar
    apply PiLp.ext
    intro i
    have h := congrArg (fun v : MetricRows p => v.ofLp i) hScalar
    have hChart : e ((extChartAt (𝓡 4) anchor).symm z) = z := e.right_inv hz.1
    simpa only [T,hChart,ContinuousMultilinearMap.smul_apply,
      map_smul,real_inner_smul_left,PiLp.smul_apply,smul_eq_mul] using
        congrArg (fun t : ℝ => chi (e.symm z) * t) h
  have compactPacketP02L269 := hClose T hT hTZero theta
    (fun n => (hTheta n).contDiffOn) hTRead approx jets hRead hLim
  -- BEGIN SAME_PACKET_CANDIDATE P02L269
  run_tac do
    let names : Array Lean.Name := #[`a, `hSame, `x, `hNativeLim, `hNorm]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L269).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L269_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L269
  have compactPacketP02L271 :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ (fun z hz => (hQU hz).1)
  -- BEGIN SAME_PACKET_CANDIDATE P02L271
  run_tac do
    let names : Array Lean.Name := #[`hV, `eLocal, `hLocalEq, `hCoordinate]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L271).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L271_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L271
  have hIdentity : Measure.QuasiMeasurePreserving (id : P → P)
      (S.measure.restrict V) S.measure := by
    refine ⟨measurable_id,?_⟩
    rw [Measure.map_id]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  let ret : P → TensorModel p →L[ℝ] MetricRows p :=
    fun q => chi q • actualOrdinaryNativeReturn S p anchor q
  let native := fun n => (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k (a n)) (0 : Fin (k+1))
  have hProjection : Continuous (fun v : ASDDomains.JetSpace S.measure p k =>
      v (0 : Fin (k+1))) := PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hNativeZeroLim : Tendsto native atTop (𝓝 (x.val (0 : Fin (k+1)))) :=
    hProjection.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hNativeLim)
  have hRead0 (n : ℕ) : (fun z => approx [] n z) =ᵐ[flat] theta n :=
    hRead [] (by simp) n
  have hCompare (n : ℕ) : (fun q => native n q) =ᵐ[S.measure.restrict V]
      fun q => ret q (approx [] n (eLocal q)) := by
    have hNativeRead : (fun q => native n q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val 0 :=
      ((a n).val.property.2 (0 : Fin (k+1))).coeFn_toLp
    filter_upwards [hIdentity.ae hNativeRead,hCoordinate.ae (hRead0 n),hLocalEq]
      with q hn hf he
    change native n q = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (a n).val.val 0 q at hn
    change eLocal q = e q at he
    have hNativePoint : (native n q : MetricRows p) =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis ((a n).val.val q) :=
      hn.trans (actual_original_native_zero_jet_readout S p (a n).val.val q)
    have hCorePoint : (a n).val.val q =
        chi q • actualOrdinaryTensorReturn S p anchor (theta n (e q)) q :=
      congrArg (fun T : ASDAdjoint.CovariantTensor S.bundle p => T q) (hSame n)
    have hReturnPoint :
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
            (chi q • actualOrdinaryTensorReturn S p anchor (theta n (e q)) q) =
          ret q (theta n (e q)) := by
      change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
          (chi q • actualOrdinaryTensorReturn S p anchor (theta n (e q)) q) =
        chi q • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
            (actualOrdinaryTensorReturn S p anchor (theta n (e q)) q)
      exact map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis) (chi q)
          (actualOrdinaryTensorReturn S p anchor (theta n (e q)) q)
    have hApproxPoint : approx [] n (eLocal q) = theta n (e q) :=
      hf.trans (congrArg (theta n) he)
    exact (hNativePoint.trans
      (congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis) hCorePoint)).trans
          (hReturnPoint.trans (congrArg (ret q) hApproxPoint).symm)
  have hLocal :
      (fun q : P => (x.val (0 : Fin (k+1)) q : MetricRows p)) =ᵐ[S.measure.restrict V]
        fun q => ret q (jets [] (eLocal q)) :=
    ae_eq_from_two_lp_limits hIdentity hCoordinate
      (fun v : CovariantSobolev.JetValue p 0 => (v : MetricRows p))
      (fun (q : P) (v : TensorModel p) => ret q v)
      continuous_id (fun q => (ret q).continuous) hNativeZeroLim
        (hLim [] (by simp)) hCompare
  have hInside : (fun q => x.val 0 q) =ᵐ[S.measure.restrict V]
      fun q => chi q • actualOrdinaryNativeReturn S p anchor q (jets [] (e q)) := by
    filter_upwards [hLocal,hLocalEq] with q hq he
    change x.val 0 q = ret q (jets [] (eLocal q)) at hq
    change eLocal q = e q at he
    rw [he] at hq
    exact hq
  have hSupport : ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure,
      q ∉ tsupport chi → x.val j q = 0 := by
    apply same_original_native_core_limit_retains_every_supported_slot
      S p k (tsupport chi) (isClosed_tsupport chi).measurableSet a x hNativeLim
    intro n j q hq
    have hZero : ∀ y ∉ tsupport chi, (a n).val.val y = 0 := by
      intro y hy
      rw [hSame n]
      change chi y • _ = 0
      rw [image_eq_zero_of_notMem_tsupport hy]
      exact zero_smul ℝ (actualOrdinaryTensorReturn S p anchor (theta n (e y)) y)
    exact actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (a n).val.val (tsupport chi) (isClosed_tsupport chi) hZero j.val q hq
  refine ⟨x,?_,hSupport,?_⟩
  · filter_upwards [(ae_restrict_iff' hV.measurableSet).mp hInside,hSupport 0]
      with q hInsideQ hOutsideQ
    by_cases hq : q ∈ V
    · exact hInsideQ hq
    · have hqChi : q ∉ tsupport chi := fun h => hq (hChiV h)
      rw [hOutsideQ hqChi,image_eq_zero_of_notMem_tsupport hqChi,zero_smul]
  · exact le_trans hNorm (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))


private theorem same_word_norm_le_all_original_word_norms
    {F : Type*} [NormedAddCommGroup F] (k : ℕ) (jets : List (Fin 4) → F)
    (word : List (Fin 4)) (hw : word.length ≤ k) :
    ‖jets word‖ ≤ ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ := by
  classical
  let j : Fin (k+1) := ⟨word.length,Nat.lt_succ_of_le hw⟩
  have hInner : ‖jets (List.ofFn word.get)‖ ≤
      ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ :=
    Finset.single_le_sum
      (f := fun i : Fin j.val → Fin 4 => ‖jets (List.ofFn i)‖)
      (fun i _ => norm_nonneg (jets (List.ofFn i))) (Finset.mem_univ word.get)
  have hOuter : (∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖) ≤
      ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ :=
    Finset.single_le_sum
      (f := fun j : Fin (k+1) => ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_univ j)
  simpa only [List.ofFn_get] using hInner.trans hOuter

/-- The actual fixed affine pullback keeps a norm constant before every
input weak word and approximation. The determinant and every matrix
coefficient are those of the supplied map. -/
theorem same_fixed_affine_map_returns_all_words_with_one_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (L : V ≃L[ℝ] V) (B : Set V) (k : ℕ)
 :
    let e := actualAffineCoordinateEquiv center L
    let returned := (volume : Measure V).restrict (e ⁻¹' B)
    ∃ C : ℝ, 0 < C ∧
    ∀ (theta : ℕ → V → F) (hTheta : ∀ n, ContDiff ℝ ∞ (theta n))
    (jets : Word → Lp F 2 ((volume : Measure V).restrict B))
    (approx : Word → ℕ → Lp F 2 ((volume : Measure V).restrict B))
    (hRead : ∀ word, word.length ≤ k → ∀ n,
      (fun z => approx word n z) =ᵐ[(volume : Measure V).restrict B]
        axisOrdered word (theta n))
    (hLim : ∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))),
    ∃ (out : Word → Lp F 2 returned) (outApprox : Word → ℕ → Lp F 2 returned),
      ((fun z => out [] z) =ᵐ[returned] fun z => jets [] (e z)) ∧
      (∀ word, word.length ≤ k →
        (∀ n, (fun z => outApprox word n z) =ᵐ[returned]
          axisOrdered word (fun z => theta n (e z))) ∧
        Tendsto (outApprox word) atTop (𝓝 (out word))) ∧
      (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖out (List.ofFn i)‖) ≤
        C * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ := by
  classical
  intro e returned
  obtain ⟨R,hR⟩ := same_affine_map_has_its_bounded_literal_restricted_L2_pullback
    (F := F) center L B
  let wordBound : Word → ℝ := fun word =>
    ∑ a : Fin word.length → Fin 4,
      |∏ j : Fin word.length,
        (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)| * ‖R‖
  have hWordBound (word : Word) : 0 ≤ wordBound word :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  let total := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, wordBound (List.ofFn i)
  have hTotal : 0 ≤ total := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => hWordBound _))
  refine ⟨total+1,by linarith,?_⟩
  intro theta hTheta jets approx hRead hLim
  let out : Word → Lp F 2 returned := fun word =>
    sameAffineWordRead L word (fun v => R (jets v))
  let outApprox : Word → ℕ → Lp F 2 returned := fun word n =>
    sameAffineWordRead L word (fun v => R (approx v n))
  have hZero : out [] = R (jets []) :=
    same_affine_zero_word_is_the_original_zero L _
  refine ⟨out,outApprox,?_,?_,?_⟩
  · rw [hZero]
    exact hR (jets [])
  · intro word hword
    have hConvergence : Tendsto (outApprox word) atTop (𝓝 (out word)) := by
      change Tendsto (fun n => ∑ a : Fin word.length → Fin 4,
        (∏ j : Fin word.length,
          (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
            R (approx (List.ofFn a) n)) atTop _
      apply tendsto_finset_sum
      intro a ha
      exact ((R.continuous.tendsto (jets (List.ofFn a))).comp
        (hLim (List.ofFn a) (by simpa using hword))).const_smul _
    refine ⟨?_,hConvergence⟩
    intro n
    let c (a : Fin word.length → Fin 4) :=
      ∏ j : Fin word.length,
        (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)
    have hNonsingular := OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead.same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
      center L B
    have hAll : ∀ᵐ z ∂returned, ∀ a : Fin word.length → Fin 4,
        (c a • R (approx (List.ofFn a) n)) z =
          c a • axisOrdered (List.ofFn a) (theta n) (e z) := by
      apply ae_all_iff.mpr
      intro a
      filter_upwards [Lp.coeFn_smul (c a) (R (approx (List.ofFn a) n)),
        hR (approx (List.ofFn a) n),
        hNonsingular.ae (hRead (List.ofFn a) (by simpa using hword) n)] with z hs hr hl
      rw [hs,Pi.smul_apply,hr]
      exact congrArg (fun v => c a • v) hl
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun a : Fin word.length → Fin 4 => c a • R (approx (List.ofFn a) n)),hAll] with z hsum hlocal
    change (∑ a : Fin word.length → Fin 4, c a • R (approx (List.ofFn a) n)) z = _
    rw [hsum,Finset.sum_apply]
    calc
      _ = sameAffineWordRead L word (fun v => axisOrdered v (theta n) (e z)) := by
        change (∑ a : Fin word.length → Fin 4, (c a • R (approx (List.ofFn a) n)) z) =
          ∑ a : Fin word.length → Fin 4, c a • axisOrdered (List.ofFn a) (theta n) (e z)
        apply Finset.sum_congr rfl
        intro a ha
        exact hlocal a
      _ = axisOrdered word (fun x => theta n (e x)) z :=
        (congrFun (same_affine_map_returns_every_literal_smooth_ordered_derivative
          center L (theta n) (hTheta n) word) z).symm
  · let E := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖
    have hE : 0 ≤ E := Finset.sum_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    have hSingle (word : Word) (hw : word.length ≤ k) :
        ‖out word‖ ≤ wordBound word * E := by
      change ‖∑ a : Fin word.length → Fin 4,
        (∏ j : Fin word.length,
          (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
            R (jets (List.ofFn a))‖ ≤ _
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ a : Fin word.length → Fin 4,
            |∏ j : Fin word.length,
              (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)| * ‖R‖ * E := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_smul,Real.norm_eq_abs]
          have hInput : ‖jets (List.ofFn a)‖ ≤ E :=
            same_word_norm_le_all_original_word_norms k jets (List.ofFn a) (by simpa using hw)
          exact (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hInput (norm_nonneg R))) (abs_nonneg _)).trans_eq
              (mul_assoc _ _ _).symm
        _ = wordBound word * E := by
          dsimp only [wordBound]
          rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, wordBound (List.ofFn i) * E := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        exact hSingle (List.ofFn i) (by simpa using Nat.le_of_lt_succ j.isLt)
      _ = total * E := by simp only [total,Finset.sum_mul]
      _ ≤ (total+1) * E := mul_le_mul_of_nonneg_right (by linarith) hE

/-- On any supplied ordinary affine patch, the actual all-rank weak jets
return to the original native completion with one fixed norm bound. The
constant is chosen before the jets. Restricting the genuine approximants
to the supplied compact set retains the original words there, so no bound
for an unknown smoothing cutoff enters the estimate. -/
theorem actual_source_frames_return_all_same_affine_ordinary_weak_jets_with_one_native_bound
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : nu ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k r : ℕ) (anchor : P)
      (coord : TensorModel p ≃L[ℝ] EuclideanSpace ℝ (Fin r))
      (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4) (radius : ℝ), 0 < radius →
      Metric.closedBall 0 radius ⊆
        {z : Model 4 | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
      (fun z : Model 4 => center+L z) '' Metric.ball 0 radius ⊆
        AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ Metric.ball 0 radius →
    let e := extChartAt (𝓡 4) anchor
    let originalQ := (fun z : Model 4 => center+L z) '' Q
    let patch := e.source ∩ e ⁻¹' originalQ
    let flat := (volume : Measure (Model 4)).restrict (Metric.ball 0 radius)
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ patch →
    ∃ Cbound : ℝ, 0 < Cbound ∧
    ∀ jets : List (Fin 4) → Lp (EuclideanSpace ℝ (Fin r)) 2 flat,
      OrderedWeakJets (Metric.ball 0 radius) k jets →
      ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
        ((fun q => x.val 0 q) =ᵐ[S.measure] fun q =>
          chi q • actualOrdinaryNativeReturn S p anchor q
            (coord.symm (jets [] (L.symm (e q-center))))) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport chi → x.val j q = 0) ∧
        ‖x.val‖ ≤ Cbound * ∑ j : Fin (k+1),
          ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro p k r anchor coord center L radius hRadius hBox hBallU Q hQ hQB
    e originalQ patch flat chi hChi hChiPatch
  let A := EuclideanSpace ℝ (Fin r)
  let Gamma : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) × (A ≃ₗᵢ[ℝ] A)) := ⊥
  letI : Fintype Gamma := Subgroup.fintypeBot
  let backCenter := -L.symm center
  let back := actualAffineCoordinateEquiv backCenter L.symm
  have hBack (z : Model 4) : back z = L.symm (z-center) := by
    change -L.symm center + L.symm z = _
    rw [map_sub]
    abel
  have hBackForward (z : Model 4) : back (center+L z) = z := by
    rw [hBack,add_sub_cancel_left,L.symm_apply_apply]
  have hForwardBack (z : Model 4) : center+L (back z) = z := by
    rw [hBack,L.apply_symm_apply]
    abel
  have hPre : back ⁻¹' Q = originalQ := by
    ext z
    constructor
    · intro hz
      exact ⟨back z,hz,hForwardBack z⟩
    · rintro ⟨w,hw,rfl⟩
      change back (center+L w) ∈ Q
      rw [hBackForward]
      exact hw
  let returnedQ := back ⁻¹' Q
  let returned := (volume : Measure (Model 4)).restrict returnedQ
  let returnedPatch := e.source ∩ e ⁻¹' returnedQ
  have hReturnedQ : IsCompact returnedQ := by
    rw [show returnedQ = originalQ from hPre]
    exact hQ.image (continuous_const.add L.continuous)
  have hReturnedU : returnedQ ⊆
      AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor := by
    rw [show returnedQ = originalQ from hPre]
    exact (Set.image_mono hQB).trans hBallU
  have hChiReturned : tsupport chi ⊆ returnedPatch := by
    simpa only [returnedPatch,returnedQ,hPre] using hChiPatch
  have compactPacketP02L563 :=
    actual_source_frames_return_all_same_compact_ordinary_approximations
      S hFrame hGeom hNu p k anchor returnedQ hReturnedQ hReturnedU
        chi hChi hChiReturned
  -- BEGIN SAME_PACKET_CANDIDATE P02L563
  run_tac do
    let names : Array Lean.Name := #[`Cnative, `hCnative, `hNative]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L563).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L563_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L563
  have compactPacketP02L567 :=
    same_fixed_affine_map_returns_all_words_with_one_bound
      (F := TensorModel p) backCenter L.symm Q k
  -- BEGIN SAME_PACKET_CANDIDATE P02L567
  run_tac do
    let names : Array Lean.Name := #[`Caffine, `hCaffine, `hAffine]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L567).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L567_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L567
  let flatQ := (volume : Measure (Model 4)).restrict Q
  have hDom : flatQ ≤ (1 : ℝ≥0∞) • flat := by
    simpa only [one_smul] using Measure.restrict_mono hQB
      (le_rfl : (volume : Measure (Model 4)) ≤ volume)
  let restrictQ : Lp A 2 flat →L[ℝ] Lp A 2 flatQ :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom
  have hRestrictQ (f : Lp A 2 flat) :
      (fun z => restrictQ f z) =ᵐ[flatQ] fun z => f z :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom f
  let reconstruct := coord.symm.toContinuousLinearMap
  let Rcoord : Lp A 2 flat →L[ℝ] Lp (TensorModel p) 2 flatQ :=
    (reconstruct.compLpL 2 flatQ).comp restrictQ
  have hRcoord (f : Lp A 2 flat) :
      (fun z => Rcoord f z) =ᵐ[flatQ] fun z => coord.symm (f z) := by
    filter_upwards [reconstruct.coeFn_compLpL (restrictQ f),hRestrictQ f] with z hr hs
    change reconstruct.compLpL 2 flatQ (restrictQ f) z = _
    rw [hr,hs]
    rfl
  have hCoefficient : 0 ≤ Cnative*Caffine*‖Rcoord‖ :=
    mul_nonneg (mul_nonneg hCnative.le hCaffine.le) (norm_nonneg _)
  refine ⟨Cnative*Caffine*‖Rcoord‖+1,by linarith,?_⟩
  intro jets hWeak
  have hInv (h : Gamma) : MapsTo (h.val.1 : Model 4 → Model 4) Q Q := by
    have hh : h = 1 := Subsingleton.elim _ _
    subst h
    exact fun _ hx => hx
  have hEquiv (h : Gamma) :
      (fun z => h.val.2 (jets [] (h.val.1.symm z))) =ᵐ[flat] fun z => jets [] z := by
    have hh : h = 1 := Subsingleton.elim _ _
    subst h
    exact Filter.Eventually.of_forall fun _ => rfl
  have compactPacketP02L601 :=
    same_given_inverse_coordinates_return_full_axis_smooth_approximants r coord Gamma
      radius hRadius hBox Q hQ hQB hInv (fun _ => 1) continuousOn_const
      (fun _ _ => zero_lt_one) (fun _ _ _ => rfl) k jets hEquiv hWeak
  -- BEGIN SAME_PACKET_CANDIDATE P02L601
  run_tac do
    let names : Array Lean.Name := #[`Kc, `theta, `lim, `approx, `physLim, `physApprox, `hKc, `hKcB, `hKcInv, `hTheta, `hWords]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L601).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L601_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L601
  have compactPacketP02L605 :=
    same_actual_smooth_approximants_restrict_to_their_native_support
      (Metric.ball 0 radius) Q hQB k theta lim approx
      (fun word hw n => (hWords word hw).2.2.1 n)
      (fun word hw => (hWords word hw).2.2.2.1)
  -- BEGIN SAME_PACKET_CANDIDATE P02L605
  run_tac do
    let names : Array Lean.Name := #[`localQ, `approxQ, `hLocalQ, `hWordsQ]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L605).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L605_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L605
  have hLocalExact (word : List (Fin 4)) (hw : word.length ≤ k) :
      localQ word = Rcoord (jets word) := by
    apply Lp.ext
    filter_upwards [hLocalQ word,(hWords word hw).1,hRcoord (jets word)]
      with z hl hw0 hr
    exact hl.trans (hw0.trans hr.symm)
  let E := ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖
  have hE : 0 ≤ E := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hLocalBound :
      (∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖localQ (List.ofFn word)‖) ≤
        ‖Rcoord‖ * E := by
    calc
      _ ≤ ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
          ‖Rcoord‖ * ‖jets (List.ofFn word)‖ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro word _
        rw [hLocalExact (List.ofFn word) (by simpa using Nat.le_of_lt_succ j.isLt)]
        exact Rcoord.le_opNorm _
      _ = ‖Rcoord‖ * E := by simp only [E,Finset.mul_sum]
  have compactPacketP02L632 :=
    hAffine theta (fun n => (hTheta n).1) localQ approxQ
      (fun word hw => (hWordsQ word hw).1) (fun word hw => (hWordsQ word hw).2)
  -- BEGIN SAME_PACKET_CANDIDATE P02L632
  run_tac do
    let names : Array Lean.Name := #[`out, `outApprox, `hOutZero, `hOutWords, `hOutBound]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L632).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L632_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L632
  let thetaOut : ℕ → Model 4 → TensorModel p := fun n z => theta n (back z)
  have hThetaOut (n : ℕ) : ContDiff ℝ ∞ (thetaOut n) :=
    (hTheta n).1.comp (contDiff_const.add L.symm.contDiff)
  have hNativeRead (word : List (Fin 4)) (hw : word.length ≤ k) (n : ℕ) :
      (fun z => outApprox word n z) =ᵐ[returned] sameOrdinaryWord word (thetaOut n) := by
    simpa only [sameOrdinaryWord,axisOrdered,EuclideanSpace.basisFun_apply] using
      (hOutWords word hw).1 n
  have compactPacketP02L642 :=
    hNative thetaOut hThetaOut outApprox out hNativeRead
      (fun word hw => (hOutWords word hw).2)
  -- BEGIN SAME_PACKET_CANDIDATE P02L642
  run_tac do
    let names : Array Lean.Name := #[`x, `hZero, `hSupport, `hNorm]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L642).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L642_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L642
  have hBackMeasure : Measure.QuasiMeasurePreserving back returned flatQ :=
    OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead.same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
      backCenter L.symm Q
  have hLocalZero : (fun z => localQ [] z) =ᵐ[flatQ]
      fun z => coord.symm (jets [] z) :=
    (hLocalQ []).trans (hWords [] (by simp)).1
  have hOutCoordinate : (fun z => out [] z) =ᵐ[returned]
      fun z => coord.symm (jets [] (L.symm (z-center))) := by
    filter_upwards [hOutZero,hBackMeasure.ae hLocalZero] with z hout hlocal
    rw [← hBack]
    exact hout.trans hlocal
  have compactPacketP02L656 :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor returnedQ hReturnedQ (fun z hz => (hReturnedU hz).1)
  -- BEGIN SAME_PACKET_CANDIDATE P02L656
  run_tac do
    let names : Array Lean.Name := #[`hPatchMeas, `eLocal, `hLocalEq, `hChart]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP02L656).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P02L656_{i}"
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
  -- END SAME_PACKET_CANDIDATE P02L656
  have hSameCoordinate :
      (fun q => chi q • actualOrdinaryNativeReturn S p anchor q (out [] (e q)))
        =ᵐ[S.measure.restrict returnedPatch]
      fun q => chi q • actualOrdinaryNativeReturn S p anchor q
        (coord.symm (jets [] (L.symm (e q-center)))) := by
    filter_upwards [hChart.ae hOutCoordinate,hLocalEq] with q hc he
    change out [] (eLocal q) = coord.symm (jets [] (L.symm (eLocal q-center))) at hc
    change eLocal q = e q at he
    rw [he] at hc
    exact congrArg (fun v => chi q • actualOrdinaryNativeReturn S p anchor q v) hc
  refine ⟨x,?_,hSupport,?_⟩
  · filter_upwards [hZero,(ae_restrict_iff' hPatchMeas.measurableSet).mp hSameCoordinate]
      with q hz hSame
    rw [hz]
    by_cases hq : q ∈ returnedPatch
    · exact hSame hq
    · have hqChi : q ∉ tsupport chi := fun h => hq (hChiReturned h)
      simp only [image_eq_zero_of_notMem_tsupport hqChi,zero_smul]
  · calc
      ‖x.val‖ ≤ Cnative *
          ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖out (List.ofFn word)‖ := hNorm
      _ ≤ Cnative * (Caffine * (‖Rcoord‖ * E)) :=
        mul_le_mul_of_nonneg_left
          (le_trans hOutBound (mul_le_mul_of_nonneg_left hLocalBound hCaffine.le)) hCnative.le
      _ = (Cnative*Caffine*‖Rcoord‖)*E := by ring
      _ ≤ (Cnative*Caffine*‖Rcoord‖+1)*E :=
        mul_le_mul_of_nonneg_right (by linarith) hE

#print axioms actual_source_frames_return_all_same_affine_ordinary_weak_jets_with_one_native_bound

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankWeakReturn
end
end OrdinaryLocalProofUnit1
end CompactLocalReferenceProofUnit2
