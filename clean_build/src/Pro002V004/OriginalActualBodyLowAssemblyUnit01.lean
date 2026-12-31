import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRefinedNativeCutoffAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseNaturalityAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseCoreAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCompactLocalCorrectionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceForwardAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativePacketRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeSolutionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import Pro002V004.OriginalActualCutoffLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.OriginalRetainedBodyCompactReferenceEstimate

-- Resolve original declarations across the separately scoped source units.
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/- Preserved exact proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRefinedNativeCutoffProfileAssembly -/
section ActualBodyLowUnit1
/- The successful original retained/refined providers remain immutable.
This strengthened sibling repeats their same literal construction and
retains the already-proved internal hProfile through the same hEnds.
There is no new source assumption or independently chosen end cutoff. -/

section
/-!
The partition is purely geometric.  The existing atom constructor also builds
weighted scalar coefficient models, and therefore asks for a positive weight
on the entire cover.  We invoke that constructor with the auxiliary scalar 1
and extract only its actual geometric chart domains and scalar cutoffs.  Every
completion, atlas, metric, bundle and reference field remains the original one.
No conclusion about the original weighted operators or their realizations is
inferred from the auxiliary coefficient models.
-/

/-!
This strengthened version retains the original atom constructor's ordinary
compact support witness. It calls exactly the same original Raw geometry and
unchanged auxiliary-weight geometric supplier. Every body atom is either tied
to an actual full-axis chart or has compact support in the complement itself.
The latter follows from its actual compact coordinate Q0; it is not inferred
from an ambient-compact public patch alone and is not a new SOURCE assumption.
-/

noncomputable section
open Set Function Filter Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndProfile
universe u v
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open private square_sum_function_at from
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/-- The exact seven partition obligations in the original contract, with the
literal threshold T=2.  The last two clauses retain actual chart provenance and
full-axis lifts rather than treating arbitrary regions as body charts. -/
def SameOriginalFiniteOrbifoldPartitionWithEndProfileExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (δ : ℝ) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  S.GeometryConditions →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
    (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
    (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
    (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
      ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
    (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
    (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
    (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
    (∀ e : Bool, ∀ p ∈ endRegion e, (1 : ℝ)+2 ≤ r e p →
      χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
    (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
      V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
      IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
    (∀ (j : Fin q) (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      ∃ cv : Model 4 → ℝ,
        ContDiffOn ℝ ∞ cv U ∧
        (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
        ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
          cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
    (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
    (∀ j : Fin q,
      ActualAxisCutoffOnRetainedCell S δ (χ (.inl j)) ∨
      HasCompactSupport (χ (.inl j))) ∧
    (∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) ∧
    (∀ (e : Bool) (p : P), p ∈ endRegion e →
      χ (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2)))

theorem same_original_geometry_retains_actual_axis_cells_and_the_same_end_profile
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (δ : ℝ) (hδ : 0 < δ) (hδ16 : δ < 1 / 16) :
    SameOriginalFiniteOrbifoldPartitionWithEndProfileExpected S δ := by
  unfold SameOriginalFiniteOrbifoldPartitionWithEndProfileExpected
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient disk) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
  intro hGeom endRegion r hRegion hR
  let Sone := pro002_withWeight S (fun _ => (1 : ℝ))
  have hGeomOne : Sone.GeometryConditions :=
    (pro002_withWeight_geometry_iff S (fun _ => (1 : ℝ))).mpr hGeom
  have hWeightOne : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Sone.weight := contMDiff_const
  have hLiftOne : ∀ s : Completion.Surface disk,
      let C := Sone.atlas.charts s
      let U := ASDGeometry.uniformizingSource Sone.completion ν C.chart
      ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
        ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
          w z.val = Sone.weight (ASDAdjoint.coverPoint ν C.chart z) := by
    intro s C U
    exact ⟨fun _ => 1, contDiffOn_const, fun _ _ => zero_lt_one, fun _ => rfl⟩
  have hData :=
    OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas.the_actual_body_residual_has_its_same_finite_regular_and_axis_cover
      Sone hGeomOne hWeightOne hLiftOne δ hδ hδ16
      (fun _ => Set.univ) (fun _ => Set.univ)
      (fun _ => ⟨isOpen_univ, Set.mem_univ _, isOpen_univ, Set.mem_univ _⟩)
  run_tac do
    let names : Array Lean.Name := #[`hCutSmooth, `hResidualSmooth, `hCutBounds, `hResidualBounds, `hNear, `hFar, `hCutSupport, `hCutDerivativeSupport, `hCutDerivativeCompact, `ew, `bw, `hEW, `hBW, `hBWCompact, `hEWBounds, `hBWBounds, `hProfile, `hOff, `hSquare, `hBWSupport, `hEWSupport, `hLifts, `q, `centers, `plates, `bumps, `wides, `sites, `smallQs, `seeds, `hCover, `hAtoms, `hBodySmooth, `hBodyZero, `hBodySquare, `hBodyLifts, `hBodyAxis]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"partition_tail_hData_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if ty.isAppOfArity ``Exists 2 then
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
          unless i + 1 == names.size do
            Lean.throwError "Unexpected geometric output at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  let body : Fin q → P → ℝ := fun j p =>
    bw p.val * bumps j p.val / Real.sqrt (∑ k : Fin q, bumps k p.val ^ 2)
  have hBody : ∀ j : Fin q, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (body j) ∧
      ∀ p : P, 0 ≤ body j p ∧ body j p ≤ 1 := hBodySmooth
  have hBodyS : ∀ p : P, ∑ j, body j p ^ 2 + ew false p.val ^ 2 + ew true p.val ^ 2 = 1 :=
    hBodySquare
  have hGeometry : ∀ j : Fin q, IsCompact (wides j) ∧
      (∃ O : Set (Completion.Ambient disk), IsOpen O ∧ wides j ⊆ O ∧
        ActualBodyPatchDomain S O) ∧
      (ActualAxisCutoffOnRetainedCell S δ (body j) ∨
        ∃ KP : Set P, IsCompact KP ∧ wides j ⊆ (fun p : P => p.val) '' KP) := by
    intro j
    rcases (hAtoms j).2.2 with ha | hr
    ·
      run_tac do
        let names : Array Lean.Name := #[`s, `hs, `hz, `w, `hw, `hwp, `hwm, `gc, `B, `hCon, `hmetric, `hgram, `hpos, `hlower, `hzero, `hphysical, `hx0, `haxis, `hFx0, `Gamma, `instGamma, `hGsame, `hGfull, `hfree, `L, `hUhat, `h0Uhat, `hG0, `hGs, `hGpos, `hbs, `hcs, `hjac, `hMap, `hOp, `Vsmall, `hVOpen, `h0V, `hVC, `hVU, `hsmall, `r0, `R0, `hr0, `hrR, `hQC, `hQU, `hbackQ, `hGroupQ, `chi0, `eta, `hPlateEq, `hWideEq, `hSmallQ, `hSeed, `hChi, `hEta, `h01, `hBall, `hChiEta, `hEtaQ, `hChiQ, `hDeck, `hWideCompact, `hPlateOpen, `hCenterPlate, `hPhiContinuous, `hPhiNonneg, `hPhiSupp, `hPhiSmooth, `hPhiPlate, `hPhiRead, `hPhiLift]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `ha).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"partition_tail_ha_{i}"
            let h := Lean.mkFVar cursor
            let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
            if ty.isAppOfArity ``Exists 2 then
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
              unless i + 1 == names.size do
                Lean.throwError "Unexpected geometric output at {name}: {ty}"
              let (hid, g1) ← goal.note name h (some ty)
              pure (g1, hid)
          goal := nextGoal
          cursor := nextCursor
        Lean.Elab.Tactic.replaceMainGoal [goal]
      have hWideTarget : wides j ⊆ (S.atlas.charts s).chart.chart.target := by
        rw [hWideEq]
        rintro _ ⟨z, hz, rfl⟩
        exact (S.atlas.charts s).chart.chart.map_source (hQU (interior_subset (hChiQ hz)))
      have hWideCompact' : IsCompact (wides j) := by
        simpa only [hWideEq] using hWideCompact
      obtain ⟨ci, hciLift, hciSmooth, hciSmall⟩ := hBodyAxis j s hs
      let C := S.atlas.charts s
      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
      let Q := Metric.closedBall x₀ R0
      let coord := fun x : Model 4 => x₀ + L x
      let back := fun x : Model 4 => L.symm (x - x₀)
      have hciSupport : tsupport ci ⊆ tsupport chi0 := by
        simpa only [hSmallQ] using hciSmall
      have hciQ : tsupport ci ⊆ Q :=
        hciSupport.trans (hChiQ.trans interior_subset)
      have hciCompact : HasCompactSupport ci :=
        hQC.of_isClosed_subset isClosed_closure hciQ
      have hDeckQ (k : ℤ) : MapsTo (ASDAdjoint.deckCoordinates ν k) Q Q := by
        obtain ⟨g, hg, _hColor⟩ := hGfull k
        intro z hz
        rw [← hg z]
        exact (hGroupQ g).1 hz
      have hBodyWideAxis : tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' wides j := by
        have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' wides j) :=
          hWideCompact'.isClosed.preimage continuous_subtype_val
        apply closure_minimal _ hClosed
        intro p hp
        by_contra hn
        exact hp (hBodyZero j p (fun h => hn h.2))
      have hPhysicalSupport : tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹'
          (ASDGeometry.uniformizingMap G ν C.chart '' tsupport chi0) := by
        simpa only [hWideEq, C, G, Sone, pro002_withWeight] using hBodyWideAxis
      have hCoord : Continuous coord := continuous_const.add L.continuous
      have hBack : Continuous back :=
        L.symm.continuous.comp (continuous_id.sub continuous_const)
      have hBackCompact : IsCompact (back '' Q) := hQC.image hBack
      have hNormSupport : tsupport (ci ∘ coord) ⊆ back '' Q := by
        have hPreClosed : IsClosed (coord ⁻¹' Q) := hQC.isClosed.preimage hCoord
        have hPre : tsupport (ci ∘ coord) ⊆ coord ⁻¹' Q := by
          apply closure_minimal _ hPreClosed
          intro z hz
          by_contra hn
          apply hz
          change ci (coord z) = 0
          exact image_eq_zero_of_notMem_tsupport (f := ci) (fun h => hn (hciQ h))
        intro z hz
        refine ⟨coord z, hPre hz, ?_⟩
        change L.symm ((x₀ + L z) - x₀) = z
        simp only [add_sub_cancel_left, L.symm_apply_apply]
      have hAxisCell : ActualAxisCutoffOnRetainedCell S δ (body j) := by
        refine ⟨s, gc, L, Vsmall, r0, R0, chi0, eta, ci,
          hx0, haxis, hFx0, hmetric, hgram, hpos,
          hUhat, h0Uhat, hG0, hGs, hGpos, hjac, hMap,
          hVOpen, h0V, hVC, hVU, ?_, hr0, hrR,
          hQC, hQU, hbackQ, hDeckQ, hChi, hEta, h01, hBall,
          hChiEta, hEtaQ, hChiQ, hDeck, hciSmooth,
          hciLift.2.1, hciLift.2.2, hciSupport, hciCompact,
          hPhysicalSupport, hBackCompact, hNormSupport⟩
        simpa only [Sone, pro002_withWeight] using hsmall
      exact ⟨hWideCompact',
        ⟨(S.atlas.charts s).chart.chart.target,
          (S.atlas.charts s).chart.chart.open_target, hWideTarget,
          Or.inl ⟨s, Set.Subset.rfl⟩⟩,
        Or.inl hAxisCell⟩
    ·
      run_tac do
        let names : Array Lean.Name := #[`p0, `hs, `hz, `Q0, `chi1, `eta, `Psi, `hQC, `hQSub, `hToW, `hChi, `hEta, `h01, `hChiEta, `hEtaQ, `hChiQ, `hWideCompact, `hEtaCompact, `hPhiSmooth, `hPsiSmooth, `hPhi01, `hPhiSupp, `hPsiSupp, `hRead, `hWideEq, `hSmallQ, `hSeed, `hPlateOpen, `hpPlate, `hPlateWide, `hPlateOne, `hLift]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `hr).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"partition_tail_hr_{i}"
            let h := Lean.mkFVar cursor
            let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
            if ty.isAppOfArity ``Exists 2 then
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
              unless i + 1 == names.size do
                Lean.throwError "Unexpected geometric output at {name}: {ty}"
              let (hid, g1) ← goal.note name h (some ty)
              pure (g1, hid)
          goal := nextGoal
          cursor := nextCursor
        Lean.Elab.Tactic.replaceMainGoal [goal]
      let c := extChartAt (𝓡 4) p0
      let O := (fun p : P => p.val) '' c.source
      have hO : IsOpen O := G.complementOpen.isOpen.isOpenMap_subtype_val _ (isOpen_extChartAt_source p0)
      have hWideO : wides j ⊆ O := by
        rw [hWideEq]
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨c.symm z, c.map_target ((hQSub (interior_subset (hChiQ hz))).1), rfl⟩
      let KP : Set P := c.symm '' Q0
      have hKP : IsCompact KP := hQC.image_of_continuousOn
        ((continuousOn_extChartAt_symm p0).mono (fun z hz => (hQSub hz).1))
      have hWideKP : wides j ⊆ (fun p : P => p.val) '' KP := by
        rw [hWideEq]
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨c.symm z, ⟨z, interior_subset (hChiQ hz), rfl⟩, rfl⟩
      exact ⟨by simpa only [hWideEq] using hWideCompact,
        ⟨O, hO, hWideO, Or.inr ⟨p0, Set.Subset.rfl⟩⟩,
        Or.inr ⟨KP, hKP, hWideKP⟩⟩
  have hOpenPatches : ∀ j : Fin q, ∃ O : Set (Completion.Ambient disk),
      IsOpen O ∧ wides j ⊆ O ∧ IsCompact (closure O) ∧ ActualBodyPatchDomain S O := by
    intro j
    obtain ⟨hWideCompact, ⟨U, hU, hWideU, hActualU⟩, _hKind⟩ := hGeometry j
    obtain ⟨C, hC, hWideC, hCU⟩ := exists_compact_between hWideCompact hU hWideU
    have hActual : ActualBodyPatchDomain S (interior C) := by
      rcases hActualU with ⟨s, hs⟩ | ⟨p, hp⟩
      · exact Or.inl ⟨s, interior_subset.trans (hCU.trans hs)⟩
      · exact Or.inr ⟨p, interior_subset.trans (hCU.trans hp)⟩
    exact ⟨interior C, isOpen_interior, hWideC,
      hC.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hC.isClosed), hActual⟩
  choose O hO hWideO hOC hOActual using hOpenPatches
  let V : Fin q → Set P := fun j => (fun p : P => p.val) ⁻¹' O j
  let χ : (Fin q ⊕ Bool) → P → ℝ := Sum.elim body (fun e p => ew e p.val)
  have hEndSupport : ∀ e : Bool, tsupport (fun p : P => ew e p.val) ⊆ endRegion e := by
    intro e
    have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' actualFarAmbient disk e 2) :=
      (actualFarAmbient_isClosed disk e 2 (by norm_num)).preimage continuous_subtype_val
    have hSub : tsupport (fun p : P => ew e p.val) ⊆
        (fun p : P => p.val) ⁻¹' actualFarAmbient disk e 2 := by
      apply closure_minimal _ hClosed
      intro p hp
      exact hEWSupport e (subset_closure hp)
    intro p hp
    obtain ⟨z, ht, hz⟩ := (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) p.val).mp (hSub hp)
    have hsz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact (hRegion e p).mpr ⟨z, hsz, by linarith, Subtype.ext hz⟩
  have hEndStart : ∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 →
      p ∈ endRegion e ∧ 2 ≤ r e p := by
    intro e p hp
    change ew e p.val ≠ 0 at hp
    have hFarPoint : p.val ∈ actualFarAmbient disk e 2 :=
      hEWSupport e (subset_closure hp)
    obtain ⟨z, ht, hz⟩ :=
      (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) p.val).mp hFarPoint
    have hsz : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    have heq : ASDGeometry.endPoint S.completion e z hsz = p := Subtype.ext hz
    have hr : r e p = z.2.val := by
      rw [← heq]
      exact hR e z hsz (by linarith)
    refine ⟨hEndSupport e (subset_closure hp), ?_⟩
    rw [hr]
    exact ht
  have hEndProfile : ∀ (e : Bool) (p : P), p ∈ endRegion e →
      χ (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2)) := by
    intro e p hp
    obtain ⟨z,hsz,ht,hzp⟩ := (hRegion e p).mp hp
    change ew e p.val = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))
    rw [← hzp,hR e z hsz ht]
    exact (hProfile e z).1
  have hBodyWide : ∀ j : Fin q,
      tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' wides j := by
    intro j
    have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' wides j) :=
      (hGeometry j).1.isClosed.preimage continuous_subtype_val
    apply closure_minimal _ hClosed
    intro p hp
    by_contra hn
    exact hp (hBodyZero j p (fun h => hn h.2))
  have hBodySupport : ∀ j : Fin q, tsupport (body j) ⊆ V j :=
    fun j => (hBodyWide j).trans (fun _ hp => hWideO j hp)
  have hBodyKind : ∀ j : Fin q,
      ActualAxisCutoffOnRetainedCell S δ (body j) ∨ HasCompactSupport (body j) := by
    intro j
    rcases (hGeometry j).2.2 with hAxisCell | ⟨KP, hKP, hWideKP⟩
    · exact Or.inl hAxisCell
    · have hSupport : tsupport (body j) ⊆ KP := by
        intro p hp
        obtain ⟨q, hq, heq⟩ := hWideKP (hBodyWide j hp)
        have hqp : q = p := Subtype.ext heq
        exact hqp ▸ hq
      exact Or.inr (hKP.of_isClosed_subset isClosed_closure hSupport)
  refine ⟨q, V, χ, ?_, ?_, ?_, ?_, hBodySupport, hEndSupport, ?_, ?_, ?_, ?_, hBodyKind, hEndStart, hEndProfile⟩
  ·
    intro j
    refine ⟨(hO j).preimage continuous_subtype_val, ?_⟩
    exact (hOC j).of_isClosed_subset isClosed_closure (closure_mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact hp))
  ·
    intro p
    by_cases hf : p ∈ endRegion false
    · exact Or.inr (Or.inl hf)
    by_cases ht : p ∈ endRegion true
    · exact Or.inr (Or.inr ht)
    have hEF : ew false p.val = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : P => ew false p.val) (fun h => hf (hEndSupport false h))
    have hET : ew true p.val = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : P => ew true p.val) (fun h => ht (hEndSupport true h))
    have hSome : ∃ j : Fin q, body j p ≠ 0 := by
      by_contra hn
      push_neg at hn
      have h := hBodyS p
      simp only [hn, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, hEF, hET, zero_add] at h
      norm_num at h
    obtain ⟨j, hj⟩ := hSome
    exact Or.inl ⟨j, hBodySupport j (subset_closure hj)⟩
  ·
    rintro (j | e)
    · exact hBody j
    · exact ⟨(hEW e).comp contMDiff_subtype_val, fun p => hEWBounds e p.val⟩
  ·
    intro p
    exact square_sum_function_at body (fun e p => ew e p.val) p (hBodyS p)
  ·
    intro e p hp hfar
    obtain ⟨z, hsz, ht, hzp⟩ := (hRegion e p).mp hp
    have hr : r e p = z.2.val := by rw [← hzp]; exact hR e z hsz ht
    have hlate := hFar z.2.val (by linarith : (3 : ℝ) ≤ z.2.val)
    have hew : ew e p.val = 1 := by
      rw [← hzp]
      exact (hProfile e z).1.trans hlate.1
    have hewOther : ew (!e) p.val = 0 := by
      rw [← hzp]
      exact (hProfile e z).2.1
    have hbw : bw p.val = 0 := by
      rw [← hzp]
      exact (hProfile e z).2.2.trans hlate.2
    refine ⟨hew, ?_⟩
    rintro (j | f) hne
    · simp only [χ, Sum.elim_inl, body, hbw, zero_mul, zero_div]
    · have hf : f = !e := by
        cases e <;> cases f
        · exact False.elim (hne rfl)
        · rfl
        · rfl
        · exact False.elim (hne rfl)
      simpa only [χ, Sum.elim_inr, hf] using hewOther
  ·
    exact ⟨O, fun j => ⟨rfl, hO j, hOC j, hOActual j⟩⟩
  ·
    exact hBodyLifts
  ·
    rintro (j | e) s
    · obtain ⟨cv, hcv, hDeck, hRead⟩ := hBodyLifts j s
      exact ⟨cv, hcv, hRead, hDeck⟩
    · let C := S.atlas.charts s
      let F := ASDGeometry.uniformizingMap G ν C.chart
      refine ⟨ew e ∘ F, (hLifts s).2.1 e, ?_, ?_⟩
      · intro z
        rfl
      · intro k z hz
        exact ((hLifts s).2.2.1 k).2 e hz

#print axioms same_original_geometry_retains_actual_axis_cells_and_the_same_end_profile

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndProfile
end -- original noncomputable section
end -- original retained constructor isolation

section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDMeasuredPRO002RetainedGeometryWithEndProfile
open OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
open OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement
open OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
open Pro002V004.OriginalFiniteBodySquareRefinement
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometryWithEndProfile
universe u

/-- The retained actual axis atoms and the fixed supplied ordinary chart
family give one finite square partition with the original two end cutoffs.
Every ordinary atom is supported in its very same normalized physical cell.
The scalar refinements use their original full-axis orbifold lifts. -/
theorem same_retained_axis_and_given_ordinary_cells_preserve_the_same_original_end_profile
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (delta : ℝ) (hDelta : 0 < delta) (hDelta16 : delta < 1/16) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
        ∀ z ∈ Uhat a,(extChartAt (𝓡 4) a) a+L a z ∈ (extChartAt (𝓡 4) a).target) →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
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
        chi (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L Uhat hCells endRegion r hRegion hR
  obtain ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,
      _hProvenance,_hLifts,hOrb,hKinds,hEndStart,hEndProfile⟩ :=
    OriginalASDMeasuredPRO002RetainedGeometryWithEndProfile.same_original_geometry_retains_actual_axis_cells_and_the_same_end_profile
      S delta hDelta hDelta16 hGeom endRegion r hRegion hR
  let Ordinary := fun psi : P → ℝ => ∃ (a : P) (O Kc : Set (Model 4)),
    IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
    IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport psi ∧
    tsupport psi ⊆ (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) a+L a z)) '' Kc
  let Cell := fun (_j : Fin q) (W : Set P) (psi : P → ℝ) =>
    IsOpen W ∧ IsCompact (closure ((fun p : P => p.val) '' W)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi ∧ (∀ p : P,0 ≤ psi p ∧ psi p ≤ 1) ∧
    tsupport psi ⊆ W ∧ ASDDomains.OrbifoldScalar S.bundle S.atlas psi ∧
    (ActualAxisCutoffOnRetainedCell S delta psi ∨ Ordinary psi)
  have hRefine (j : Fin q) :
      ∃ (n : ℕ) (W : Fin n → Set P) (psi : Fin n → P → ℝ),
        (∀ k : Fin n,Cell j (W k) (psi k)) ∧
        (∀ p : P,∑ k : Fin n,(psi k p)^2 = (chi (.inl j) p)^2) := by
    rcases hKinds j with hAxis | hCompact
    · refine ⟨1,(fun _ => V j),(fun _ => chi (.inl j)),?_,?_⟩
      · intro k
        exact ⟨(hV j).1,(hV j).2,(hChi (.inl j)).1,(hChi (.inl j)).2,
          hBody j,hOrb (.inl j),Or.inl hAxis⟩
      · intro p
        simp only [Fin.sum_univ_one]
    · obtain ⟨n,anchor,O,Kc,W,rho,hData,_hSubcover,hPart⟩ :=
        same_given_ordinary_cells_have_a_finite_actual_compact_refinement
          G L Uhat hCells (tsupport (chi (.inl j))) hCompact
      have hRho (k : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (rho k) ∧
          HasCompactSupport (rho k) ∧ ∀ p : P,0 ≤ rho k p := by
        rcases hData k with ⟨_,_,_,_,_,_,_,_,_,hSmooth,hC,_,_,hUnit⟩
        exact ⟨hSmooth,hC,fun p => (hUnit p).1⟩
      obtain ⟨_hD,_hLam,hCutoff⟩ :=
        same_actual_finite_scalar_refinement_preserves_the_given_cutoff_square
          (𝓡 4) n rho hRho
      obtain ⟨hPsi,hPsiSquare⟩ :=
        hCutoff (chi (.inl j)) (hChi (.inl j)).1 (hChi (.inl j)).2 hPart
      let denominator := fun p : P =>
        (∑ k : Fin n,(rho k p)^2)+(1-∑ k : Fin n,rho k p)^2
      let psi := fun (k : Fin n) (p : P) =>
        chi (.inl j) p*(rho k p/Real.sqrt (denominator p))
      refine ⟨n,W,psi,?_,hPsiSquare⟩
      intro k
      rcases hData k with ⟨hO,hCO,hOU,hKC,hKO,hW,_haW,hCW,_hWPhysical,
        _hRhoSmooth,_hRhoCompact,hRhoSupport,hRhoPhysical,_hUnit⟩
      rcases hPsi k with ⟨hSmooth,hC,_hOriginal,hSupport,hBounds⟩
      have hAmbientCompact : IsCompact (closure ((fun p : P => p.val) '' W k)) :=
        (hCW.image continuous_subtype_val).closure_of_subset
          (by
            rintro p ⟨x,hx,rfl⟩
            exact ⟨x,subset_closure hx,rfl⟩)
      refine ⟨hW,hAmbientCompact,hSmooth,hBounds,hSupport.trans hRhoSupport,
        same_original_compact_smooth_scalar_has_its_actual_orbifold_lifts S (psi k) hSmooth hC,
        Or.inr ?_⟩
      exact ⟨anchor k,O k,Kc k,hO,hCO,hOU,hKC,hKO,hC,hSupport.trans hRhoPhysical⟩
  obtain ⟨q',V',chi',parent,hEnds,hData,hSquare',hZero⟩ :=
    same_finite_body_square_refinements_preserve_the_original_two_end_partition
      P q chi Cell hSquare hRefine
  have hV' (k : Fin q') : IsOpen (V' k) ∧
      IsCompact (closure ((fun p : P => p.val) '' V' k)) :=
    ⟨(hData k).1,(hData k).2.1⟩
  have hBody' (k : Fin q') : tsupport (chi' (.inl k)) ⊆ V' k := (hData k).2.2.2.2.1
  have hEnd' (e : Bool) : tsupport (chi' (.inr e)) ⊆ endRegion e := by
    rw [hEnds e]
    exact hEnd e
  have hCover' (p : P) : (∃ k : Fin q',p ∈ V' k) ∨
      p ∈ endRegion false ∨ p ∈ endRegion true := by
    by_cases he0 : p ∈ endRegion false
    · exact Or.inr (Or.inl he0)
    by_cases he1 : p ∈ endRegion true
    · exact Or.inr (Or.inr he1)
    by_cases hb : ∃ k : Fin q',p ∈ V' k
    · exact Or.inl hb
    have hAll (i : Fin q' ⊕ Bool) : chi' i p = 0 := by
      cases i with
      | inl k =>
        exact image_eq_zero_of_notMem_tsupport (fun hp => hb ⟨k,hBody' k hp⟩)
      | inr e =>
        apply image_eq_zero_of_notMem_tsupport
        intro hp
        have he := hEnd' e hp
        cases e
        · exact he0 he
        · exact he1 he
    have hf : (0 : ℝ) = 1 := by
      simpa only [hAll,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using hSquare' p
    exact (zero_ne_one hf).elim
  have hSmooth' (i : Fin q' ⊕ Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi' i) ∧
      ∀ p : P,0 ≤ chi' i p ∧ chi' i p ≤ 1 := by
    cases i with
    | inl k => exact ⟨(hData k).2.2.1,(hData k).2.2.2.1⟩
    | inr e => rw [hEnds e]; exact hChi (.inr e)
  have hTail' (e : Bool) (p : P) (hp : p ∈ endRegion e) (ht : (3 : ℝ) ≤ r e p) :
      chi' (.inr e) p = 1 ∧ ∀ i : Fin q' ⊕ Bool,i ≠ .inr e → chi' i p = 0 := by
    have hOld := hTail e p hp
      (by simpa only [show (1 : ℝ)+2=3 by norm_num] using ht)
    refine ⟨?_,?_⟩
    · rw [hEnds e]
      exact hOld.1
    · intro i hi
      cases i with
      | inl k => exact hZero k p (hOld.2 (.inl (parent k)) (by intro h; cases h))
      | inr b =>
        rw [hEnds b]
        apply hOld.2 (.inr b)
        intro h
        exact hi (congrArg Sum.inr (Sum.inr.inj h))
  have hOrb' (i : Fin q' ⊕ Bool) : ASDDomains.OrbifoldScalar S.bundle S.atlas (chi' i) := by
    cases i with
    | inl k => exact (hData k).2.2.2.2.2.1
    | inr e => rw [hEnds e]; exact hOrb (.inr e)
  refine ⟨q',V',chi',hV',hCover',hSmooth',hSquare',hBody',hEnd',hTail',hOrb',?_,?_,?_⟩
  · intro k
    exact (hData k).2.2.2.2.2.2
  · intro e p hp
    rw [hEnds e] at hp
    exact hEndStart e p hp
  · intro e p hp
    rw [hEnds e]
    exact hEndProfile e p hp

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometryWithEndProfile

end -- original noncomputable section
end -- isolated unit

section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002NativeCutoffRows
open OriginalASDRegularSourcePRO002PartitionBounds
open OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness
open OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometryWithEndProfile
open OriginalASDMeasuredPRO002GivenNativeCutoffCommutator
open Pro002V004.OriginalSameFrameCutoffReads
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffsWithEndProfile
universe u v

/-- The one refined physical body partition supplies actual source and
target cutoffs on the original IX/IY, one literal compact sharp factor per
cutoff, and the actual reference commutator. The regular reference core
outputs and the actual original measured frame are invoked here. -/
theorem same_refined_physical_partition_preserves_its_original_end_profile_and_native_maps
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (delta : ℝ) (hDelta : 0 < delta) (hDelta16 : delta < 1/16) :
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
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p,0 < S.weight p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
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
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
        ∀ z ∈ Uhat a,(extChartAt (𝓡 4) a) a+L a z ∈ (extChartAt (𝓡 4) a).target) →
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
        Pref.comp (M i) = (MY i).comp Pref+(Dcut i).comp (Jsharp i)) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro mu H XT YT Core jet nativeRead hWeight hPositive SX TY hSX hTY X _ _
    IX IY value sourceIndex targetFrame hInjective hValue hTargetFrame isR hRegular
    endRegion r hOpen hRegion hR Pref hPref L Uhat hCells
  obtain ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,hOrb,hKinds,hEndStart,hEndProfile⟩ :=
    same_retained_axis_and_given_ordinary_cells_preserve_the_same_original_end_profile
      S hGeom delta hDelta hDelta16 L Uhat hCells endRegion r hRegion hR
  have hTail4 : ∀ e p,p ∈ endRegion e → (4 : ℝ) ≤ r e p →
      chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0 := by
    intro e p hp ht
    exact hTail e p hp (le_trans (by norm_num) ht)
  obtain ⟨B0,C,hB0,hCompact0,hC,hNorm⟩ :=
    same_actual_orbifold_partition_supplies_native_cutoff_norms
      S hGeom q chi endRegion r hRegion hR hChi hOrb hTail4
  have hOne (i : Fin q ⊕ Bool) : ∃ M : X →L[ℝ] X,
      (∀ x : X,(fun p => value (M x) p) =ᵐ[mu] fun p => chi i p • value x p) ∧
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M x) : XT) = jet bchi) := by
    obtain ⟨MX,hMX,hMXRead⟩ :=
      same_original_low_target_supplies_the_actual_native_source_cutoff
        S hGeom TY hTY IY targetFrame hTargetFrame (chi i) (hChi i).1 (hOrb i)
          1 (2*C) (by norm_num) (by positivity) (hNorm i).1 (hNorm i).2.2.1 SX hSX
    obtain ⟨M,hM,hCore⟩ := same_native_cutoff_has_its_literal_action_on_the_supplied_original_X
      S SX hSX X IX sourceIndex value hValue (chi i) MX hMX hMXRead
    refine ⟨M,hM,?_⟩
    intro b x hx
    obtain ⟨bchi,hProduct,hMap⟩ := hCore b
    have hX : x = IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) := by
      apply IX.injective
      rw [IX.apply_symm_apply]
      exact Subtype.ext hx
    refine ⟨bchi,hProduct,?_⟩
    rw [hX,hMap,IX.apply_symm_apply]
    rfl
  choose M hM hMCore using hOne
  have hNativeZero (i : Fin q ⊕ Bool) :=
    same_indexed_value_cutoff_has_its_literal_native_zero_slot
      mu sourceIndex value (fun x p => (IX x : XT) 0 p) hValue (chi i) (M i) (hM i)
  obtain ⟨_hSum,hMapSum⟩ := same_actual_scalar_cutoffs_reconstruct_the_original_source
    mu value hInjective chi hSquare M hM
  have hTarget (i : Fin q ⊕ Bool) : ∃ MY : H →L[ℝ] H,
      ∀ y : H,(fun p => MY y p) =ᵐ[mu] fun p => chi i p • y p := by
    have hLp : MemLp (chi i) ∞ mu := memLp_top_of_bound
      (hChi i).1.continuous.measurable.aestronglyMeasurable 1
      (Eventually.of_forall (hNorm i).1)
    letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
    let SM : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 12)) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
      ContinuousLinearMap.lsmul ℝ ℝ
    let MY : H →L[ℝ] H := SM.holderL mu ∞ 2 2 (hLp.toLp (chi i))
    refine ⟨MY,?_⟩
    intro y
    filter_upwards [SM.coeFn_holder (r := 2) (hLp.toLp (chi i)) y,hLp.coeFn_toLp]
      with p hMul hScalar
    change SM.holder 2 (hLp.toLp (chi i)) y p = chi i p • y p
    rw [hMul,hScalar]
    rfl
  choose MY hMY using hTarget
  have hNativeTarget (i : Fin q ⊕ Bool) :=
    same_given_linear_frame_cutoff_has_its_literal_native_target_row
      mu (fun p => (targetFrame p).toLinearMap) (fun y p => nativeRead (IY y) p)
      hTargetFrame (chi i) (MY i) (hMY i)
  obtain ⟨_hYSum,hYMapSum⟩ := same_actual_scalar_cutoffs_reconstruct_the_original_source
    mu (ContinuousLinearMap.id ℝ H) (fun _ _ h => h) chi hSquare MY hMY
  let Kcut : Set (Completion.Ambient disk) := closure ((fun p : P => p.val) '' B0)
  let B : Set P := (fun p : P => p.val) ⁻¹' Kcut
  have hKcut : IsCompact Kcut := hCompact0
  have hBClosed : IsClosed B := isClosed_closure.preimage continuous_subtype_val
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hBC : IsCompact (closure ((fun p : P => p.val) '' B)) :=
    hKcut.closure_of_subset (by rintro _ ⟨p,hp,rfl⟩; exact hp)
  have hB0B : B0 ⊆ B := by
    intro p hp
    exact subset_closure ⟨p,hp,rfl⟩
  have hReferenceCore (b : Core) : ∃ y : YT,(jet b,y) ∈
      ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 := by
    obtain ⟨y,hy,_hRows⟩ := regular_source_supplies_actual_reference_rows_with_the_same_two_jets
      S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hTargetFrame b
    exact ⟨y,hy⟩
  have hSharp (i : Fin q ⊕ Bool) : ∃ (Jsharp : X →L[ℝ] H) (Dcut : H →L[ℝ] H),
      IsCompactOperator Jsharp ∧
      (∀ x : X,(fun p => Jsharp x p) =ᵐ[mu] B.indicator (fun p => value x p)) ∧
      Pref.comp (M i) = (MY i).comp Pref+Dcut.comp Jsharp := by
    have hOff (p : P) (hp : p ∉ B) :
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (chi i) p = 0 := by
      have h := (hNorm i).2.2.2 p (fun hp0 => hp (hB0B hp0))
      ext v
      apply (NormedSpace.fromTangentSpace (chi i p)).injective
      simpa only [mvfderiv,ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.zero_apply,map_zero]
        using congrArg (fun A => A v) h
    have hDerivative (p : P) (k : Fin 4) :
        ‖mvfderiv (𝓡 4) (chi i) p
          ((CFCMetricReadout.originalMetricONB S.metricData.metric p k).val)‖ ≤ C := by
      have hFrameValue : (CFCMetricReadout.originalMetricONB S.metricData.metric p k).val =
          CovariantSobolev.metricFrame S.metricData.metric p k := by
        let tn := PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric p
        change tn (CFCMetricReadout.originalMetricONB S.metricData.metric p k) = _
        rw [congrFun (CFCMetricReadout.originalMetricONB_full_value S.metricData.metric p) k]
        exact tn.apply_symm_apply _
      rw [hFrameValue]
      have h := (pi_norm_le_iff_of_nonneg hC.le).mp ((hNorm i).2.1 p) k
      exact h
    obtain ⟨Jsharp,Dcut,hCompact,hLiteral,hEquation,_hComm⟩ :=
      same_given_native_cutoff_has_one_sharp_physical_commutator
        S hFrame hNu hGeom hWeight hPositive X SX TY IX IY value sourceIndex targetFrame
        hSX hValue hTargetFrame 0 Pref hPref hReferenceCore Kcut hKcut hB
        (chi i) (hChi i).1 (hChi i).2 hOff C hC.le (by
          intro p k
          change ‖mvfderiv (𝓡 4) (chi i) p
            ((CFCMetricReadout.originalMetricONB S.metricData.metric p k).val)‖ ≤ C
          exact hDerivative p k) (M i) (MY i) (hMCore i) (hMY i)
    exact ⟨Jsharp,Dcut,hCompact,hLiteral,hEquation⟩
  choose Jsharp Dcut hJCompact hJLiteral hCommutator using hSharp
  exact ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,hOrb,hKinds,hEndStart,hEndProfile,
    B,M,MY,Dcut,Jsharp,hB,hBC,hM,hNativeZero,hMCore,hMY,hNativeTarget,hMapSum,hYMapSum,
    fun i => ⟨hJCompact i,hJLiteral i,hCommutator i⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffsWithEndProfile

end -- original noncomputable section
end -- isolated unit
end ActualBodyLowUnit1

