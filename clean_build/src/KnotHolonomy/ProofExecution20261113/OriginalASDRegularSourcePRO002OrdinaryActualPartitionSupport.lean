import Lean
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002WeightContract
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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
open Set Function Filter Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionSupport
universe u

open OriginalASDLinearizationToNativeFredholm
open OriginalASDLinearizationToNativeFredholmPRO002ActualPartition


private theorem square_sum_function_at {n : ℕ} {P : Type*}
    (b : Fin n → P → ℝ) (e : Bool → P → ℝ) (p : P)
    (h : (∑ j, b j p ^ 2) + e false p ^ 2 + e true p ^ 2 = 1) :
    (∑ i : Fin n ⊕ Bool, (Sum.elim b e i p) ^ 2) = 1 := by
  rw [Fintype.sum_sum_type]
  simpa only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool,
    add_assoc, add_comm, add_left_comm] using h

/-- The exact seven partition obligations in the original contract, with the
literal threshold T=2.  The last two clauses retain actual chart provenance and
full-axis lifts rather than treating arbitrary regions as body charts. -/
def SameOriginalFiniteOrbifoldPartitionWithOrdinarySupportExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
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
    (∀ e : Bool, ∀ p ∈ endRegion e, (2 : ℝ)+2 ≤ r e p →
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
      (∃ s : Completion.Surface disk,
        tsupport (χ (.inl j)) ⊆ (fun p : P => p.val) ⁻¹'
          (S.atlas.charts s).chart.chart.target) ∨
      HasCompactSupport (χ (.inl j)))

theorem same_original_geometry_retains_actual_ordinary_compact_supports_in_its_square_partition
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : SameOriginalFiniteOrbifoldPartitionWithOrdinarySupportExpected S := by
  unfold SameOriginalFiniteOrbifoldPartitionWithOrdinarySupportExpected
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
      Sone hGeomOne hWeightOne hLiftOne (1/32 : ℝ) (by norm_num) (by norm_num)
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
      ((∃ s : Completion.Surface disk, wides j ⊆ (S.atlas.charts s).chart.chart.target) ∨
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
      exact ⟨by simpa only [hWideEq] using hWideCompact,
        ⟨(S.atlas.charts s).chart.chart.target,
          (S.atlas.charts s).chart.chart.open_target, hWideTarget,
          Or.inl ⟨s, Set.Subset.rfl⟩⟩,
        Or.inl ⟨s, hWideTarget⟩⟩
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
      (∃ s : Completion.Surface disk,
        tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹'
          (S.atlas.charts s).chart.chart.target) ∨ HasCompactSupport (body j) := by
    intro j
    rcases (hGeometry j).2.2 with ⟨s, hWideTarget⟩ | ⟨KP, hKP, hWideKP⟩
    · exact Or.inl ⟨s, fun _ hp => hWideTarget (hBodyWide j hp)⟩
    · have hSupport : tsupport (body j) ⊆ KP := by
        intro p hp
        obtain ⟨q, hq, heq⟩ := hWideKP (hBodyWide j hp)
        have hqp : q = p := Subtype.ext heq
        exact hqp ▸ hq
      exact Or.inr (hKP.of_isClosed_subset isClosed_closure hSupport)
  refine ⟨q, V, χ, ?_, ?_, ?_, ?_, hBodySupport, hEndSupport, ?_, ?_, ?_, ?_, hBodyKind⟩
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

#print axioms same_original_geometry_retains_actual_ordinary_compact_supports_in_its_square_partition

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionSupport
