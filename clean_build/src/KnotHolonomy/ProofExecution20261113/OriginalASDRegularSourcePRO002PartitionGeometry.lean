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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionScalars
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
def SameOriginalFiniteOrbifoldPartitionExpected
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
    (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i))

theorem same_original_geometry_has_the_actual_finite_orbifold_square_partition
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : SameOriginalFiniteOrbifoldPartitionExpected S := by
  unfold SameOriginalFiniteOrbifoldPartitionExpected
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
      ∃ O : Set (Completion.Ambient disk), IsOpen O ∧ wides j ⊆ O ∧
        ActualBodyPatchDomain S O := by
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
      refine ⟨by simpa only [hWideEq] using hWideCompact, (S.atlas.charts s).chart.chart.target,
        (S.atlas.charts s).chart.chart.open_target, ?_, Or.inl ⟨s, Set.Subset.rfl⟩⟩
      rw [hWideEq]
      rintro _ ⟨z, hz, rfl⟩
      exact (S.atlas.charts s).chart.chart.map_source (hQU (interior_subset (hChiQ hz)))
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
      refine ⟨by simpa only [hWideEq] using hWideCompact, O, hO, ?_, Or.inr ⟨p0, Set.Subset.rfl⟩⟩
      rw [hWideEq]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨c.symm z, c.map_target ((hQSub (interior_subset (hChiQ hz))).1), rfl⟩
  have hOpenPatches : ∀ j : Fin q, ∃ O : Set (Completion.Ambient disk),
      IsOpen O ∧ wides j ⊆ O ∧ IsCompact (closure O) ∧ ActualBodyPatchDomain S O := by
    intro j
    obtain ⟨hWideCompact, U, hU, hWideU, hActualU⟩ := hGeometry j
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
  have hBodySupport : ∀ j : Fin q, tsupport (body j) ⊆ V j := by
    intro j
    have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' wides j) :=
      (hGeometry j).1.isClosed.preimage continuous_subtype_val
    have hSub : tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' wides j := by
      apply closure_minimal _ hClosed
      intro p hp
      by_contra hn
      exact hp (hBodyZero j p (fun h => hn h.2))
    exact hSub.trans (fun _ hp => hWideO j hp)
  refine ⟨q, V, χ, ?_, ?_, ?_, ?_, hBodySupport, hEndSupport, ?_, ?_, ?_, ?_⟩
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

#print axioms same_original_geometry_has_the_actual_finite_orbifold_square_partition

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionScalars


noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds

/-- At a global extremum a real scalar has zero native manifold differential.
This also handles the library's zero derivative convention outside its domain. -/
theorem scalar_native_differential_zero_at_global_extremum
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (χ : M → ℝ) (q : M)
    (hExt : (∀ p, χ q ≤ χ p) ∨ (∀ p, χ p ≤ χ q)) :
    mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q = 0 := by
  classical
  by_cases hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) χ q
  · let F := writtenInExtChartAt (𝓡 4) 𝓘(ℝ,ℝ) q χ
    let z := extChartAt (𝓡 4) q q
    have hF (x : Model 4) : F x = χ ((extChartAt (𝓡 4) q).symm x) := by
      simp only [F, writtenInExtChartAt, Function.comp_apply, extChartAt_self_apply,
        modelWithCornersSelf_coe, id_eq]
    have hz : F z = χ q := by
      rw [hF]
      exact congrArg χ (extChartAt_to_inv q)
    have hext : IsLocalExtr F z := by
      rcases hExt with hmin | hmax
      · left
        change ∀ᶠ x in 𝓝 z, F z ≤ F x
        exact Eventually.of_forall fun x => by rw [hz, hF]; exact hmin _
      · right
        change ∀ᶠ x in 𝓝 z, F x ≤ F z
        exact Eventually.of_forall fun x => by rw [hz, hF]; exact hmax _
    rw [hd.mfderiv]
    have hzderiv : fderiv ℝ F z = 0 := hext.fderiv_eq_zero
    simpa only [ModelWithCorners.range_eq_univ, fderivWithin_univ, F, z,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] using
      congrArg (fun A =>
        (tangentSpaceCastModel 𝓘(ℝ,ℝ) (χ q)).symm.toContinuousLinearMap.comp
          (A.comp (tangentSpaceCastModel (𝓡 4) q).toContinuousLinearMap)) hzderiv
  · exact mfderiv_zero_of_not_mdifferentiableAt hd

/-- The actual partition cutoffs have zero differential at their endpoint
values. Only their original pointwise interval bound is used. -/
theorem interval_cutoff_native_differential_zero_at_endpoint
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (χ : M → ℝ) (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1) (q : M)
    (hq : χ q = 0 ∨ χ q = 1) :
    mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q = 0 := by
  apply scalar_native_differential_zero_at_global_extremum χ q
  rcases hq with hzero | hone
  · exact Or.inl fun p => by rw [hzero]; exact (hχ p).1
  · exact Or.inr fun p => by rw [hone]; exact (hχ p).2

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped BigOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds

universe u

theorem scalar_native_exponential_differential
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ)
    (q : M) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun p => Real.exp (χ p)) q v =
      Real.exp (χ q) * mvfderiv (𝓡 4) χ q v := by
  change mvfderiv (𝓡 4) (Real.exp ∘ χ) q v = _
  rw [mvfderiv_comp_apply q (Real.differentiable_exp (χ q)).mdifferentiableAt
    (hχ.mdifferentiable (by norm_num) q), mvfderiv_eq_fderiv,
    (Real.hasDerivAt_exp (χ q)).hasFDerivAt.fderiv]
  change mvfderiv (𝓡 4) χ q v * Real.exp (χ q) = _
  exact mul_comm _ _

/-- Exponentiating the actual full-axis lift makes it positive everywhere.
The fixed positive-scalar parent then bounds the original dχ on a physical
compact body; no coordinate measurability assertion is needed. -/
theorem same_orbifold_scalar_has_bounded_differential_on_original_body
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      ∀ T : ℝ, ∃ B : ℝ, 0 < B ∧
        ∀ q : ASDGeometry.Complement S.completion,
          q.val ∈ originalCompletionCompactBody disk T →
          ∀ v : TangentSpace (𝓡 4) q,
            S.metricData.metric.tensor q v v ≤ 1 →
            ‖mvfderiv (𝓡 4) χ q v‖ ≤ B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro χ hχ hOrb T
  let φ := fun q => Real.exp (χ q)
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ :=
    Real.contDiff_exp.contMDiff.comp hχ
  have hpos : ∀ q, 0 < φ q := fun q => Real.exp_pos _
  have hLift : ∀ s : Completion.Surface disk, ∃ F,
      ContDiffOn ℝ ∞ F
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      ∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart,
        0 < F z := by
    intro s
    obtain ⟨F, hF, hRead, _hDeck⟩ := hOrb s
    refine ⟨fun z => Real.exp (F z), hF.exp, ?_, fun z _ => Real.exp_pos _⟩
    intro z
    change Real.exp (F z.val) = Real.exp (χ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))
    rw [hRead]
  obtain ⟨B, hB, hBound⟩ :=
    same_original_positive_full_axis_scalar_has_native_body_coefficients
      S hGeom φ hφ hpos hLift T
  refine ⟨B, hB, ?_⟩
  intro q hq v hv
  have h := (hBound q hq).1 v hv
  have he : (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v =
      mvfderiv (𝓡 4) χ q v := by
    change (Real.exp (χ q))⁻¹ *
      mvfderiv (𝓡 4) (fun p => Real.exp (χ p)) q v = _
    rw [scalar_native_exponential_differential χ hχ]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  simpa only [he] using h

/-- A partition scalar is constant-valued outside the actual compact body.
Its differential is therefore globally bounded by the same body supplier. -/
theorem same_orbifold_interval_scalar_has_bounded_original_differential
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      ∀ T : ℝ,
        (∀ q : ASDGeometry.Complement S.completion,
          q.val ∉ originalCompletionCompactBody disk T → χ q = 0 ∨ χ q = 1) →
      ∃ B : ℝ, 0 < B ∧
        (∀ (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q v v ≤ 1 →
          ‖mvfderiv (𝓡 4) χ q v‖ ≤ B) ∧
        (∀ q : ASDGeometry.Complement S.completion,
          q.val ∉ originalCompletionCompactBody disk T →
          mvfderiv (𝓡 4) χ q = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro χ hχ hOrb hInterval T hOutside
  obtain ⟨B, hB, hBound⟩ :=
    same_orbifold_scalar_has_bounded_differential_on_original_body S hGeom χ hχ hOrb T
  have hZero : ∀ q : ASDGeometry.Complement S.completion,
      q.val ∉ originalCompletionCompactBody disk T → mvfderiv (𝓡 4) χ q = 0 := by
    intro q hq
    simp only [mvfderiv,
      interval_cutoff_native_differential_zero_at_endpoint χ hInterval q (hOutside q hq),
      ContinuousLinearMap.comp_zero]
  refine ⟨B, hB, ?_, hZero⟩
  intro q v hv
  by_cases hq : q.val ∈ originalCompletionCompactBody disk T
  · exact hBound q hq v hv
  · rw [hZero q hq, ContinuousLinearMap.zero_apply, norm_zero]
    exact hB.le

/-- The original threshold-four tails give exactly the endpoint values used
above, using the actual open-end coordinates and the unchanged radius read. -/
theorem same_actual_partition_tail_is_zero_or_one_outside_body_four
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let P := ASDGeometry.Complement S.completion;
    ∀ (n : ℕ) (χ : (Fin n ⊕ Bool) → P → ℝ)
      (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
      (∀ e p, p ∈ endRegion e → (4 : ℝ) ≤ r e p →
        χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0) →
      ∀ (i : Fin n ⊕ Bool) (p : P),
        p.val ∉ originalCompletionCompactBody disk 4 → χ i p = 0 ∨ χ i p = 1 := by
  intro P n χ endRegion r hRegion hR hTail i p hp
  obtain ⟨e, z, ht, hz⟩ :=
    original_completion_outside_compact_body_on_original_open_end S.completion 4 (by norm_num) p hp
  have hOff : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hz]
    exact p.property
  have heq : ASDGeometry.endPoint S.completion e z hOff = p := Subtype.ext hz
  have hEnd : p ∈ endRegion e := (hRegion e p).mpr ⟨z, hOff, by linarith, heq⟩
  have hr : r e p = z.2.val := by
    rw [← heq]
    exact hR e z hOff (by linarith)
  have hc := hTail e p hEnd (by rw [hr]; linarith)
  by_cases hi : i = .inr e
  · exact Or.inr (by simpa only [hi] using hc.1)
  · exact Or.inl (hc.2 i hi)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds

universe u

private theorem actual_metric_frame_unit
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (q : ASDGeometry.Complement G) (i : Fin 4),
      g.tensor q (CovariantSobolev.metricFrame g q i)
        (CovariantSobolev.metricFrame g q i) = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q i
  let b := CFCMetricReadout.originalMetricONB g q
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative g q
  have hb : tn (b i) = CovariantSobolev.metricFrame g q i := by
    change tn (CFCMetricReadout.originalMetricONB g q i) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    exact tn.apply_symm_apply _
  have hi := b.inner_eq_ite i i
  rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g] at hi
  change g.tensor q (tn (b i)) (tn (b i)) = _ at hi
  simpa [hb] using hi

private theorem four_coordinates_norm_bound
    (f : Fin 4 → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * B := by
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 f
  have hs : ‖v‖ ^ 2 ≤ 4 * B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin 4, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 4, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : ‖v i‖ ≤ B := hf i
        nlinarith [norm_nonneg (v i)]
      _ = 4 * B ^ 2 := by simp
  change ‖v‖ ≤ 2 * B
  nlinarith [norm_nonneg v]

/-- Every actual cutoff has both native coordinate norm bounds and the same
physical compact support for its differential. This is the exact supply used
by the native core multiplier and its compact commutator factorization. -/
theorem same_actual_orbifold_partition_supplies_native_cutoff_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI : MeasurableSpace P := borel P;
    ∀ (n : ℕ) (χ : (Fin n ⊕ Bool) → P → ℝ)
      (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
        ∀ q, 0 ≤ χ i q ∧ χ i q ≤ 1) →
      (∀ i, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) →
      (∀ e p, p ∈ endRegion e → (4 : ℝ) ≤ r e p →
        χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0) →
      ∃ (B : Set P) (C : ℝ),
        MeasurableSet B ∧ IsCompact (closure ((fun q : P => q.val) '' B)) ∧
        0 < C ∧ ∀ i : Fin n ⊕ Bool,
          (∀ q, ‖χ i q‖ ≤ 1) ∧
          (∀ q, ‖fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) q
            (CovariantSobolev.metricFrame S.metricData.metric q k)‖ ≤ C) ∧
          (∀ q, ‖(WithLp.toLp 2 (fun k : Fin 4 =>
            mvfderiv (𝓡 4) (χ i) q
              (CovariantSobolev.metricFrame S.metricData.metric q k)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * C) ∧
          (∀ q ∉ B, mvfderiv (𝓡 4) (χ i) q = 0) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro n χ endRegion r hRegion hR hχ hOrb hTail
  have hEnd := same_actual_partition_tail_is_zero_or_one_outside_body_four
    S n χ endRegion r hRegion hR hTail
  have hEach (i : Fin n ⊕ Bool) :=
    same_orbifold_interval_scalar_has_bounded_original_differential S hGeom
      (χ i) (hχ i).1 (hOrb i) (hχ i).2 4 (hEnd i)
  choose c hc hBound hZero using hEach
  let C := ∑ i : Fin n ⊕ Bool, c i
  have hcC (i : Fin n ⊕ Bool) : c i ≤ C :=
    Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
  have hC : 0 < C := (hc (.inr false)).trans_le (hcC _)
  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 4}
  have hCompact := original_completion_compact_body_isCompact disk 4
  have hBClosed : IsClosed B := hCompact.isClosed.preimage continuous_subtype_val
  have hBCompact : IsCompact (closure ((fun q : P => q.val) '' B)) :=
    hCompact.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨q, hq, rfl⟩; exact hq) hCompact.isClosed)
  refine ⟨B, C, hBClosed.measurableSet, hBCompact, hC, ?_⟩
  intro i
  have hCoord (q : P) (k : Fin 4) :
      ‖mvfderiv (𝓡 4) (χ i) q
        (CovariantSobolev.metricFrame S.metricData.metric q k)‖ ≤ C :=
    (hBound i q _ (le_of_eq (actual_metric_frame_unit G S.metricData.metric q k))).trans (hcC i)
  refine ⟨?_, ?_, ?_, hZero i⟩
  · intro q
    rw [Real.norm_eq_abs, abs_of_nonneg ((hχ i).2 q).1]
    exact ((hχ i).2 q).2
  · intro q
    exact (pi_norm_le_iff_of_nonneg hC.le).mpr (hCoord q)
  · intro q
    exact four_coordinates_norm_bound _ C hC.le (hCoord q)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds
