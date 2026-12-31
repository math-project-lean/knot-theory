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
import Pro002V004.CompactSplit20261204V001.Part08

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit5

noncomputable section
open Set Function Filter Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
open Pro002V004.OriginalNeighborhoodNativeCells
open Pro002V004.OriginalAxisNeighborhoodAtoms
open Pro002V004.OriginalEndActualUniversalAtoms
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
open private BodyAtom BodyAtom.plate BodyAtom.bump BodyAtom.wide
  BodyAtom.site BodyAtom.small BodyAtom.seed from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

namespace Pro002V004.OriginalEndNeighborhoodNativePartition
universe u
open OriginalASDLinearizationToNativeFredholm

/-- The actual finite square partition of an ambient compact plateau can be
chosen with every enlarged axis ball in the prescribed neighborhood. The
regular pieces retain compact support in the original complement. -/
theorem same_original_compact_plateau_has_its_actual_native_cells_in_the_given_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (delta : ℝ) (hDelta : 0 < delta) (hDelta16 : delta < 1/16) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A W : Set (Completion.Ambient disk)),IsCompact A → IsOpen W → A ⊆ W →
    ∀ (beta : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ beta →
      (∀ p : P,0 ≤ beta p ∧ beta p ≤ 1) →
      (∀ p : P,p.val ∉ A → beta p=0) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ∃ b : Model 4 → ℝ,
          ContDiffOn ℝ ∞ b U ∧
          (∀ (d : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu d z)=b z) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
            b z.val=beta (ASDAdjoint.coverPoint nu C.chart z)) ∧
          (∀ z ∈ U,F z ∉ A → b z=0)) →
    ∃ (q : ℕ) (chi : Fin q → P → ℝ),
      (∀ j,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi j) ∧
        ∀ p,0 ≤ chi j p ∧ chi j p ≤ 1) ∧
      (∀ p : P,∑ j,(chi j p)^2=(beta p)^2) ∧
      (∀ j,tsupport (chi j) ⊆ (fun p : P => p.val) ⁻¹' A) ∧
      (∀ j,ASDDomains.OrbifoldScalar S.bundle S.atlas (chi j)) ∧
      (∀ j,ActualAxisLocalCell S delta W (chi j) ∨
        (HasCompactSupport (chi j) ∧ tsupport (chi j) ⊆ (fun p : P => p.val) ⁻¹' W)) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  intro A W hA hW hAW beta hBeta hRange hZero hLift
  let Sone := pro002_withWeight S (fun _ => (1:ℝ))
  have hGeomOne : Sone.GeometryConditions :=
    (pro002_withWeight_geometry_iff S (fun _ => (1:ℝ))).mpr hGeom
  have hWeightOne : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Sone.weight := contMDiff_const
  have hLiftOne : ∀ s : Completion.Surface disk,
      let C := Sone.atlas.charts s
      let U := ASDGeometry.uniformizingSource Sone.completion nu C.chart
      ∃ w : Model 4 → ℝ,ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U,0 < w x) ∧
        ∀ z : ASDAdjoint.OffAxisSource nu C.chart,
          w z.val=Sone.weight (ASDAdjoint.coverPoint nu C.chart z) := by
    intro s C U
    exact ⟨fun _ => 1,contDiffOn_const,fun _ _ => zero_lt_one,fun _ => rfl⟩
  have hUniversal := every_original_ambient_point_has_its_same_actual_small_axis_or_regular_atom
    Sone hGeomOne hWeightOne hLiftOne delta hDelta hDelta16
    (fun _ => Set.univ) (fun _ => Set.univ)
    (fun _ => ⟨isOpen_univ,Set.mem_univ _,isOpen_univ,Set.mem_univ _⟩)
  let I := ULift.{u} ↥A
  have hLocal (z : I) :
      ∃ a : BodyAtom (Completion.Ambient disk) (Completion.Surface disk),
        ActualAtomSixGood S z.down.val a ∧
        (ActualAxisNeighborhoodAtomPayload S delta W a ∨
          ∃ KP : Set P,IsCompact KP ∧ (BodyAtom.wide a) ⊆ (fun p : P => p.val) '' KP) := by
    have compactPacketP09L123 := hUniversal z.down.val
    -- BEGIN SAME_PACKET_CANDIDATE P09L123
    run_tac do
      let names : Array Lean.Name := #[`a, `hChosen]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP09L123).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"compact_tail_P09L123_{i}"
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
    -- END SAME_PACKET_CANDIDATE P09L123
    have hSix : ActualAtomSixGood S z.down.val a :=
      ⟨hChosen.1,hChosen.2.1,hChosen.2.2.1,hChosen.2.2.2.1,
        hChosen.2.2.2.2.1,hChosen.2.2.2.2.2.1⟩
    rcases hChosen.2.2.2.2.2.2 with ha | hr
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
            if ty.isAppOfArity ``_root_.Exists 2 then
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
      have hNormalization : SameRetainedAxisNormalization S delta s gc L Vsmall := by
        refine ⟨hx0,haxis,hFx0,hmetric,hgram,hpos,hUhat,h0Uhat,hG0,hGs,hGpos,
          hjac,hMap,hVOpen,h0V,hVC,hVU,?_⟩
        simpa only [Sone,pro002_withWeight] using hsmall
      have hCenterW : Completion.surfaceMap disk s ∈ W := by
        rw [←hz]
        exact hAW z.down.property
      have compactPacketP09L174 :=
        same_retained_axis_normalization_supplies_its_actual_neighborhood_atom
          S hGeom delta s gc L Vsmall hNormalization W hW hCenterW
      -- BEGIN SAME_PACKET_CANDIDATE P09L174
      run_tac do
        let names : Array Lean.Name := #[`a', `hGood', `_hSite, `hPayload']
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP09L174).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"compact_tail_P09L174_{i}"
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
      -- END SAME_PACKET_CANDIDATE P09L174
      exact ⟨a',by simpa only [hz] using hGood',Or.inl hPayload'⟩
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
            if ty.isAppOfArity ``_root_.Exists 2 then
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
      let KP : Set P := c.symm '' Q0
      have hKP : IsCompact KP := hQC.image_of_continuousOn
        ((continuousOn_extChartAt_symm p0).mono (fun x hx => (hQSub hx).1))
      have hWideKP : (BodyAtom.wide a) ⊆ (fun p : P => p.val) '' KP := by
        rw [hWideEq]
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨c.symm x,⟨x,interior_subset (hChiQ hx),rfl⟩,rfl⟩
      exact ⟨a,hSix,Or.inr ⟨KP,hKP,hWideKP⟩⟩
  choose atoms hGood hPayload using hLocal
  let plate := fun z : I => (BodyAtom.plate (atoms z))
  let bump := fun z : I => (BodyAtom.bump (atoms z))
  let wide := fun z : I => (BodyAtom.wide (atoms z))
  let site := fun z : I => (BodyAtom.site (atoms z))
  let smallQ := fun z : I => (BodyAtom.small (atoms z))
  let seed := fun z : I => (BodyAtom.seed (atoms z))
  have hCover : A ⊆ ⋃ z : I,plate z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨⟨z,hz⟩⟩,(hGood ⟨⟨z,hz⟩⟩).1⟩
  let ew : Bool → P → ℝ := fun e p => if e then 0 else Real.sqrt (1-(beta p)^2)
  have hSquares (p : P) : (beta p)^2+(ew false p)^2+(ew true p)^2=1 := by
    have hNonneg : 0 ≤ 1-(beta p)^2 := by
      nlinarith [mul_nonneg (hRange p).1 (sub_nonneg.mpr (hRange p).2)]
    change (beta p)^2+(Real.sqrt (1-(beta p)^2))^2+(0:ℝ)^2=1
    rw [Real.sq_sqrt hNonneg]
    ring
  have compactPacketP09L243 :=
    OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition.the_actual_compact_body_has_a_finite_native_square_partition_from_its_same_open_plateaus
      S A hA beta ew hBeta (fun p => (hRange p).1) hZero hSquares
      (by
        intro s
        obtain ⟨b,hb,hdeck,hread,hzero⟩ := hLift s
        exact ⟨b,⟨hb,hdeck,hread⟩,hzero⟩)
      I plate bump wide
      (fun z => (hGood z).2.1) hCover
      (fun z => (hGood z).2.2.1)
      (fun z => (hGood z).2.2.2.1)
      (by
        intro z s
        exact ⟨bump z ∘ ASDGeometry.uniformizingMap G nu (S.atlas.charts s).chart,
          (hGood z).2.2.2.2.1 s,fun _ _ => rfl⟩)
      site smallQ seed (fun z => (hGood z).2.2.2.2.2)
  -- BEGIN SAME_PACKET_CANDIDATE P09L243
  run_tac do
    let names : Array Lean.Name := #[`q, `idx, `hFiniteCover, `hBodySmooth, `hBodyZero, `hBodySquare, `hBodyLifts, `hBodyAxis]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP09L243).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P09L243_{i}"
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
  -- END SAME_PACKET_CANDIDATE P09L243
  let body : Fin q → P → ℝ := fun j p =>
    beta p*bump (idx j) p.val / Real.sqrt (∑ l : Fin q,bump (idx l) p.val^2)
  have hBodyA (j : Fin q) : tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' A := by
    apply closure_minimal _ (hA.isClosed.preimage continuous_subtype_val)
    intro p hp
    by_contra hn
    exact hp (hBodyZero j p (fun h => hn h.1))
  have hBodyWide (j : Fin q) : tsupport (body j) ⊆
      (fun p : P => p.val) ⁻¹' (BodyAtom.wide (atoms (idx j))) := by
    apply closure_minimal _ (((hGood (idx j)).2.2.2.1.1).isClosed.preimage continuous_subtype_val)
    intro p hp
    by_contra hn
    exact hp (hBodyZero j p (fun h => hn h.2))
  have hKind (j : Fin q) : ActualAxisLocalCell S delta W (body j) ∨
      (HasCompactSupport (body j) ∧ tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' W) := by
    rcases hPayload (idx j) with hAxis | ⟨KP,hKP,hWideKP⟩
    · have hSaved := hAxis
      rcases hAxis with ⟨s,gc,L,Vsmall,hSite,hNormalization,R,hR,hQU,hBackQ,hFQ,hSmallBall,hWideQ⟩
      have hSmall := ((hGood (idx j)).2.2.2.2.2 s hSite).1
      apply Or.inl
      apply same_normalized_axis_atom_returns_its_given_actual_neighborhood_cell
        S delta W (atoms (idx j)) hSaved hSmall (body j) (hBodyWide j)
      intro t ht
      have compactPacketP09L282 := hBodyAxis j t ht
      -- BEGIN SAME_PACKET_CANDIDATE P09L282
      run_tac do
        let names : Array Lean.Name := #[`ci, `hLiftCi, `hCi, `hCiSmall]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP09L282).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"compact_tail_P09L282_{i}"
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
      -- END SAME_PACKET_CANDIDATE P09L282
      exact ⟨ci,hLiftCi,hCi,hCiSmall⟩
    · have hSupport : tsupport (body j) ⊆ KP := by
        intro p hp
        obtain ⟨r,hr,heq⟩ := hWideKP (hBodyWide j hp)
        have hrp : r=p := Subtype.ext heq
        exact hrp ▸ hr
      exact Or.inr ⟨hKP.of_isClosed_subset isClosed_closure hSupport,
        fun p hp => hAW (hBodyA j hp)⟩
  refine ⟨q,body,hBodySmooth,?_,hBodyA,?_,hKind⟩
  · intro p
    have hEquation : (∑ j : Fin q,(body j p)^2)+(ew false p)^2+(ew true p)^2=1 :=
      hBodySquare p
    linarith [hSquares p]
  · intro j s
    have compactPacketP09L297 := hBodyLifts j s
    -- BEGIN SAME_PACKET_CANDIDATE P09L297
    run_tac do
      let names : Array Lean.Name := #[`cv, `hcv, `hDeck, `hRead]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP09L297).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"compact_tail_P09L297_{i}"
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
    -- END SAME_PACKET_CANDIDATE P09L297
    exact ⟨cv,hcv,hRead,hDeck⟩

end Pro002V004.OriginalEndNeighborhoodNativePartition
end
end CompactLocalReferenceProofUnit5
