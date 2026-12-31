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
import Pro002V004.CompactSplit20261204V001.Part07

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit4

noncomputable section
open Set Function Filter Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
open Pro002V004.OriginalNeighborhoodNativeCells
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
open private BodyAtom BodyAtom.mk BodyAtom.plate BodyAtom.bump BodyAtom.wide
  BodyAtom.site BodyAtom.small BodyAtom.seed from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
open private actual_uniformizing_continuousOn from
  KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalAxisNeighborhoodAtoms
universe u

/-- The literal three-part lift used by the fixed finite square partition. -/
def ActualAtomScalarLift
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (s : Completion.Surface disk) (v : Model 4 → ℝ) : Prop :=
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion nu C.chart
  ContDiffOn ℝ ∞ v U ∧
  (∀ (j : ℤ) z,z ∈ U → v (ASDAdjoint.deckCoordinates nu j z)=v z) ∧
  (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
    v z.val=phi (ASDAdjoint.coverPoint nu C.chart z))

/-- Exactly the first six `Good` clauses in the original universal atom
construction. The last original, oversized payload is not part of this
predicate. All fields remain the original `BodyAtom` fields. -/
def ActualAtomSixGood
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (z : Completion.Ambient disk)
    (a : BodyAtom (Completion.Ambient disk) (Completion.Surface disk)) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  z ∈ (BodyAtom.plate a) ∧
  (IsOpen (BodyAtom.plate a) ∧ ∀ p ∈ (BodyAtom.plate a),(BodyAtom.bump a) p=1) ∧
  (Continuous (BodyAtom.bump a) ∧ (∀ p,0 ≤ (BodyAtom.bump a) p) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (BodyAtom.bump a) p.val)) ∧
  (IsCompact (BodyAtom.wide a) ∧ ∀ p,p ∉ (BodyAtom.wide a) → (BodyAtom.bump a) p=0) ∧
  (∀ t : Completion.Surface disk,
    ActualAtomScalarLift S (fun p : P => (BodyAtom.bump a) p.val) t
      ((BodyAtom.bump a) ∘ ASDGeometry.uniformizingMap G nu (S.atlas.charts t).chart)) ∧
  (∀ t : Completion.Surface disk,(BodyAtom.site a)=some t →
    let U := ASDGeometry.uniformizingSource G nu (S.atlas.charts t).chart
    let F := ASDGeometry.uniformizingMap G nu (S.atlas.charts t).chart
    IsCompact (BodyAtom.small a) ∧ (BodyAtom.small a) ⊆ U ∧ (BodyAtom.wide a) ⊆ F '' (BodyAtom.small a) ∧
    ActualAtomScalarLift S (fun p : P => (BodyAtom.bump a) p.val) t (BodyAtom.seed a) ∧
    ContDiff ℝ ∞ (BodyAtom.seed a) ∧ tsupport (BodyAtom.seed a) ⊆ (BodyAtom.small a))

/-- Only the normalization and enlarged local ball needed after the actual
finite square normalization; no new geometric data are assumed. -/
def ActualAxisNeighborhoodAtomPayload
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (delta : ℝ)
    (W : Set (Completion.Ambient disk))
    (a : BodyAtom (Completion.Ambient disk) (Completion.Surface disk)) : Prop :=
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  ∃ (s : Completion.Surface disk) (gc : SmoothMetric (Model 4))
    (L : Model 4 ≃L[ℝ] Model 4) (Vsmall : Set (Model 4)),
    (BodyAtom.site a)=some s ∧ SameRetainedAxisNormalization S delta s gc L Vsmall ∧
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G nu C.chart
    let F := ASDGeometry.uniformizingMap G nu C.chart
    let center := C.chart.chart.symm (Completion.surfaceMap disk s)
    let back := fun x : Model 4 => L.symm (x-center)
    ∃ R : ℝ,0 < R ∧ Metric.closedBall center R ⊆ U ∧
      back '' Metric.closedBall center R ⊆ Vsmall ∧
      F '' Metric.closedBall center R ⊆ W ∧
      (BodyAtom.small a) ⊆ Metric.ball center R ∧ (BodyAtom.wide a) ⊆ F '' Metric.closedBall center R

/-- The original retained normalization supplies an actual atom in every
prescribed ambient neighborhood of its axis center. The finite partition's
small set is the support of the same new radial cutoff, while the enlarged
closed ball is retained separately and lies wholly in the neighborhood. -/
theorem same_retained_axis_normalization_supplies_its_actual_neighborhood_atom
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (delta : ℝ) (s : Completion.Surface disk) (gc : SmoothMetric (Model 4))
    (L : Model 4 ≃L[ℝ] Model 4) (Vsmall : Set (Model 4))
    (hNormalization : SameRetainedAxisNormalization S delta s gc L Vsmall) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (W : Set (Completion.Ambient disk)),IsOpen W → Completion.surfaceMap disk s ∈ W →
    ∃ a : BodyAtom (Completion.Ambient disk) (Completion.Surface disk),
      ActualAtomSixGood S (Completion.surfaceMap disk s) a ∧
      (BodyAtom.site a)=some s ∧ ActualAxisNeighborhoodAtomPayload S delta W a := by
  classical
  intro G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro W hW hCenterW
  let P := ASDGeometry.Complement G
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G nu C.chart
  let center := C.chart.chart.symm (Completion.surfaceMap disk s)
  let F := ASDGeometry.uniformizingMap G nu C.chart
  have compactPacketP08L152 :=
    same_retained_axis_normalization_supplies_an_actual_bump_in_every_ambient_neighborhood
      S hGeom delta s gc L Vsmall hNormalization W hW hCenterW
  -- BEGIN SAME_PACKET_CANDIDATE P08L152
  run_tac do
    let names : Array Lean.Name := #[`r, `R, `chi0, `eta, `Phi, `hr, `hrR, `hQ, `hQU, `hBackQ, `hFQ, `hChi, `hEta, `h01, `hBall, `hChiEta, `hEtaQ, `hChiQ, `hDeck, `hPhiContinuous, `hPhiCompact, `hPhiSupport, `hPhiNonnegative, `hPhiSmooth, `hPhiCover, `hPlateOpen, `hCenterPlate, `hPlateW, `hPlateOne, `hCell, `hCiPhysical, `hLifts]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP08L152).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P08L152_{i}"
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
  -- END SAME_PACKET_CANDIDATE P08L152
  let small : Set (Model 4) := tsupport chi0
  let wide : Set (Completion.Ambient disk) := F '' small
  let seed : Model 4 → ℝ := fun x => (chi0 x)^2
  let plate := F '' (U ∩ interior {x | chi0 x=1})
  let a : BodyAtom (Completion.Ambient disk) (Completion.Surface disk) :=
    @BodyAtom.mk (Completion.Ambient disk) (Completion.Surface disk)
      plate Phi wide (some s) small seed
  have hR : 0 < R := lt_trans hr hrR
  have hSmallQ : small ⊆ Metric.closedBall center R := hChiQ.trans interior_subset
  have hSmallCompact : IsCompact small :=
    hQ.of_isClosed_subset (isClosed_tsupport chi0) hSmallQ
  have hSmallU : small ⊆ U := hSmallQ.trans hQU
  have hSmallBall : small ⊆ Metric.ball center R := by
    change tsupport chi0 ⊆ interior (Metric.closedBall center R) at hChiQ
    rw [interior_closedBall center hR.ne'] at hChiQ
    exact hChiQ
  have hF : ContinuousOn F U := actual_uniformizing_continuousOn G nu C.chart
  have hWideCompact : IsCompact wide :=
    hSmallCompact.image_of_continuousOn (hF.mono hSmallU)
  have hWideQ : wide ⊆ F '' Metric.closedBall center R := Set.image_mono hSmallQ
  have hPhiZero (p : Completion.Ambient disk) (hp : p ∉ wide) : Phi p=0 :=
    image_eq_zero_of_notMem_tsupport (f := Phi) (fun h => hp (hPhiSupport h))
  have hSeed : ContDiff ℝ ∞ seed := hChi.pow 2
  have hSeedSupport : tsupport seed ⊆ small := by
    apply closure_minimal _ (isClosed_tsupport chi0)
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp only [seed,hzero,zero_pow (by decide : (2:ℕ) ≠ 0)])
  have hSeedLift : ActualAtomScalarLift S (fun p : P => Phi p.val) s seed := by
    refine ⟨hSeed.contDiffOn,?_,hCiPhysical⟩
    intro j x _
    change (chi0 (ASDAdjoint.deckCoordinates nu j x))^2=(chi0 x)^2
    rw [(hDeck j x).1]
  have hLiteralLift (t : Completion.Surface disk) :
      ActualAtomScalarLift S (fun p : P => Phi p.val) t
        (Phi ∘ ASDGeometry.uniformizingMap G nu (S.atlas.charts t).chart) := by
    let Ct := S.atlas.charts t
    let Ut := ASDGeometry.uniformizingSource G nu Ct.chart
    let Ft := ASDGeometry.uniformizingMap G nu Ct.chart
    have compactPacketP08L196 := hLifts t
    -- BEGIN SAME_PACKET_CANDIDATE P08L196
    run_tac do
      let names : Array Lean.Name := #[`ft, `hftSmooth, `hftNonnegative, `hftDeck, `hftRead, `hftAmbient]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP08L196).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"compact_tail_P08L196_{i}"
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
    -- END SAME_PACKET_CANDIDATE P08L196
    refine ⟨hftSmooth.congr (fun x hx => (hftAmbient hx).symm),?_,?_⟩
    · intro j x hx
      exact (hftAmbient (Ct.deck_source j x hx)).symm.trans
        ((hftDeck j x hx).trans (hftAmbient hx))
    · intro z
      exact (hftAmbient z.property.1).symm.trans (hftRead z)
  have hGood : ActualAtomSixGood S (Completion.surfaceMap disk s) a := by
    refine ⟨hCenterPlate,⟨hPlateOpen,hPlateOne⟩,
      ⟨hPhiContinuous,hPhiNonnegative,hPhiSmooth⟩,
      ⟨hWideCompact,hPhiZero⟩,hLiteralLift,?_⟩
    intro t hSite
    have ht : s=t := Option.some.inj hSite
    subst t
    exact ⟨hSmallCompact,hSmallU,Set.Subset.rfl,hSeedLift,hSeed,hSeedSupport⟩
  refine ⟨a,hGood,rfl,s,gc,L,Vsmall,rfl,hNormalization,R,hR,hQU,hBackQ,hFQ,
    hSmallBall,hWideQ⟩

/-- The actual finite normalization returns a literal smooth `ci` supported
in the atom's same small set. That exact output, together with the physical
support output, is the shared local native cell used by the reference gain. -/
theorem same_normalized_axis_atom_returns_its_given_actual_neighborhood_cell
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (delta : ℝ)
    (W : Set (Completion.Ambient disk))
    (a : BodyAtom (Completion.Ambient disk) (Completion.Surface disk))
    (hPayload : ActualAxisNeighborhoodAtomPayload S delta W a)
    (hSmall : IsCompact (BodyAtom.small a))
    (chi : ASDGeometry.Complement S.completion → ℝ)
    (hPhysicalSupport : tsupport chi ⊆
      (fun p : ASDGeometry.Complement S.completion => p.val) ⁻¹' (BodyAtom.wide a))
    (hNormalized : ∀ s : Completion.Surface disk,(BodyAtom.site a)=some s →
      ∃ ci : Model 4 → ℝ,ActualAtomScalarLift S chi s ci ∧
        ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ (BodyAtom.small a)) :
    ActualAxisLocalCell S delta W chi := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  rcases hPayload with ⟨s,gc,L,Vsmall,hSite,hNormalization,R,hR,hQU,hBackQ,hFQ,
    hSmallBall,hWideQ⟩
  have compactPacketP08L239 := hNormalized s hSite
  -- BEGIN SAME_PACKET_CANDIDATE P08L239
  let ci : Model 4 → ℝ := compactPacketP08L239.choose
  have hLift : ActualAtomScalarLift S chi s ci := compactPacketP08L239.choose_spec.1
  have hCi : ContDiff ℝ ∞ ci := compactPacketP08L239.choose_spec.2.1
  have hCiSmall : tsupport ci ⊆ (BodyAtom.small a) := compactPacketP08L239.choose_spec.2.2
  -- END SAME_PACKET_CANDIDATE P08L239
  have hCiCompact : HasCompactSupport ci :=
    hSmall.of_isClosed_subset (isClosed_tsupport ci) hCiSmall
  refine ⟨s,gc,L,Vsmall,hNormalization,R,hR,hQU,hBackQ,hFQ,ci,hCi,hCiCompact,
    hCiSmall.trans hSmallBall,hLift.2.1,hLift.2.2,?_⟩
  intro p hp
  exact hWideQ (hPhysicalSupport hp)

end Pro002V004.OriginalAxisNeighborhoodAtoms
end
end CompactLocalReferenceProofUnit4
