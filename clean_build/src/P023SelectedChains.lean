import P023SelectedGeometry
import Lean.Meta.Tactic.Replace
import Lean.Meta.AppBuilder
import Lean.Util.FindExpr
import Lean.Meta.Tactic.Intro
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DR01

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open Set Function Filter Manifold Topology Bundle CategoryTheory
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Selected
open GC01 GC02 GC03 GC04 GC05 GC06 GC07 GC12 DR01 P013SmoothPrism P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "DF" => range (inclusion B true)
local notation "DI" => range (actualInteriorInclusion x d n hn)
local notation "IF" => modelWithCornersEuclideanHalfSpace 4

/-- Additional proved readbacks for the exact original DR01 selection.
The core is proved equal to actualGC12Selection below; the
boundary branch retains its actual selected b and H. -/
structure SelectionStorage (Core : Type*) (Interior : Core → Type*) (Boundary : Core → Prop) where
  core : Core
  interior : Interior core
  boundaryCharts : Boundary core

def SelectedInteriorProperty (core : ActualGC12Selection x d n hn) : Type :=
  ∀ (J : Set DF), J.Nonempty →
    ∀ (hJa : J ⊆ (↑core.labels : Set DF)) (p₀ : DF),
    p₀ ∈ J → p₀.val ∈ DI →
    ((⋂ p ∈ J, core.S p) ∩ DF).Nonempty →
    ActualLocalInteriorGeometry x d n hn
      (actualIntersectionOpen x d n hn core.S core.labels core.open_sets J hJa)

def SelectedBoundaryProperty (core : ActualGC12Selection x d n hn) : Prop :=
  ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑core.labels : Set DF))
    (hboundary : ∀ p ∈ J, p.val ∉ DI)
    (hnonempty : ((⋂ p ∈ J, core.S p) ∩ DF).Nonempty),
    let V := actualIntersectionOpen x d n hn core.S core.labels core.open_sets J hJa
    let A := core.localGeometry J hJ hJa hboundary hnonempty
    letI := capFilledChartedSpace x d n hn
    ChartPrismExtension IF (openIntoCap x d n V) A.homotopy.toContinuousMap

abbrev SelectedGeometry := SelectionStorage (ActualGC12Selection x d n hn)
  (SelectedInteriorProperty x d n hn) (SelectedBoundaryProperty x d n hn)

/-- Repeat the exact, complete original GC12 selector, retaining the
interior ball and geodesic facts and the exact boundary normal arc. No
selection from a weakened existential statement is made. -/
def expandGC12Selection
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (GC : GC12Data x d n hn gphysical) : SelectedGeometry x d n hn := by
  let W := actualGC01Data x d n hn
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := W.atlas
  let : IsManifold DoubleModel ∞ DM := (actualDoubleAtlasClasses W).1
  let : CompactSpace DM := (actualDoubleAtlasClasses W).2.1
  let : T2Space DM := (actualDoubleAtlasClasses W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  have h := GC.sameWitness
  dsimp only at h
  obtain ⟨C, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨γ, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨hdim, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨C', h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨hB, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hγzero, hrad, htarget, hread, hinv, hpull, hphys, h⟩
  obtain ⟨L₄, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨L, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hL, h⟩
  obtain ⟨S, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨a, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hballs, hcover, hgeo, hclip, hface, hQ, h⟩
  obtain ⟨P, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hPsupp, hPsum, hprzero, hlocal⟩
  let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
  let hS : ∀ p, IsOpen (S p) := fun p => (hballs p).2.1
  let localEnriched : ∀ (J : Set DF) (hJ : J.Nonempty)
      (hJa : J ⊆ (↑a : Set DF)) (hb : ∀ p ∈ J, p.val ∉ DI)
      (hW : ((⋂ p ∈ J, S p) ∩ DF).Nonempty),
      {A : ActualLocalContraction x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) //
        letI := capFilledChartedSpace x d n hn
        ChartPrismExtension IF
          (openIntoCap x d n (actualIntersectionOpen x d n hn S a hS J hJa))
          A.homotopy.toContinuousMap} := by
    intro J hJ hJa hboundary hnonempty
    have h := hlocal J hJ hJa hboundary hnonempty
    obtain ⟨x₀, h⟩ := Classical.indefiniteDescription _ h
    obtain ⟨p₀, h⟩ := Classical.indefiniteDescription _ h
    rcases h with ⟨hp₀, h⟩
    obtain ⟨b, h⟩ := Classical.indefiniteDescription _ h
    rcases h with ⟨hbvalue, h⟩
    obtain ⟨hb, h⟩ := Classical.indefiniteDescription _ h
    obtain ⟨D₀, h⟩ := Classical.indefiniteDescription _ h
    obtain ⟨B₀, h⟩ := Classical.indefiniteDescription _ h
    obtain ⟨r, h⟩ := Classical.indefiniteDescription _ h
    obtain ⟨w, h⟩ := Classical.indefiniteDescription _ h
    rcases h with ⟨hr, hw, hnormal, hfit, hballread, h⟩
    obtain ⟨H, h⟩ := Classical.indefiniteDescription _ h
    rcases h with ⟨hArc, hgeopath, hheight, h⟩
    obtain ⟨hpres, h⟩ := Classical.indefiniteDescription _ h
    rcases h with ⟨hfix, hrest⟩
    let V := actualIntersectionOpen x d n hn S a hS J hJa
    let Wset : Set DM := (⋂ p ∈ J, S p) ∩ DF
    let E := actualIntersectionHomeomorph x d n hn S a hS J hJa
    let e := ordinaryManifoldChart L₄ p₀.val
    have hE : ∀ y : V, (E y).val = inclusion B true y.val := fun _ => rfl
    have hball : Wset ⊆ e.chart.symm ''
        pathBall (nativeChartMatrix DoubleModel D.metric e.chart) e.chart.target
          (e.chart p₀.val) r := by
      rw [← hballread]
      intro y hy
      exact mem_iInter₂.mp hy.1 p₀ hp₀
    let A : ActualLocalContraction x d n hn V := by
      refine {
        point := E.symm b
        point_boundary := copyConjugateHomotopy_base_boundary x d n hn V Wset E hE b hb
        homotopy := copyConjugateHomotopy E b H
        preserves_boundary := copyConjugateHomotopy_preserves_actual_boundary
          x d n hn V Wset E hE b H hpres
        fixes_point := ?_
        ambient := actualFilledNormalArc x d n hn W D.metric e B₀ b.val V
        ambient_agrees := actualFilledNormalArc_agrees x d n hn W D.metric e B₀
          V Wset E hE b H hArc
        ambient_smooth := actualFilledNormalArc_contMDiffOn x d n hn W D.metric e
          D.metric_smooth D.metric_symm D.metric_pos B₀ hnormal hfit V Wset E hE b hball H hArc
      }
      intro t
      change E.symm (H (t, E (E.symm b))) = E.symm b
      rw [E.apply_symm_apply, hfix]
    refine ⟨A, ?_⟩
    exact normalArc_chartExtension x d n hn D.metric e D.metric_smooth
      D.metric_symm D.metric_pos B₀ hnormal hfit V Wset E hE b hball H hArc
  let G : ActualGC12Selection x d n hn := {
    S := S, labels := a, open_sets := hS, cover := hcover
    localGeometry := fun J hJ hJa hb hW => (localEnriched J hJ hJa hb hW).val }
  refine { core := G, interior := ?_, boundaryCharts := ?_ }
  · intro J hJ hJa p₀ hp₀ hpU hnonempty
    exact interiorGeometry_fromOriginalWitness x d n hn gphysical C hdim L₄ S a hS
      (fun p => (hballs p).1) hgeo (fun p hp => (hclip p hp).1)
      J hJ hJa p₀ hp₀ hpU hnonempty
  · intro J hJ hJa hboundary hnonempty
    exact (localEnriched J hJ hJa hboundary hnonempty).property

/-- Synchronized elimination of the identical original chosen subtype. -/
private theorem sameSubtypeBranch {α : Sort*} {p : α → Prop} {β γ ρ : Sort*}
    {f : β → ρ} {g : γ → ρ} {v : Subtype p}
    {l : (a : α) → p a → β} {r : (a : α) → p a → γ}
    (step : ∀ a ha, f (l a ha) = g (r a ha)) :
    f (Subtype.casesOn (motive := fun _ => β) v l) =
      g (Subtype.casesOn (motive := fun _ => γ) v r) := by
  cases v with
  | mk a ha => exact step a ha

private theorem sameAndBranch {p q : Prop} {β γ ρ : Sort*}
    {f : β → ρ} {g : γ → ρ} {v : p ∧ q}
    {l : p → q → β} {r : p → q → γ}
    (step : ∀ hp hq, f (l hp hq) = g (r hp hq)) :
    f (And.casesOn (motive := fun _ => β) v l) =
      g (And.casesOn (motive := fun _ => γ) v r) := by
  cases v with
  | intro hp hq => exact step hp hq

private theorem sameClosedProof {φ : Prop} (left right : φ) : left = right :=
  Subsingleton.elim left right

private theorem selectionCore_ext {M : Type*} [TopologicalSpace M] {filled interior : Set M}
    {Local : (S : filled → Set M) → (labels : Finset filled) → (∀ p, IsOpen (S p)) →
      (J : Set filled) → J ⊆ (↑labels : Set filled) → Type*}
    (left right : GC12GeometrySelectionCore filled interior Local)
    (hS : left.S = right.S) (ha : left.labels = right.labels)
    (hL : HEq left.localGeometry right.localGeometry) : left = right := by
  cases left
  cases right
  cases hS
  cases ha
  cases hL
  rfl

-- Only beta/zeta at the current spine head. Never descend into a choice predicate.
private def headExact (fuel : Nat) (initial : Lean.Expr) : Lean.Expr :=
  (List.range fuel).foldl (fun e _ =>
    match e.headBeta.consumeMData with
    | .letE _ _ val body _ => body.instantiate1 val
    | other => other) initial

private def splitSelectedSpine (projected : Bool) (field : Lean.Expr) :
    Lean.MetaM (Lean.Expr × (Lean.Expr → Lean.Expr)) := do
  let field := headExact 64 field
  if projected then
    match field with
    | .app f r => pure (headExact 64 r, fun t => .app f t)
    | .proj name i r => pure (headExact 64 r, fun t => .proj name i t)
    | _ => throwError "P023_CORE: expected an original record projection"
  else
    pure (field, id)

private def spineOutput (motive : Lean.Expr) : Lean.MetaM Lean.Expr := do
  match motive.consumeMData with
  | .lam _ _ body _ =>
    if body.hasLooseBVars then throwError "P023_CORE: dependent spine motive"
    pure body
  | _ => throwError "P023_CORE: expected motive lambda"

private def synchronizeSpines (count : Nat) (initial : Lean.MVarId) :
    Lean.MetaM (List Lean.MVarId) := do
  let mut current := initial
  for cut in [:count] do
    current ← current.withContext do
      let target ← current.getType
      let ea := target.getAppArgs
      unless target.getAppFn.isConstOf `Eq && ea.size == 3 do
        throwError "P023_CORE {cut}: expected equality"
      let (lRec,lProj) ← splitSelectedSpine true ea[1]!
      let (rRec,rProj) ← splitSelectedSpine false ea[2]!
      let ls := lRec.getAppArgs
      let rs := rRec.getAppArgs
      let sub := lRec.getAppFn.isConstOf `Subtype.casesOn
      let conj := lRec.getAppFn.isConstOf `And.casesOn
      unless (sub || conj) && ls.size == 5 do
        throwError "P023_CORE {cut}: left head is {lRec.getAppFn} with {ls.size} arguments"
      unless rRec.getAppFn == lRec.getAppFn && rs.size == 5 do
        throwError "P023_CORE {cut}: right recursor differs: {rRec.getAppFn}"
      unless ls[3]! == rs[3]! do
        unless ← Lean.Meta.isDefEq ls[3]! rs[3]! do
          throwError "P023_CORE {cut}: original choice majors differ"
      let lOut ← spineOutput ls[2]!
      let rOut ← spineOutput rs[2]!
      let f := Lean.mkLambda `z .default lOut (lProj (Lean.mkBVar 0))
      let g := Lean.mkLambda `z .default rOut (rProj (Lean.mkBVar 0))
      let theoremName := if sub then ``sameSubtypeBranch else ``sameAndBranch
      let applied ← Lean.Meta.mkAppOptM theoremName #[
        some ls[0]!, some ls[1]!, some lOut, some rOut, some ea[0]!,
        some f, some g, some ls[3]!, some ls[4]!, some rs[4]!]
      let .forallE _ stepType _ _ := (← Lean.Meta.inferType applied).consumeMData
        | throwError "P023_CORE {cut}: expected a concrete branch premise"
      let step ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar stepType
      let proof := Lean.mkApp applied step
      current.assign proof
      let (_,next) ← step.mvarId!.introN 2
      Lean.logInfo m!"P023_CORE_SYNCHRONIZED_CUT {cut}"
      pure next
  pure [current]

/-- Exact identity of the full original core, proved by synchronized
elimination of its unchanged original choices. This is a propositional
readback, not a claim that projection commutes definitionally with recursors. -/
theorem expandGC12Selection_core
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (GC : GC12Data x d n hn gphysical) :
    (expandGC12Selection x d n hn gphysical GC).core =
      actualGC12Selection x d n hn gphysical GC := by
  delta expandGC12Selection actualGC12Selection
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun initial => do
      let target ← initial.getType
      let ea := target.getAppArgs
      let (left,project) ← splitSelectedSpine true ea[1]!
      let (right,_) ← splitSelectedSpine false ea[2]!
      let nextTarget := Lean.mkApp3 target.getAppFn ea[0]! (project left) right
      let next ← initial.replaceTargetDefEq nextTarget
      pure [next]
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun initial => do
      let target ← initial.getType
      let ea := target.getAppArgs
      let (left,_) ← splitSelectedSpine true ea[1]!
      let (right,_) ← splitSelectedSpine false ea[2]!
      let lm := left.getAppArgs[3]!
      let rm := right.getAppArgs[3]!
      let mut current := initial
      for ri in List.range 48 do
        let rName := Lean.Name.str ``DR01.actualGC12Selection s!"_proof_{ri}"
        if let some rAtom := rm.find? (fun e => e.isConstOf rName) then
          let rp ← current.withContext (Lean.Meta.inferType rAtom)
          for li in List.range 48 do
            let lName := Lean.Name.str ``expandGC12Selection s!"_proof_{li}"
            if let some lAtom := lm.find? (fun e => e.isConstOf lName) then
              let lp ← current.withContext (Lean.Meta.inferType lAtom)
              if lp == rp then
                current ← current.withContext do
                  let atom ← Lean.Meta.mkAppM ``sameClosedProof #[lAtom,rAtom]
                  let goalType ← current.getType
                  let ga := goalType.getAppArgs
                  let replaceRight := fun replacement =>
                    Lean.mkApp3 goalType.getAppFn ga[0]! ga[1]!
                      (ga[2]!.replace (fun e => if e == rAtom then some replacement else none))
                  let nextType := replaceRight lAtom
                  if nextType == goalType then pure current
                  else
                    let motive ← Lean.Meta.withLocalDeclD `proofAtom lp fun h =>
                      Lean.Meta.mkLambdaFVars #[h] (replaceRight h)
                    let eq ← Lean.Meta.mkAppM ``congrArg #[motive,atom]
                    let next ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar nextType
                    current.assign (Lean.mkAppN (Lean.mkConst ``Eq.mp [.zero])
                      #[nextType,goalType,eq,next])
                    Lean.logInfo m!"P023_CORE_PROOF_ATOM {ri} TO {li}"
                    pure next.mvarId!
                break
      pure [current]
  run_tac Lean.Elab.Tactic.liftMetaTactic (synchronizeSpines 27)
  apply selectionCore_ext
  · rfl
  · rfl
  · apply heq_of_eq
    funext J hJ hJa hb hW
    dsimp only

/-- Literal filled-boundary face on the same open carrier. -/
def openFace (V : TopologicalSpace.Opens F) : Set V := {y | y.val ∈ B}

def boundaryFaceLaw (V : TopologicalSpace.Opens F)
    (A : ActualLocalContraction x d n hn V) :
    ∀ (t : unitInterval) (y : V), y ∈ openFace x d n hn V →
      A.homotopy (t,y) ∈ openFace x d n hn V :=
  fun t y hy => A.preserves_boundary (t,y) hy

theorem boundaryCertificate (V : TopologicalSpace.Opens F)
    (A : ActualLocalContraction x d n hn V)
    (he : letI := capFilledChartedSpace x d n hn
      ChartPrismExtension IF (openIntoCap x d n V) A.homotopy.toContinuousMap) :
    P013Local.BoundaryCertificate x d n hn (openFace x d n hn V)
      (openIntoCap x d n V) A.point A.homotopy (boundaryFaceLaw x d n hn V A)
      A.point_boundary :=
  P013Local.boundaryCertificate x d n hn (openFace x d n hn V)
    (openIntoCap x d n V) A.point A.homotopy (boundaryFaceLaw x d n hn V A)
    he A.point_boundary

def interiorFaceLaw (V : TopologicalSpace.Opens F)
    (A : ActualLocalInteriorGeometry x d n hn V) :
    ∀ (t : unitInterval) (y : V), y ∈ openFace x d n hn V →
      A.homotopy (t,y) ∈ openFace x d n hn V := by
  intro t y hy
  have h : y ∈ ({z : V | z.val ∈ B} : Set V) := hy
  rw [A.boundary_empty] at h
  exact h.elim

theorem interiorCertificate (V : TopologicalSpace.Opens F)
    (A : ActualLocalInteriorGeometry x d n hn V) :
    P013Local.Certificate x d n hn (openFace x d n hn V)
      (openIntoCap x d n V) A.point A.homotopy (interiorFaceLaw x d n hn V A) :=
  P013Local.certificate x d n hn (openFace x d n hn V)
    (openIntoCap x d n V) A.point A.homotopy (interiorFaceLaw x d n hn V A)
    A.chartExtension

#print axioms expandGC12Selection
#print axioms expandGC12Selection_core
#print axioms boundaryCertificate
#print axioms interiorCertificate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Selected
