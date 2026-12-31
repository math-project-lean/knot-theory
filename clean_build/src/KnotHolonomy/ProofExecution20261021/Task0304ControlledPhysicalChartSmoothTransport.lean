import KnotHolonomy.ProofExecution20261021.Task0304SameSigmaControlledPhysicalChart
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCoverOrdinaryManifold
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
open scoped Manifold ContDiff _root_.Topology
open Set Function
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting.SphereChart (E4)
set_option autoImplicit false
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport

-- Reuse the already proved transition theorem through ordinary theorem elaboration.
-- The defining module, private user name, theorem kind, and universe are checked.
run_cmd do
  let env ← Lean.getEnv
  let owner := `KnotHolonomy.ProofExecution20261021.Task0304PhysicalCoverOrdinaryManifold
  let user := `KnotHolonomy.ProofExecution20261021.Task0304PhysicalCoverOrdinaryManifold.physical_transition_contDiffAt
  let ownerIdx ← (env.getModuleIdx? owner).getDM
    (throwError "M141 smooth transport: defining module is absent: {owner}")
  let actualImport ← (env.header.modules[ownerIdx.toNat]?).getDM
    (throwError "M141 smooth transport: defining module index is out of range")
  unless actualImport.module == owner do
    throwError "M141 smooth transport: defining module/index disagreement"
  let matching : Array Lean.ConstantInfo := env.toKernelEnv.constants.fold
    (fun acc n ci =>
      if env.getModuleIdxFor? n == some ownerIdx && Lean.privateToUserName n == user then
        acc.push ci
      else acc) #[]
  unless matching.size == 1 do
    throwError "M141 smooth transport: expected unique original theorem; found {matching.size}"
  let ci ← (matching[0]?).getDM
    (throwError "M141 smooth transport: unique theorem disappeared")
  unless Lean.isPrivateName ci.name do
    throwError "M141 smooth transport: selected declaration is not private"
  match ci with
  | .thmInfo _ => pure ()
  | _ => throwError "M141 smooth transport: selected declaration is not a theorem"
  unless ci.levelParams == [`u] do
    throwError "M141 smooth transport: original theorem universe differs from the required singleton u"
  Lean.logInfo m!"M141_TRANSITION_REUSE owner={owner.toString} user={user.toString} kernel={ci.name.toString} levels=u"
  let oldId := Lean.mkCIdent ci.name
  let newId := Lean.mkIdent `existing_physical_transition_contDiffAt
  let aliasType ← `(term|
    ∀ {Sigma : Type*} [TopologicalSpace Sigma]
      (i : Sigma → E4) (c d : OpenPartialHomeomorph Sigma Plane)
      (hc : ∀ q ∈ c.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (c.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (c.symm z)) q))
      (hd : ∀ q ∈ d.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) q))
      {p : Plane} (hp : p ∈ (c.symm.trans d).source),
      ContDiffAt ℝ ∞ (c.symm.trans d) p)
  Lean.Elab.Command.elabCommand (← `(command|
    private theorem $newId:ident : $aliasType:term := by
      exact @$oldId:ident))

private theorem good_physical_chart_mem_maximalAtlas
    {Sigma : Type u} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    (i : Sigma → E4)
    (hAtlas : ∀ d ∈ atlas Plane Sigma, ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) q))
    (c : OpenPartialHomeomorph Sigma Plane)
    (hc : ∀ q ∈ c.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (c.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i (c.symm z)) q)) :
    c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
  have htransition (a b : OpenPartialHomeomorph Sigma Plane)
      (ha : ∀ q ∈ a.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (a.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (a.symm z)) q))
      (hb : ∀ q ∈ b.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (b.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (b.symm z)) q)) :
      a.symm.trans b ∈ contDiffGroupoid ∞ (𝓡 2) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · have hf : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
        intro q hq
        exact (existing_physical_transition_contDiffAt i a b ha hb hq).contDiffWithinAt
      simpa only [contDiffPregroupoid, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, comp_id, id_comp, preimage_id_eq,
        range_id, inter_univ, id_eq] using hf
    · have hr : ContDiffOn ℝ ∞ (a.symm.trans b).symm (a.symm.trans b).target := by
        intro q hq
        have hq' : q ∈ (b.symm.trans a).source := hq
        change ContDiffWithinAt ℝ ∞ (b.symm.trans a) (a.symm.trans b).target q
        exact (existing_physical_transition_contDiffAt i b a hb ha hq').contDiffWithinAt
      simpa only [contDiffPregroupoid, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, comp_id, id_comp, preimage_id_eq,
        range_id, inter_univ, id_eq] using hr
  change c ∈ (contDiffGroupoid ∞ (𝓡 2)).maximalAtlas Sigma
  apply _root_.mem_maximalAtlas_iff.mpr
  intro d hd
  exact ⟨htransition c d hc (hAtlas d hd), htransition d c (hAtlas d hd) hc⟩

/-- The given physical parameter chart is compatible with the already chosen
ordinary atlas on the same Sigma. Its coordinates and inverse are preserved. -/
theorem given_parameter_chart_on_same_physical_sigma_maximal
    (X : Type v) [TopologicalSpace X]
    (K : Set E4) [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{u} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (g : X → E4) (hmem : ∀ x : X, g x ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun x : X => (⟨g x, hmem x⟩ : ↥K)))
    (chi : OpenPartialHomeomorph X Plane)
    (hparam : ∀ q ∈ chi.target,
      ContDiffAt ℝ ∞ (fun z : Plane => g (chi.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => g (chi.symm z)) q))
    (p : X) :
    let Sigma : Type u := ULift.{u} ↥K
    let iSigma : Sigma → E4 := fun s => s.down.val
    ∃ chiSigma : OpenPartialHomeomorph Sigma Plane,
      chiSigma.target = chi.target ∧
      (∀ z : Plane, iSigma (chiSigma.symm z) = g (chi.symm z)) ∧
      (∀ x : X, x ∈ chi.source →
        (ULift.up (⟨g x, hmem x⟩ : ↥K) : Sigma) ∈ chiSigma.source ∧
        chiSigma (ULift.up (⟨g x, hmem x⟩ : ↥K) : Sigma) = chi x) ∧
      chiSigma ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
  obtain ⟨chiSigma, htarget, hinverse, hcoordinates⟩ :=
    Task0304SameSigmaControlledPhysicalChart.given_parameter_chart_on_same_physical_sigma
      X K g hmem hopen chi p
  have heq : (fun z : Plane => (chiSigma.symm z).down.val) =
      (fun z : Plane => g (chi.symm z)) := funext hinverse
  have hgood : ∀ q ∈ chiSigma.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (chiSigma.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (chiSigma.symm z).down.val) q) := by
    intro q hq
    rw [htarget] at hq
    rw [heq]
    exact hparam q hq
  exact ⟨chiSigma, htarget, hinverse, hcoordinates,
    good_physical_chart_mem_maximalAtlas (fun s : ULift.{u} ↥K => s.down.val)
      hAtlas chiSigma hgood⟩

end KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport
