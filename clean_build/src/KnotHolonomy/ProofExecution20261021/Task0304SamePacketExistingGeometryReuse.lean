import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover

/-! Ordinary theorem aliases of existing owner-verified proof constants.
Lean command elaboration is supplied by the frozen validation recipe.
No original proof body or producer source is changed. This source is uncompiled. -/
noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse
open Set Function _root_.Topology Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open KnotHolonomy.Dots.SharedGeometry

run_cmd do
  let env ← Lean.getEnv
  let requested : Array (Lean.Name × Lean.Name) := #[
    (`KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover, `KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover.literal_interior_cover),
    (`KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover, `KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover.same_cut_inverse_capture)
  ]
  let mut indexed : Array (Lean.ModuleIdx × Lean.Name) := #[]
  for (owner, user) in requested do
    let ownerIdx ← (env.getModuleIdx? owner).getDM
      (throwError "M131 reuse: imported defining module is absent: {owner}")
    let actualImport ← (env.header.modules[ownerIdx.toNat]?).getDM
      (throwError "M131 reuse: defining module index is out of range: {owner}")
    unless actualImport.module == owner do
      throwError "M131 reuse: defining module/index disagreement: {owner}"
    indexed := indexed.push (ownerIdx, user)
  let candidates : Array Lean.ConstantInfo := env.toKernelEnv.constants.fold
    (fun acc n ci =>
      if indexed.any (fun target =>
          env.getModuleIdxFor? n == some target.1 &&
            Lean.privateToUserName n == target.2) then
        acc.push ci
      else acc) #[]
  let mut actualNames : Array Lean.Name := #[]
  for (ownerIdx, user) in indexed do
    let matchingDecls := candidates.filter (fun ci =>
      env.getModuleIdxFor? ci.name == some ownerIdx &&
        Lean.privateToUserName ci.name == user)
    unless matchingDecls.size == 1 do
      throwError "M131 reuse: expected exactly one defining-module theorem for {user}; found {matchingDecls.size}"
    let ci ← (matchingDecls[0]?).getDM
      (throwError "M131 reuse: unique theorem disappeared for {user}")
    unless Lean.isPrivateName ci.name do
      throwError "M131 reuse: selected declaration is not the original private theorem: {user}"
    match ci with
    | .thmInfo _ => pure ()
    | _ => throwError "M131 reuse: selected declaration is not a theorem: {user}"
    actualNames := actualNames.push ci.name
    Lean.logInfo m!"M131_REUSE_SELECTED user={user.toString} kernel={ci.name.toString}"
  let oldName0 ← (actualNames[0]?).getDM
    (throwError "M131 reuse: selected name 0 is absent")
  let oldId0 := Lean.mkCIdent oldName0
  let newId0 := Lean.mkIdent `same_packet_literal_interior_cover
  let aliasType0 ← `(term|
    ∀{X Y P Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (fx : X → ℝ) (fy : Y → ℝ) (cx cy : ℝ)
    (i : X → E4) (j : Y → E4)
    (F : Circle × ↥(Icc (-1 : ℝ) 1) → E4) (GS : Q → E4) (GF : P → E4)
    (hi : _root_.Topology.IsEmbedding i) (hj : _root_.Topology.IsEmbedding j)
    (hF : _root_.Topology.IsEmbedding F)
    (hci : IsClosed (i '' {x | fx x ≤ cx}))
    (hcj : IsClosed (j '' {y | fy y ≤ cy})) (hcF : IsClosed (range F))
    (hdis : Disjoint (i '' {x | fx x ≤ cx}) (j '' {y | fy y ≤ cy}))
    (hFx : ∀ p x, F p = i x → p.2.val = 1 ∧ fx x = cx)
    (hFy : ∀ p y, F p = j y → p.2.val = -1 ∧ fy y = cy)
    (cutF : ∀ x, fx x = cx → i x ∈ range GF ∧ i x ∈ range F)
    (cutS : ∀ y, fy y = cy → j y ∈ range GS ∧ j y ∈ range F)
    (endF : ∀ p : Circle × ↥(Icc (-1 : ℝ) 1), p.2.val = 1 → F p ∈ range GF ∧ F p ∈ i '' {x | fx x ≤ cx})
    (endS : ∀ p : Circle × ↥(Icc (-1 : ℝ) 1), p.2.val = -1 → F p ∈ range GS ∧ F p ∈ j '' {y | fy y ≤ cy})
    (hmemS : ∀ p, GS p ∈ (i '' {x | fx x ≤ cx} ∪ range F) ∪ j '' {y | fy y ≤ cy})
    (hmemF : ∀ p, GF p ∈ (i '' {x | fx x ≤ cx} ∪ range F) ∪ j '' {y | fy y ≤ cy}) ,
    let RF := {x | fx x ≤ cx}
    let RS := {y | fy y ≤ cy}
    let K := (i '' RF ∪ range F) ∪ j '' RS
    let FI := {x | fx x < cx}
    let SI := {y | fy y < cy}
    let AI := {p : Circle × ↥(Icc (-1 : ℝ) 1) | -1 < p.2.val ∧ p.2.val < 1}
    let jS : Q → ↥K := fun p => ⟨GS p, hmemS p⟩
    let jF : P → ↥K := fun p => ⟨GF p, hmemF p⟩
    ∃ hFI : ∀ p : ↥FI, i p.val ∈ K,
    ∃ hSI : ∀ p : ↥SI, j p.val ∈ K,
    ∃ hAI : ∀ p : ↥AI, F p.val ∈ K,
    let jFI : ↥FI → ↥K := fun p => ⟨i p.val, hFI p⟩
    let jSI : ↥SI → ↥K := fun p => ⟨j p.val, hSI p⟩
    let jAI : ↥AI → ↥K := fun p => ⟨F p.val, hAI p⟩
    _root_.Topology.IsOpenEmbedding jFI ∧ _root_.Topology.IsOpenEmbedding jSI ∧
    _root_.Topology.IsOpenEmbedding jAI ∧
    ((range jS ∪ range jF) ∪ ((range jFI ∪ range jSI) ∪ range jAI)) = univ)
  Lean.Elab.Command.elabCommand (← `(command|
    theorem $newId0:ident : $aliasType0:term := by
      exact @$oldId0:ident))
  let oldName1 ← (actualNames[1]?).getDM
    (throwError "M131 reuse: selected name 1 is absent")
  let oldId1 := Lean.mkCIdent oldName1
  let newId1 := Lean.mkIdent `same_packet_same_cut_inverse_capture
  let aliasType1 ← `(term|
    ∀{X Z : Type*} (f : X → ℝ) (a eta0 eta : ℝ)
    (heta0 : 0 < eta0) (heta : 0 < eta)
    (D : (Circle × ↥(Ioo (-eta0) eta0)) ≃
      {x : X // |(1 - f x) - a| < eta0})
    (hvalue : ∀ q, f (D q).val = 1 - (a + q.2.val))
    (lift : ↥(Ioo (-eta) eta) → ↥(Ioo (-eta0) eta0))
    (hlift : ∀ s, (lift s).val = s.val)
    (i : X → Z) (G : Circle × ↥(Ioo (-eta) eta) → Z)
    (F : Circle × ↥(Icc (-1 : ℝ) 1) → Z)
    (hret : ∀ p : Circle × ↥(Ioo (-eta) eta), 0 ≤ p.2.val → G p = i (D (p.1, lift p.2)).val)
    (hann : ∀ p : Circle × ↥(Ioo (-eta) eta), p.2.val ≤ 0 → ∃ r, G p = F (p.1, r)) ,
    ∀ x, f x = 1 - a → i x ∈ range G ∧ i x ∈ range F)
  Lean.Elab.Command.elabCommand (← `(command|
    theorem $newId1:ident : $aliasType1:term := by
      exact @$oldId1:ident))

end KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse
