import ReverseCore
import ThreeColumns
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1540000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision
open Piece

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'}
  {Cap : ∀ s, Piece (I s) (K s)} {Cyl : ∀ s, Piece (I' s) (K' s)}

local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl



theorem Surgery.by_columns (T : Surgery A B Cap Cyl)
    (ha : A.D.IsFredholm) (hb : B.D.IsFredholm) (hCompact : IsCompactOperator B.J)
    (hU : comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src (T.U a))))
    (hV : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖(Q).tgt (T.V a)‖ ≤ c * ‖(P).tgt a‖)
    (hr : T.TargetReverse) (he : T.SingleEstimate) (he' : ∀ i, T.Escapes i) :
    (∀ i, Function.Bijective (Cyl i).D ∧ (Cyl i).D.index = 0) ∧
    (∀ i, (Cap i).D.IsFredholm) ∧
    B.D.index = A.D.index + ((Cap false).D.index + (Cap true).D.index) := by
  obtain ⟨W, hw, hw', c, hc, h⟩ := hr
  refine T.reverse_single ha hb hCompact hU (comparable_two _ _ hV ⟨c,hc,?_⟩) ?_ he he'
  · intro a
    simpa only [hw, LinearMap.comp_apply] using h (T.V a)
  · intro y
    apply closure_mono _ ((Q).target_dense y)
    rintro _ ⟨b,rfl⟩
    exact ⟨W b,congrArg (Q).tgt (hw' b)⟩

#print axioms Surgery.by_columns
end Knot036.Excision
end
