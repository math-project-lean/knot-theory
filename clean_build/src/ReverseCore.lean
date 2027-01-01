import FrameTransfer
import MixedLink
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


def Surgery.PureEstimate (T : Surgery A B Cap Cyl) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ a, (a.1 = 0 ∨ a.2 = 0) →
    ‖(Q).tgt (T.E a)‖ ^ 2 ≤ c * ‖(P).J ((P).src a)‖ * ‖B.J (B.src (T.U a).1)‖

def Surgery.TargetReverse (T : Surgery A B Cap Cyl) : Prop :=
  ∃ W : (κ' × (∀ s, K' s)) → κ × (∀ s, K s),
    (∀ a, W (T.V a) = a) ∧ (∀ b, T.V (W b) = b) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ b, ‖(P).tgt (W b)‖ ≤ c * ‖(Q).tgt b‖

theorem Surgery.from_reverse (T : Surgery A B Cap Cyl)
    (hU : comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src (T.U a))))
    (hV : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖(Q).tgt (T.V a)‖ ≤ c * ‖(P).tgt a‖)
    (hr : T.TargetReverse) (he : T.PureEstimate) : T.MixedBounds := by
  obtain ⟨W, hw, hw', c, hc, h⟩ := hr
  refine ⟨hU, comparable_two _ _ hV ⟨c,hc,?_⟩, ?_, he⟩
  · intro a
    simpa only [hw, LinearMap.comp_apply] using h (T.V a)
  · intro y
    apply closure_mono _ ((Q).target_dense y)
    rintro _ ⟨b,rfl⟩
    exact ⟨W b,congrArg (Q).tgt (hw' b)⟩

#print axioms Surgery.PureEstimate
#print axioms Surgery.TargetReverse
#print axioms Surgery.from_reverse
end Knot036.Excision
end
