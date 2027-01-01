import Outgoing809Derivative
import Mathlib.Data.ZMod.Basic
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u v w
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι:Type v} {M:Type w} {domain:ι→Set E} {projection:ι→E→M}

def native950DeckPartial {n:ℕ} (U:Set E) (op:IsOpen U) (deck:ZMod n→E→E)
 (mem:∀g x,x∈U→deck g x∈U) (zero:∀x∈U,deck 0 x=x)
 (add:∀g h x,x∈U→deck (g+h) x=deck g (deck h x))
 (smooth:∀g,ContDiffOn ℝ ∞ (deck g) U) (g:ZMod n) : OpenPartialHomeomorph E E where
 toPartialEquiv:={
  toFun:=deck g
  invFun:=deck (-g)
  source:=U
  target:=U
  map_source':=fun x hx=>mem g x hx
  map_target':=fun x hx=>mem (-g) x hx
  left_inv':=by
   intro x hx
   rw [←add (-g) g x hx,neg_add_cancel,zero x hx]
  right_inv':=by
   intro x hx
   rw [←add g (-g) x hx,add_neg_cancel,zero x hx] }
 open_source:=op
 open_target:=op
 continuousOn_toFun:=(smooth g).continuousOn
 continuousOn_invFun:=(smooth (-g)).continuousOn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
