import OriginalBeta809Open
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u
variable {M:Type u} [TopologicalSpace M]
namespace Native949ChartData
/-- Restrict the original chart over a genuine open subset of its physical base.
No replacement map, finite action, or saturation hypothesis is introduced. -/
def overOriginalOpen (C:Native949ChartData M) (V:Set M) (oV:IsOpen V) : Native949ChartData M where
 domain:=C.domain ∩ C.projection ⁻¹' V
 domain_open:=C.projection_continuous.isOpen_inter_preimage C.domain_open oV
 projection:=C.projection
 projection_continuous:=C.projection_continuous.mono inter_subset_left
 projection_open:=fun U oU hU=>C.projection_open U oU (hU.trans inter_subset_left)
 order:=C.order
 order_pos:=C.order_pos
 deck:=C.deck
 deck_mem:=by
  intro g x hx
  refine ⟨C.deck_mem g x hx.1,?_⟩
  change C.projection (C.deck g x)∈V
  rw [C.deck_projection g x hx.1]
  exact hx.2
 deck_zero:=fun x hx=>C.deck_zero x hx.1
 deck_add:=fun g h x hx=>C.deck_add g h x hx.1
 deck_projection:=fun g x hx=>C.deck_projection g x hx.1
 projection_fibres:=fun x y hx hy=>C.projection_fibres x y hx.1 hy.1
 deck_smooth:=fun g=>(C.deck_smooth g).mono inter_subset_left
 deckDerivative:=C.deckDerivative
 deckDerivative_eq:=by
  intro g x hx
  rw [fderivWithin_of_isOpen
   (C.projection_continuous.isOpen_inter_preimage C.domain_open oV) hx]
  rw [←fderivWithin_of_isOpen C.domain_open hx.1]
  exact C.deckDerivative_eq g x hx.1

theorem overOriginalOpen_image (C:Native949ChartData M) (V:Set M) (oV:IsOpen V) :
 (C.overOriginalOpen V oV).projection '' (C.overOriginalOpen V oV).domain = C.projection '' C.domain ∩ V := by
 ext y
 constructor
 · rintro ⟨x,⟨hx,hv⟩,rfl⟩
   exact ⟨⟨x,hx,rfl⟩,hv⟩
 · rintro ⟨⟨x,hx,rfl⟩,hv⟩
   exact ⟨x,⟨hx,hv⟩,rfl⟩
end Native949ChartData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
