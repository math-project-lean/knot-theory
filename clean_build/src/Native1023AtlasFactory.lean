import Native1023DeckArrow
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1023
open Registry809 GG07Reentry998
universe u
/-- Mechanical CommonSchema0 binding. This is not a construction of the actual
cover: the canonical consumer must still produce its original chart family and coverage. -/
def native1023AtlasOfCharts {M:Type u} [TopologicalSpace M] {ι:Type u}
 (C:ι→Native949ChartData M)
 (covers:∀p:M,∃i x,x∈(C i).domain ∧ (C i).projection x=p) : NativeAtlasData M where
 dimension:=4
 Chart:=ι
 domain:=fun i=>(C i).domain
 domain_open:=fun i=>(C i).domain_open
 projection:=fun i=>(C i).projection
 projection_continuous:=fun i=>(C i).projection_continuous
 projection_open:=fun i=>(C i).projection_open
 covers:=covers
 order:=fun i=>(C i).order
 order_pos:=fun i=>(C i).order_pos
 deck:=fun i=>(C i).deck
 deck_mem:=fun i=>(C i).deck_mem
 deck_zero:=fun i=>(C i).deck_zero
 deck_add:=fun i=>(C i).deck_add
 deck_projection:=fun i=>(C i).deck_projection
 projection_fibres:=fun i=>(C i).projection_fibres
 deck_smooth:=fun i=>(C i).deck_smooth
 deckDerivative:=fun i=>(C i).deckDerivative
 deckDerivative_eq:=fun i=>(C i).deckDerivative_eq
 Arrow:=Native950Arrow (fun i=>(C i).domain) (fun i=>(C i).projection)
 sourceChart:=fun a=>a.sourceChart
 targetChart:=fun a=>a.targetChart
 arrowDomain:=fun a=>a.map.source
 arrowDomain_open:=fun a=>a.map.open_source
 arrowDomain_subset:=fun a=>a.source_subset
 arrow:=fun a=>a.map
 arrow_mem:=fun a _ h=>a.target_subset (a.map.map_source h)
 arrow_projection:=fun a=>a.projection_eq
 arrow_smooth:=fun a=>a.smooth
 derivative:=fun a=>a.derivative
 derivative_eq:=fun a=>a.derivative_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1023
