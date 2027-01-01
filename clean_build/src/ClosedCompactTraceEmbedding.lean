import IncomingTraceInjectivityReceiver
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
theorem continuousInjective_compactPiece_closedEmbedding {P:Type u} {Z:Type v} [TopologicalSpace P]
    [TopologicalSpace Z] [T2Space Z] (T:P→Z) (ct:Continuous T) (it:Injective T)
    (C:Set P) (compact:IsCompact C): IsClosedEmbedding (fun c:C=>T c.val) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp compact
  exact (ct.comp continuous_subtype_val).isClosedEmbedding (it.comp Subtype.val_injective)
#print axioms continuousInjective_compactPiece_closedEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
