import PD071056PairLimitZeros
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem pairLimitBoundary_of (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
    (p : SupportPairIndex Y U V)
    (x : AmbientDiagramStage Y (U ∪ V) q (supportPairUnion Y U V p)) :
    pairLimitBoundary Y U V q
      (Module.DirectLimit.of ℚ (SupportPairIndex Y U V)
        (fun p => AmbientDiagramStage Y (U ∪ V) q (supportPairUnion Y U V p))
        (pairUnionTransition Y U V q) p x) =
    Module.DirectLimit.of ℚ (SupportPairIndex Y U V)
      (fun p => AmbientDiagramStage Y (U ∩ V) (q+1) (supportPairInter Y U V p))
      (pairInterTransition Y U V (q+1)) p (pairBoundary Y U V q p x) := by
  exact Module.DirectLimit.map_apply_of (pairBoundary Y U V q) (pairBoundary_natural Y U V q) x
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
