import I13OriginalWeightedTransport

/-! The coefficient norm also gives the transported graphs their real
Hilbert structures. No analytic estimate or extra completion is needed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalWeightedTransport
open NativePositiveWeights

variable {X Y : Type*} (F : X → Y)

instance graphInnerProductSpace [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    InnerProductSpace ℝ (PairedGraph F) :=
  InnerProductSpace.induced (graphFirstLinearEquiv F)

instance graphCompleteSpace [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    CompleteSpace (PairedGraph F) :=
  (graphTransport F).symm.toIsometryEquiv.completeSpace

theorem graph_inner [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p q : PairedGraph F) : inner ℝ p q = inner ℝ p.val.1 q.val.1 := rfl

theorem graphTransport_inner [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u v : X) : inner ℝ (graphTransport F u) (graphTransport F v) = inner ℝ u v := rfl

end I13OriginalWeightedTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306
