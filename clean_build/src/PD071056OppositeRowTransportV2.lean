import PD071056SupportChainRow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

def oppositeRowTransport {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : Cᵒᵖ ⥤ D) [F.PreservesZeroMorphisms]
    {S T : ShortComplex C} (φ : S ⟶ T) : T.op.map F ⟶ S.op.map F :=
  ShortComplex.homMk (F.map φ.τ₃.op) (F.map φ.τ₂.op) (F.map φ.τ₁.op)
    ((F.map_comp φ.τ₃.op S.g.op).symm.trans
      ((congrArg (fun f => F.map f.op) φ.comm₂₃).symm.trans (F.map_comp T.g.op φ.τ₂.op)))
    ((F.map_comp φ.τ₂.op S.f.op).symm.trans
      ((congrArg (fun f => F.map f.op) φ.comm₁₂).symm.trans (F.map_comp T.f.op φ.τ₁.op)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
