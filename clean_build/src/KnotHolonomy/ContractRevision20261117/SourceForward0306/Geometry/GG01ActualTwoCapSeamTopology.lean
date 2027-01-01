import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualTwoCapSeamGraph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
open scoped Manifold Topology
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

instance actualTwoCapSeamGraphTopology : TopologicalSpace (ActualTwoCapSeamGraph x d G) := by
  unfold ActualTwoCapSeamGraph
  infer_instance

theorem actualTwoCapSeamParameter_continuous : Continuous (actualTwoCapSeamParameter x d G) :=
  (((actualTwoCapPoint_isOpenEmbedding x d).continuous).prodMk
    (actualTwoCapOriginalPoint_isOpenEmbedding x d G).continuous).subtype_mk _

theorem actualTwoCapSeamParameter_inverse_readback (z : ActualTwoCapSeamGraph x d G) :
    actualTwoCapPoint x d ((actualTwoCapSeamParameterEquiv x d G).symm z)=z.val.1 :=
  congrArg (fun z : ActualTwoCapSeamGraph x d G => z.val.1)
    ((actualTwoCapSeamParameterEquiv x d G).apply_symm_apply z)

def actualTwoCapSeamParameterHomeomorph :
    actualTwoCapParameters x d ≃ₜ ActualTwoCapSeamGraph x d G where
  toEquiv := actualTwoCapSeamParameterEquiv x d G
  continuous_toFun := actualTwoCapSeamParameter_continuous x d G
  continuous_invFun := by
    apply (actualTwoCapPoint_isOpenEmbedding x d).isEmbedding.isInducing.continuous_iff.mpr
    have he : actualTwoCapPoint x d ∘ (actualTwoCapSeamParameterEquiv x d G).symm =
        fun z : ActualTwoCapSeamGraph x d G => z.val.1 :=
      funext (actualTwoCapSeamParameter_inverse_readback x d G)
    change Continuous (actualTwoCapPoint x d ∘ (actualTwoCapSeamParameterEquiv x d G).symm)
    rw [he]
    exact continuous_fst.comp continuous_subtype_val
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualTwoCapSeamParameterHomeomorph
