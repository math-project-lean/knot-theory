import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22FilledBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualFilledBoundaryEquiv_inverse_continuous (n : ℕ) :
    Continuous (actualFilledBoundaryEquiv x d n).symm := by
  let e := actualFilledBoundaryEquiv x d n
  have hf : (fun a : ActualFilledPuncturedBoundary x d n =>
      capCoverInclusion x d n (e.symm a).val.1) = fun a => a.val.1 := by
    funext a
    exact congrArg (fun b : ActualFilledPuncturedBoundary x d n => b.val.1) (e.apply_symm_apply a)
  have hs : (fun a : ActualFilledPuncturedBoundary x d n =>
      (e.symm a).val.2) = fun a => a.val.2 := by
    funext a
    exact congrArg (fun b : ActualFilledPuncturedBoundary x d n => b.val.2) (e.apply_symm_apply a)
  have hc : Continuous (fun a : ActualFilledPuncturedBoundary x d n => (e.symm a).val.1) := by
    apply (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun a : ActualFilledPuncturedBoundary x d n =>
      capCoverInclusion x d n (e.symm a).val.1)
    rw [hf]
    exact continuous_fst.comp continuous_subtype_val
  have hd : Continuous (fun a : ActualFilledPuncturedBoundary x d n => (e.symm a).val.2) := by
    rw [hs]
    exact continuous_snd.comp continuous_subtype_val
  exact (hc.prodMk hd).subtype_mk _

def actualFilledBoundaryHomeomorph (n : ℕ) :
    ActualBoundaryCover x d n ≃ₜ ActualFilledPuncturedBoundary x d n where
  toEquiv := actualFilledBoundaryEquiv x d n
  continuous_toFun := (actualBoundaryIntoFilled x d n).continuous
  continuous_invFun := actualFilledBoundaryEquiv_inverse_continuous x d n

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualFilledBoundaryHomeomorph
