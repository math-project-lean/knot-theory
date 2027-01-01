import Incoming712CutoffEndpoints
import OriginalLegFamily
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
abbrev incomingCoordPiece (c : ℝ→incomingCapBall) (t : ℝ) : AxisNormalBox :=
  incomingOrderedBlockEquiv.symm (c t).val
theorem incomingCoordPiece_back (c : ℝ→incomingCapBall) (t:ℝ) :
    incomingOrderedBlockF (incomingCoordPiece c t)=(c t).val :=
  incomingOrderedBlockEquiv.apply_symm_apply _
theorem incomingCoordPiece_smooth (c : ℝ→incomingCapBall) (t : ℝ)
    (sm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 c t) :
    ContDiffAt ℝ 1 (incomingCoordPiece c) t := by
  have valSm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 (fun s=>(c s).val) t :=
    contMDiff_subtype_val.contMDiffAt.comp t sm
  exact incomingOrderedBlockEquiv.symm.toContinuousLinearMap.contDiff.contDiffAt.comp t valSm.contDiffAt
theorem incomingCoordPiece_actualCost (center : incomingCapBall)
    (G : ∀ x : incomingCapBall,TangentSpace 𝓘(ℝ,E4) x →L[ℝ] TangentSpace 𝓘(ℝ,E4) x →L[ℝ] ℝ)
    (c : ℝ→incomingCapBall) :
    let I:=𝓘(ℝ,E4)
    let e:=(openInclusionPartialDiffeomorph I incomingCapBall center).toPartialEquiv
    physicalChartLength I G e (fun t=>incomingOrderedBlockF (incomingCoordPiece c t))=originalLegLen I G c := by
  dsimp only
  unfold physicalChartLength originalLegLen
  have eq : (fun t=>(openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center).toPartialEquiv.symm
      (incomingOrderedBlockF (incomingCoordPiece c t)))=c := by
    funext t
    rw [incomingCoordPiece_back]
    exact openInclusionPartialDiffeomorph_inverse _ _ _ _
  rw [eq]
theorem incomingShiftedActualLeg (center : incomingCapBall)
    (G : ∀ x : incomingCapBall,TangentSpace 𝓘(ℝ,E4) x →L[ℝ] TangentSpace 𝓘(ℝ,E4) x →L[ℝ] ℝ)
    (c : ℝ→incomingCapBall) (sm : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 c t)
    (w : AxisNormalPlane)
    (tube : ∀ t,incomingOrderedBlockF (rawPieceCutoff (incomingCoordPiece c) t)+normalOffset incomingOrderedBlockF w∈(incomingCapBall:Set E4))
    (avoid : ∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate
      (incomingOrderedBlockF (rawPieceCutoff (incomingCoordPiece c) t)+normalOffset incomingOrderedBlockF w)≠0) :
    let I:=𝓘(ℝ,E4)
    let e:=(openInclusionPartialDiffeomorph I incomingCapBall center).toPartialEquiv
    let F:=incomingOrderedBlockF
    let f:=(fun x:incomingCapBall=>e.symm (x.val+normalOffset F w))
    ambientPathLength I G (incomingCapDivisorᶜ) (f (c 0)) (f (c 1))
      (shiftedCost I G e F (rawPieceCutoff (incomingCoordPiece c)) w) := by
  let I := 𝓘(ℝ,E4)
  let e := openInclusionPartialDiffeomorph I incomingCapBall center
  let F := incomingOrderedBlockF
  let co := fun t=>F (rawPieceCutoff (incomingCoordPiece c) t)+normalOffset F w
  let γ := fun t=>e.toPartialEquiv.symm (co t)
  have tar : e.toPartialEquiv.target=(incomingCapBall : Set E4) := openInclusionPartialDiffeomorph_target I incomingCapBall center
  have reg : ContDiff ℝ 1 co := (F.contDiff.comp (rawPieceCutoff_global _ (fun t h=>incomingCoordPiece_smooth c t (sm t h)))).add contDiff_const
  have ct (t:ℝ) : co t∈e.toPartialEquiv.target := tar.symm ▸ tube t
  have cγ (t:ℝ) : ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ t := by
    have oc : IsOpen e.toPartialEquiv.target := by rw [tar]; exact incomingCapBall.isOpen
    exact (((e.contMDiffOn_invFun _ (ct t)).contMDiffAt (oc.mem_nhds (ct t))).of_le (by simp : (1:ℕ∞ω)≤∞)).comp t reg.contDiffAt.contMDiffAt
  have inside : MapsTo γ (Icc (0:ℝ) 1) (incomingCapDivisorᶜ) := by
    intro t ht
    have v : (γ t).val=co t := e.toPartialEquiv.right_inv (ct t)
    change γ t∉incomingCapDivisor
    rw [originalIncomingBall_axis_iff,v]
    exact avoid t ht
  have jo := ambientPathLength.leg (I:=I) (G:=G) γ (fun t _=>cγ t) inside
  have a0 : co 0=(c 0).val+normalOffset F w := by
    dsimp only [co];rw [(rawPieceCutoff_endpoints _).1,incomingCoordPiece_back]
  have a1 : co 1=(c 1).val+normalOffset F w := by
    dsimp only [co];rw [(rawPieceCutoff_endpoints _).2,incomingCoordPiece_back]
  change ambientPathLength I G _ (e.toPartialEquiv.symm _) (e.toPartialEquiv.symm _) _
  rw [←a0,←a1]
  exact jo
#print axioms incomingShiftedActualLeg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
