import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingDeckReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceNativeDiskPositiveLift SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open SourceCapPositiveDeckMonodromy SourceCapPointMeridianCharacter
variable {a : axisPlane} {R : ℝ}
variable (H : C(Metric.ball a R × puncturedNativeDisk R,SourceCapComplement x d))
def capPositiveTrace (hn : 0<n) (v : Metric.ball a R × puncturedNativeDisk R) :
    _root_.Path (H (v.1,nativeDiskCover n R v.2)) (H (v.1,nativeDiskCover n R v.2)) := by
  refine ⟨⟨fun t=>H (v.1,nativeDiskCover n R (nativeDiskPositiveLiftPath n v.2 t)),?_⟩,?_,?_⟩
  · exact H.continuous.comp (continuous_const.prodMk ((nativeDiskCoverMap n R).continuous.comp (nativeDiskPositiveLiftPath n v.2).continuous))
  · change H (v.1,nativeDiskCover n R (nativeDiskPositiveLiftPath n v.2 0))=_
    rw [(nativeDiskPositiveLiftPath n v.2).source]
  · change H (v.1,nativeDiskCover n R (nativeDiskPositiveLiftPath n v.2 1))=_
    rw [(nativeDiskPositiveLiftPath n v.2).target,nativeDiskPositiveDeck_cover n hn]
#check @capPositiveTrace
include hn in
theorem outgoingPositiveSeed_of_actualLink (L : C(Metric.ball a R × puncturedNativeDisk R,CapCyclicComplementCover x d n))
    (post : ∀ q,capProj x d n (L q)=H (q.1,nativeDiskCover n R q.2)) (v : Metric.ball a R × puncturedNativeDisk R)
    (link : capLinkingCharacterAt x d _ (FundamentalGroup.fromPath ⟦capPositiveTrace x d n H hn v⟧)=Multiplicative.ofAdd 1) :
    L (origPositive n v)=capPositiveDeck x d n (L v) := by
  let b := H (v.1,nativeDiskCover n R v.2)
  let P := capPositiveTrace x d n H hn v
  let e : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨L v,post v⟩
  let t : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨L (origPositive n v),by
    change capProj x d n (L (origPositive n v))=b
    rw [post]; exact congrArg (fun w=>H (v.1,w)) (nativeDiskPositiveDeck_cover n hn R v.2)⟩
  let Q : Path e.val t.val := (nativeDiskPositiveLiftPath n v.2).map
    (L.continuous.comp (continuous_const.prodMk continuous_id))
  have mon : (capCyclicCoverProjection_isCovering x d n).monodromy ⟦P⟧ e=t := by
    apply (capCyclicCoverProjection_isCovering x d n).monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Q)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext; funext u
    exact post (v.1,nativeDiskPositiveLiftPath n v.2 u)
  have cal := capPositiveDeck_monodromy_of_linking_one x d n e (FundamentalGroup.fromPath ⟦P⟧) link
  exact congrArg Subtype.val (mon.symm.trans cal)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingPositiveSeed_of_actualLink
