import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualTraceCharacter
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
open SourceCapBranchedTopology
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel SourceActualCapContractibleCharts
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open SourceCapPointMeridianCharacter SourcePositiveMeridianCharacter KnotHolonomy.Family.KnotComplement
open scoped Topology ContDiff
variable {a : axisPlane} {R : ℝ}
open GG20 GG24
open SourceNativeDiskPositiveLift GG19 GG21
def ordinaryNativeTrace (hn : 0<n) (v : punctBox (a:=a) (R:=R)) :
    _root_.Path (v.1,nativeDiskCover n R v.2) (v.1,nativeDiskCover n R v.2) := by
  refine ⟨⟨fun t=>(v.1,nativeDiskCover n R (nativeDiskPositiveLiftPath n v.2 t)),?_⟩,?_,?_⟩
  · exact continuous_const.prodMk ((nativeDiskCoverMap n R).continuous.comp (nativeDiskPositiveLiftPath n v.2).continuous)
  · change (v.1,nativeDiskCover n R (nativeDiskPositiveLiftPath n v.2 0))=_
    rw [(nativeDiskPositiveLiftPath n v.2).source]
  · change (v.1,nativeDiskCover n R (nativeDiskPositiveLiftPath n v.2 1))=_
    rw [(nativeDiskPositiveLiftPath n v.2).target,nativeDiskPositiveDeck_cover n hn]
include hn in
theorem actualOutgoingMeridianCharacterReadback (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ R : ℝ, 0<R ∧ ∃ k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d),
    ∃ H : C(punctBox (a:=a) (R:=R),SourceCapComplement x d),
    ∃ Q : C(punctBox (a:=a) (R:=R),Complement d.representative),
    (∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val ∧
      (Q q).val=(k (incDiskBox q)).1 ∧ originalCollarAmbient x d G true (k (incDiskBox q))=C.chart (origPunctPos q)) ∧
    ∀ (v : punctBox (a:=a) (R:=R)) (anchor : Circle) (D : GG19Data d.representative anchor),
      Multiplicative.toAdd (capLinkingCharacterAt x d _ (FundamentalGroup.fromPath ⟦capPositiveTrace x d n H hn v⟧))=
        actualLoopLinking d.representative anchor D ((ordinaryNativeTrace n hn v).map Q.continuous) := by
  obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C true a ha hp
  obtain ⟨H,hH⟩ := outgoingBoxProjection x d G k (fun q=>(hk q).2.2)
  obtain ⟨Q,hQ,eq⟩ := actualSeamTraceCharacter x d k H hH
  refine ⟨R,hR,k,H,Q,fun q=>⟨hH q,hQ q,(hk _).2.1⟩,?_⟩
  intro v anchor D
  rw [actualLoopLinking_eq_capInteger]
  exact congrArg Multiplicative.toAdd (eq _ (FundamentalGroup.fromPath ⟦ordinaryNativeTrace n hn v⟧))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingMeridianCharacterReadback
