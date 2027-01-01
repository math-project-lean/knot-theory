import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingWholeLift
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
def origPositive {a : axisPlane} {R : ℝ} (q : Metric.ball a R × puncturedNativeDisk R) :
    Metric.ball a R × puncturedNativeDisk R := (q.1,nativeDiskPositiveDeck n R q.2)
include hn in
theorem outgoingGlobalDeck_iff_seed (a : axisPlane) (R : ℝ)
    (k : C(Metric.ball a R × fullDisk R,UnitS3 × capAttachmentTimeOpen x d))
    (L : C(Metric.ball a R × puncturedNativeDisk R,CapCyclicComplementCover x d n))
    (post : ∀ q,(capProj x d n (L q)).val.val=(capAttachmentCapPoint x d (k (boxPower n (incDiskBox q)))).val)
    (v : Metric.ball a R × puncturedNativeDisk R) :
    (∀ q,L (origPositive n q)=capPositiveDeck x d n (L q)) ↔
      L (origPositive n v)=capPositiveDeck x d n (L v) := by
  refine ⟨fun h=>h v,?_⟩; intro h
  have ep (q : Metric.ball a R × puncturedNativeDisk R) : boxPower n (incDiskBox (origPositive n q))=boxPower n (incDiskBox q) :=
    Prod.ext rfl (Subtype.ext (congrArg (fun z : puncturedNativeDisk R=>z.val) (nativeDiskPositiveDeck_cover n hn R q.2)))
  have ec (q) : capCyclicCoverProjection x d n (L (origPositive n q))=capCyclicCoverProjection x d n (capPositiveDeck x d n (L q)) := by
    rw [capPositiveDeck_projection]; apply Subtype.ext; apply Subtype.ext
    change (capProj x d n (L (origPositive n q))).val.val=(capProj x d n (L q)).val.val
    rw [post,post,ep]
  letI : PreconnectedSpace (Metric.ball a R) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
  letI := nativeDisk_pathConnected v.2
  have cp : Continuous (origPositive n (a:=a) (R:=R)) := continuous_fst.prodMk ((nativeDiskPositiveDeck n R).continuous.comp continuous_snd)
  exact congrFun ((capCyclicCoverProjection_isCovering x d n).eq_of_comp_eq (L.continuous.comp cp)
    ((capPositiveDeck x d n).continuous.comp L.continuous) (funext ec) v h)
open SourceActualCapPositiveMeridian SourceActualCapMeridianClock SourceSubgroupFiberCoordinates SourceSubgroupDeck SourceActualCapComplementLocalTopology
local instance : LocallyPathConnectedSpace (SourceCapComplement x d) := sourceCapComplement_locallyPathConnected x d
local instance : TauCeti.SemilocallySimplyConnectedSpace (SourceCapComplement x d) := capComplement_semilocallySimplyConnected x d
def capCyclicFiberCoordinate (n : ℕ) (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) : ZMod n :=
  Multiplicative.toAdd ((capCyclicFiberEquiv x d n y).symm e)

def capPositiveDeckFiber (n : ℕ) (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    capCyclicCoverProjection x d n ⁻¹' {y} :=
  ⟨capPositiveDeck x d n e.val,(capPositiveDeck_projection x d n e.val).trans e.property⟩

theorem capPositiveDeckFiber_coordinate (n : ℕ) (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    capCyclicFiberCoordinate x d n y (capPositiveDeckFiber x d n y e)=
      capCyclicFiberCoordinate x d n y e+1 := by
  have h := subgroupProjectionFiberEquiv_action (capMeridianBasepoint x d)
    (capModuloCharacter x d n) (capUniversalPoint x d y) (capModuloCharacter_surjective x d n)
    (capPositiveMeridianClass x d)⁻¹ e
  rw [map_inv,inv_inv,capModuloCharacter_positive] at h
  exact congrArg Multiplicative.toAdd h

theorem outgoingSeed_plusOne_iff (u w : CapCyclicComplementCover x d n)
    (e : capCyclicCoverProjection x d n w=capCyclicCoverProjection x d n u) :
    w=capPositiveDeck x d n u ↔
    capCyclicFiberCoordinate x d n _ ⟨w,e⟩ = capCyclicFiberCoordinate x d n _ ⟨u,rfl⟩+1 := by
  let b := capCyclicCoverProjection x d n u
  let s : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨u,rfl⟩
  let t : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨w,e⟩
  change _ ↔ capCyclicFiberCoordinate x d n b t=capCyclicFiberCoordinate x d n b s+1
  rw [←capPositiveDeckFiber_coordinate]
  constructor
  · intro eq; exact congrArg (capCyclicFiberCoordinate x d n b) (Subtype.ext eq)
  · intro eq
    exact congrArg Subtype.val ((capCyclicFiberEquiv x d n b).symm.injective eq)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingGlobalDeck_iff_seed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingSeed_plusOne_iff
