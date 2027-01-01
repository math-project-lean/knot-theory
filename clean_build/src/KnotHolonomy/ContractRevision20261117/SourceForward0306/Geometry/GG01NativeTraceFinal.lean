import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ExactGeometricClock
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapActualCenteredCircleOne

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
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20 GG21 GG24 SourceActualSeifertCap SourceCapPointMeridianCharacter
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceNativeDiskPositiveLift SourceNativeDiskRadial SourceNativeProductAngleCover SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open GG17
theorem actualCapLoopCongr {b c : SourceCapComplement x d} (P : _root_.Path b b) (Q : _root_.Path c c)
    (e : ∀ t,P t=Q t) : capLinkingCharacterAt x d b (FundamentalGroup.fromPath ⟦P⟧)=
      capLinkingCharacterAt x d c (FundamentalGroup.fromPath ⟦Q⟧) := by
  have eb : b=c := P.source.symm.trans ((e 0).trans Q.source)
  subst c
  rw [show P=Q from Path.ext (funext e)]
include hS hPositive in
theorem actualPositiveTrace_one (hn : 0<n) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d S.completion true)) {R : ℝ} (hR : 0<R)
    (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (H : C(punctBox (a:=a) (R:=R),SourceCapComplement x d))
    (hk : ∀ q,originalCollarAmbient x d S.completion true (k (incDiskBox q))=(C).chart (origPunctPos q))
    (hH : ∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val) :
    ∃ v : punctBox (a:=a) (R:=R), capLinkingCharacterAt x d _
        (FundamentalGroup.fromPath ⟦capPositiveTrace x d n H hn v⟧)=Multiplicative.ofAdd 1 := by
  obtain ⟨ε,hε,hall⟩ := actualCenteredSeamCharacter_one x d n S hS hPositive p a ha hp hR k H hk hH
  let r := ε/2
  have hr : 0<r := half_pos hε
  obtain ⟨hrR,eq⟩ := hall r hr (half_lt_self hε)
  obtain ⟨v,hv⟩ := sameCenteredDiskClock n hn a hR r hr hrR
  refine ⟨v,?_⟩
  let f := centeredNativeCircle a hR r hr hrR
  have he (t : unitInterval) : capPositiveTrace x d n H hn v t=(positiveLoop.map (H.comp f).continuous) t := congrArg H (hv t)
  have ee := actualCapLoopCongr x d _ _ he
  exact ee.trans eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPositiveTrace_one
