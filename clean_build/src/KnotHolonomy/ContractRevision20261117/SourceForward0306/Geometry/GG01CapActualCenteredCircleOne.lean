import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01SpatialPhysicalClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01LocateActualOutgoingCenter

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
def centeredNativeCircle (a : axisPlane) {R : ℝ} (hR : 0<R) (r : ℝ) (hr : 0<r) (hrR : r<R) :=
  ((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)
include hS hPositive in
theorem actualCenteredSeamCharacter_one (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d S.completion true)) {R : ℝ} (hR : 0<R)
    (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (H : C(punctBox (a:=a) (R:=R),SourceCapComplement x d))
    (hk : ∀ q,originalCollarAmbient x d S.completion true (k (incDiskBox q))=(C).chart (origPunctPos q))
    (hH : ∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val) :
    ∃ ε>0,∀ r (hr : 0<r),r<ε → ∃ hrR : r<R,
      Multiplicative.toAdd (capLinkingCharacterAt x d _
        (FundamentalGroup.fromPath ⟦positiveLoop.map (H.comp (centeredNativeCircle a hR r hr hrR)).continuous⟧))=1 := by
  obtain ⟨z,hz,e⟩ := locateActualOutgoingCenter x d n S p a ha hp
  obtain ⟨Q,hQ,eq⟩ := actualSeamTraceCharacter x d k H hH
  obtain ⟨ε,hε,hall⟩ := actualSpatialNativeMeridian_class x d n S hS hPositive p z hz a ha e R hR k Q (fun q=>⟨hQ q,hk q⟩)
  refine ⟨ε,hε,?_⟩
  intro r hr he
  obtain ⟨hrR,hclass⟩ := hall r hr he
  refine ⟨hrR,?_⟩
  let f := centeredNativeCircle a hR r hr hrR
  let g := FundamentalGroup.fromPath ⟦positiveLoop.map f.continuous⟧
  let b := Circle.exp (z 0)
  let D := GG19Data.ofGeometry d.representative b (GG18Data.ofKnot _ _)
  let γ := positiveLoop.map (Q.comp f).continuous
  have hg : actualLoopLinking d.representative b D γ=1 := by
    change originalExteriorIntegerEquiv _ _ D (loopClassZ γ)=1
    have hh := loopClassZ_map (Q.comp f) positiveLoop
    change integralSingularHomologyMap 1 (Q.comp f) positiveCircleClass=loopClassZ γ at hh
    change integralSingularHomologyMap 1 (Q.comp f) positiveCircleClass=originalExteriorPositiveMeridianClass d.representative b at hclass
    rw [←hh,hclass]
    have e := congrArg (fun g=>g (originalExteriorPositiveMeridianClass d.representative b)) (actualBoundaryCapH1_eq_original_integer x d b D)
    exact e ▸ actualBoundaryCapH1_positive_anchor x d b
  have eb := (actualLoopLinking_eq_capInteger x d b D γ).symm.trans hg
  exact (congrArg Multiplicative.toAdd (eq _ g)).trans eb
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCenteredSeamCharacter_one
