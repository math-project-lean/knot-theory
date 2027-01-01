import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingPhysicalSpatialClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualIncomingOrdinaryPhase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01NativeTraceFinal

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
open GG20
open SourceActualIncomingUnknotCollar001
open IncomingTube IncomingDet
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass SourceNativeProductAngleCover
include hS hPositive in
theorem actualIncomingPhaseClass (hn : 0<n) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d S.completion false)) {R : ℝ} (hR : 0<R)
    (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (hk : ∀ q,originalCollarAmbient x d S.completion false (k (incDiskBox q))=(C).chart (origPunctPos q))
    (surf : ∀ q,originalCollarAmbient x d S.completion false (k q)∈range (Completion.surfaceMap d.disk) ↔ q.2.val=0) :
    ∃ h : C(punctBox (a:=a) (R:=R),puncturedNativeDisk incomingNormalBound),
    (∀ q,(h q).val=unknotNormalReadout (incomingCapAmbient x d (k (incDiskBox q)))) ∧
    ∃ v : punctBox (a:=a) (R:=R),loopClassZ ((ordinaryNativeTrace n hn v).map ((ordinaryDiskPhase _).comp h).continuous)=positiveCircleClass := by
  obtain ⟨z,hz,e⟩ := locateActualIncomingCenter x d n S p a ha hp
  obtain ⟨Q,h0,hpost,phase⟩ := incomingSpatialDiskMap x d n S k surf
  obtain ⟨ε,hε,hall⟩ := incomingSpatialNativeMeridian_class x d n S hS hPositive p z hz a ha e R hR k Q (fun q=>⟨(hpost q).1,hk q⟩)
  let r := ε/2
  have hr : 0<r := half_pos hε
  obtain ⟨hrR,hclass⟩ := hall r hr (half_lt_self hε)
  let f := centeredNativeCircle a hR r hr hrR
  obtain ⟨v,hv⟩ := sameCenteredDiskClock n hn a hR r hr hrR
  refine ⟨h0,fun q=>(hpost q).2,v,?_⟩
  let Ψ := (ordinaryDiskPhase _).comp h0
  have ep {X : Type} [TopologicalSpace X] {b c : X} (P : _root_.Path b b) (Q : _root_.Path c c) (e : ∀ t,P t=Q t) : loopClassZ P=loopClassZ Q := by
    have eb : b=c := P.source.symm.trans ((e 0).trans Q.source)
    subst c; rw [show P=Q from Path.ext (funext e)]
  rw [ep _ (positiveLoop.map (Ψ.comp f).continuous) (fun t=>congrArg Ψ (hv t))]
  have post := loopClassZ_map (Ψ.comp f) positiveLoop
  change integralSingularHomologyMap 1 (Ψ.comp f) positiveCircleClass=loopClassZ _ at post
  rw [←post]
  change integralSingularHomologyMap 1 ((((ordinaryDiskPhase _).comp h0)).comp f) positiveCircleClass=_
  rw [phase]
  change integralSingularHomologyMap 1 (incomingSpatialPhase.comp (Q.comp f)) positiveCircleClass=_
  rw [integralSingularHomologyMap_comp,LinearMap.comp_apply]
  change integralSingularHomologyMap 1 (Q.comp f) positiveCircleClass=_ at hclass
  rw [hclass]; exact incomingSpatialCharacter_positive _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualIncomingPhaseClass
