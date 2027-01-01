import P043OriginalIncomingTangent
import P043OriginalIncomingPhysicalFibre
import P043OriginalIncomingTensorSigned
import P043SignedCoverPushforward
import KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction

/-! The actual deep incoming cover, its invertible physical derivative,
and the inverse colour map. These are the concrete inputs to tensor
descent from the incoming cylinder to the original complement. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG26CanonicalFibre
open P037OriginalFlat P037OriginalProduct P037ActualNative P037ActualProductDeck
open P043OriginalIncomingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001 (incomingNativeSphereMap)
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001 (incomingNativeSphereMap_divisor_iff)
open KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction
universe u
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ

def deep : TopologicalSpace.Opens (UnitS3×ℝ) :=
  ⟨(KnotHolonomy.Family.KnotComplement.complementOpen unknotRepresentative : Set UnitS3)×ˢIoi 1,
    (KnotHolonomy.Family.KnotComplement.complementOpen unknotRepresentative).isOpen.prod isOpen_Ioi⟩

def activePoint (p : deep) : active :=
  ⟨p.val,p.property.1,by
    change (0 : ℝ) < p.val.2
    exact lt_trans (show (0 : ℝ) < 1 from zero_lt_one)
      (show (1 : ℝ) < p.val.2 from p.property.2)⟩

theorem activePoint_smooth : ContMDiff J J ∞ activePoint := by
  apply (ContMDiff.subtypeVal_comp_iff (I := J) (I' := J) active activePoint).mp
  exact contMDiff_subtype_val (I := J) (U := deep)

variable (n : ℕ) [NeZero n]

def move (k : ZMod n) (p : deep) : deep :=
  ⟨(P043OriginalIncomingActiveDeck.move n k (activePoint p)).val,
    (P043OriginalIncomingActiveDeck.move n k (activePoint p)).property.1,p.property.2⟩

theorem move_active (k : ZMod n) (p : deep) : activePoint (move n k p)=
    P043OriginalIncomingActiveDeck.move n k (activePoint p) := rfl

theorem move_value (k : ZMod n) (p : deep) : (move n k p).val=
    incomingCylinderFiniteDiffeomorph n k p.val :=
  P043OriginalIncomingActiveDeck.move_value n k (activePoint p)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def posting (p : deep) : Complement S.completion := point x d n S (activePoint p)

theorem posting_move (k : ZMod n) (p : deep) : posting n x d S (move n k p)=posting n x d S p :=
  P043OriginalIncomingActiveDeck.point_move n x d S k (activePoint p)

theorem posting_fibres (p q : deep) (h : posting n x d S p=posting n x d S q) :
    ∃ k : ZMod n,move n k p=q := by
  have hv := congrArg Subtype.val h
  change openEndMap (d:=d.disk) false
    (incomingNativeSphereMap n p.val.1,⟨p.val.2,(activePoint p).property.2⟩)=
      openEndMap (d:=d.disk) false
        (incomingNativeSphereMap n q.val.1,⟨q.val.2,(activePoint q).property.2⟩) at hv
  have hp := (S.completion.innerOpenEnd_openEmbedding).injective hv
  have hc : P043PhysicalCylinderProjection.Incoming.projection n p.val=
      P043PhysicalCylinderProjection.Incoming.projection n q.val :=
    congrArg (fun a : UnitS3 × Completion.PositiveTime => (a.1,a.2.val)) hp
  obtain ⟨k,hk⟩ := (P043PhysicalCylinderProjection.Incoming.projection_fibres n p.val q.val).mp hc
  exact ⟨k,Subtype.ext ((move_value n k p).trans hk)⟩


theorem posting_range_iff (q : Complement S.completion) :
    q∈range (posting n x d S) ↔
      q.val∈actualEndOpen S.completion false ∧ 1<actualAttachedTime d.disk q.val := by
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨P043OriginalIncomingCylinderTensor.point_mem x d n S (activePoint p),?_⟩
    change 1<actualAttachedTime d.disk
      (openEndMap (d:=d.disk) false
        (incomingNativeSphereMap n p.val.1,⟨p.val.2,(activePoint p).property.2⟩))
    rw [actualAttachedTime_openEnd_all]
    exact p.property.2
  · rintro ⟨hq,ht⟩
    obtain ⟨⟨y,t⟩,hpoint⟩ := hq
    have ht1 : 1<t.val := by
      rw [←hpoint,actualAttachedTime_openEnd_all] at ht
      exact ht
    obtain ⟨z,hz⟩ := P043PhysicalCylinderProjection.Incoming.projection_surjective n (y,t.val)
    have hy : incomingNativeSphereMap n z.1=y := congrArg Prod.fst hz
    have htime : z.2=t.val := congrArg Prod.snd hz
    have hreg : z.1∉range unknotRepresentative := by
      intro haxis
      obtain ⟨c,hc⟩ := (incomingNativeSphereMap_divisor_iff n z.1).mpr haxis
      apply q.property
      refine ⟨endSurfacePoint (d:=d.disk) false t c,?_⟩
      rw [surfaceMap_endSurfacePoint]
      have hpair : ((unknotRepresentative c,t) : UnitS3 × Completion.PositiveTime) = (y,t) :=
        Prod.ext (hc.trans hy) rfl
      exact (congrArg (openEndMap (d:=d.disk) false) hpair).trans hpoint
    let p : deep := ⟨z,hreg,by rw [htime];exact ht1⟩
    refine ⟨p,?_⟩
    apply Subtype.ext
    change openEndMap (d:=d.disk) false
      (incomingNativeSphereMap n z.1,⟨z.2,(activePoint p).property.2⟩)=q.val
    have hpair : (incomingNativeSphereMap n z.1,
        (⟨z.2,(activePoint p).property.2⟩ : Completion.PositiveTime))=(y,t) :=
      Prod.ext hy (Subtype.ext htime)
    exact (congrArg (openEndMap (d:=d.disk) false) hpair).trans hpoint

def derivative (p : deep) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    VT≃L[ℝ]Model 4 :=
  P043OriginalIncomingTangent.equivalence x d n S hS hn (activePoint p) p.property.2

theorem derivative_read (p : deep) (v : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    derivative n x d S hS hn p v=mfderiv J (𝓡 4) (point x d n S) (activePoint p) v :=
  P043OriginalIncomingTangent.equivalence_read x d n S hS hn (activePoint p) p.property.2 v

theorem derivative_move (k : ZMod n) (p : deep) (v : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    derivative n x d S hS hn (move n k p)
      (mfderiv J J (incomingCylinderFiniteDiffeomorph n k) p.val v)=
      derivative n x d S hS hn p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [derivative_read,derivative_read,move_active]
  exact congrArg (fun L : VT→L[ℝ]Model 4=>L v)
    (P043OriginalIncomingActiveDeck.point_derivative n x d S k (activePoint p))

def colourInverse (p : deep) : AdjointModel≃L[ℝ]V0 :=
  ((actualGlobalToEndFrame S.bundle false (posting n x d S p)).trans
    ((P043OriginalIncomingPhysicalFibre.gaugeInverse x d n S hS hAb anchor hR
      (reference x d tau (activePoint p))).trans (initialFrame S hS hAb anchor))).toContinuousLinearEquiv

theorem colourInverse_read (p : deep) (A : AdjointModel) :
    colourInverse n x d S hS hAb anchor hR tau p A=
      inverseColour x d n S hS hAb anchor hR tau (activePoint p) A := by
  change initialFrame S hS hAb anchor
    (P043OriginalIncomingPhysicalFibre.gaugeInverse x d n S hS hAb anchor hR
      (reference x d tau (activePoint p))
      (actualGlobalToEndFrame S.bundle false (posting n x d S p) A))=_
  rw [P043OriginalIncomingPhysicalFibre.gaugeInverse_read]
  rfl

def colour (p : deep) : V0≃L[ℝ]AdjointModel :=
  (colourInverse n x d S hS hAb anchor hR tau p).symm

variable (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)

include pos in
theorem colour_move (k : ZMod n) (p : deep) (v : V0) :
    colour n x d S hS hAb anchor hR tau (move n k p)
      (signedTransport x d S hS hAb anchor D26 k v)=
      colour n x d S hS hAb anchor hR tau p v := by
  apply (colourInverse n x d S hS hAb anchor hR tau (move n k p)).injective
  change (colourInverse n x d S hS hAb anchor hR tau (move n k p))
      ((colourInverse n x d S hS hAb anchor hR tau (move n k p)).symm
        (signedTransport x d S hS hAb anchor D26 k v)) =
    (colourInverse n x d S hS hAb anchor hR tau (move n k p))
      ((colourInverse n x d S hS hAb anchor hR tau p).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply,colourInverse_read,move_active,
    P043OriginalIncomingTensorSigned.inverseColour_signed x d n S hS hAb anchor hR pos D26 tau]
  rw [←colourInverse_read]
  exact congrArg (signedTransport x d S hS hAb anchor D26 k)
    (ContinuousLinearEquiv.apply_symm_apply (colourInverse n x d S hS hAb anchor hR tau p) v).symm

#print axioms posting_fibres
#print axioms derivative_move
#print axioms colour_move
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseGeometry
