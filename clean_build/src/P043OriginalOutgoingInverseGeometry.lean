import P043OriginalOutgoingTangent
import P043OriginalOutgoingSignedGauge
import P043SignedCoverPushforward


/-! The actual deep outgoing finite cover, its original physical
derivative, and the inverse canonical GG24 coefficient frame. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseGeometry
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037OriginalProduct P037ActualNative P037ActualProductDeck
open P043OriginalOutgoingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ

def deep : TopologicalSpace.Opens (Y×ℝ) :=
  ⟨(outgoingRegularBoundaryOpen x d n : Set Y)×ˢIoi 1,
    (outgoingRegularBoundaryOpen x d n).isOpen.prod isOpen_Ioi⟩

def activePoint (p : deep x d n) : active x d n :=
  ⟨p.val,p.property.1,show (0 : ℝ) < p.val.2 from
    lt_trans (zero_lt_one : (0 : ℝ) < 1)
      (show (1 : ℝ) < p.val.2 from p.property.2)⟩

theorem activePoint_smooth : ContMDiff J J ∞ (activePoint x d n) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := J) (I' := J)
    (active x d n) (activePoint x d n)).mp
  exact contMDiff_subtype_val (I := J) (U := deep x d n)

variable (hn : 0<n)
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn

def move (k : ZMod n) (p : deep x d n) : deep x d n :=
  ⟨F k p.val,(P043OriginalOutgoingActiveDeck.maps_active x d n hn k
    (activePoint x d n p).property).1,by
      change 1<(F k p.val).2
      rw [outgoingCylinder_action]
      exact p.property.2⟩

theorem move_active (k : ZMod n) (p : deep x d n) :
    activePoint x d n (move x d n hn k p)=
      P043OriginalOutgoingActiveDeck.move x d n hn k (activePoint x d n p) := rfl

theorem move_value (k : ZMod n) (p : deep x d n) :
    (move x d n hn k p).val=F k p.val := rfl

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

def posting (p : deep x d n) : Complement S.completion :=
  point x d n S (activePoint x d n p)

theorem posting_move (k : ZMod n) (p : deep x d n) :
    posting x d n S (move x d n hn k p)=posting x d n S p :=
  P043OriginalOutgoingActiveDeck.point_move x d n hn S k (activePoint x d n p)

include hn in
theorem posting_fibres (p q : deep x d n)
    (h : posting x d n S p=posting x d n S q) :
    ∃k : ZMod n,move x d n hn k p=q := by
  change point x d n S (activePoint x d n p)=point x d n S (activePoint x d n q) at h
  rw [point_eq_source,point_eq_source] at h
  have hv := congrArg Subtype.val h
  change openEndMap (d:=d.disk) true
    (p.val.1.val.2,⟨p.val.2,(activePoint x d n p).property.2⟩)=
      openEndMap (d:=d.disk) true
        (q.val.1.val.2,⟨q.val.2,(activePoint x d n q).property.2⟩) at hv
  have hp := S.completion.outerOpenEnd_openEmbedding.injective hv
  have hc : P043PhysicalCylinderProjection.Outgoing.projection x d n p.val=
      P043PhysicalCylinderProjection.Outgoing.projection x d n q.val :=
    congrArg (fun a : UnitS3×Completion.PositiveTime=>(a.1,a.2.val)) hp
  obtain ⟨k,hk⟩ :=
    (P043PhysicalCylinderProjection.Outgoing.projection_fibres x d n hn p.val q.val).mp hc
  exact ⟨k,Subtype.ext ((move_value x d n hn k p).trans hk)⟩

def derivative (p : deep x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    VT≃L[ℝ]Model 4 :=
  P043OriginalOutgoingTangent.equivalence x d n S hS hn anchor B
    (activePoint x d n p) p.property.2

theorem derivative_read (p : deep x d n) (v : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    derivative x d n hn S hS anchor B p v=
      mfderiv J (𝓡 4) (point x d n S) (activePoint x d n p) v :=
  P043OriginalOutgoingTangent.equivalence_read x d n S hS hn anchor B
    (activePoint x d n p) p.property.2 v

theorem derivative_move (k : ZMod n) (p : deep x d n) (v : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    derivative x d n hn S hS anchor B (move x d n hn k p)
      (mfderiv J J (F k) p.val v)=derivative x d n hn S hS anchor B p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [derivative_read,derivative_read,move_active]
  exact congrArg (fun L : VT→L[ℝ]Model 4=>L v)
    (P043OriginalOutgoingActiveDeck.point_derivative x d n hn S k (activePoint x d n p))

variable (hAb : AbelianBoundary S)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def colourInverse (p : deep x d n) : AdjointModel≃L[ℝ]V0 :=
  ((actualOriginalFrame S.bundle (posting x d n S p)).trans
    (physicalFrame x d n S hS hAb anchor (activePoint x d n p)).symm).toContinuousLinearEquiv

theorem colourInverse_read (p : deep x d n) (A : AdjointModel) :
    colourInverse x d n S hS anchor hAb p A=
      inverseColour x d n S hS hAb anchor (activePoint x d n p) A := rfl

def colour (p : deep x d n) : V0≃L[ℝ]AdjointModel :=
  (colourInverse x d n S hS anchor hAb p).symm

theorem colour_read (p : deep x d n) (v : V0) :
    colour x d n S hS anchor hAb p v=
      (actualOriginalFrame S.bundle (posting x d n S p)).symm
        (physicalFrame x d n S hS hAb anchor (activePoint x d n p) v) := rfl

variable (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)

include pos in
theorem colour_move (k : ZMod n) (p : deep x d n) (v : V0) :
    colour x d n S hS anchor hAb (move x d n hn k p)
      (signedTransport x d S hS hAb anchor D26 k v)=
      colour x d n S hS anchor hAb p v := by
  apply (colourInverse x d n S hS anchor hAb (move x d n hn k p)).injective
  unfold colour
  rw [ContinuousLinearEquiv.apply_symm_apply,colourInverse_read,move_active,
    P043OriginalOutgoingSignedGauge.inverseColour_signed x d n S hS hAb pos anchor hn D26]
  rw [←colourInverse_read]
  exact congrArg (signedTransport x d S hS hAb anchor D26 k)
    (ContinuousLinearEquiv.apply_symm_apply (colourInverse x d n S hS anchor hAb p) v).symm

#print axioms posting_fibres
#print axioms derivative_move
#print axioms colour_move
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseGeometry
