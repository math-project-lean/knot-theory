import P043RotationClockPosting
import P043OutgoingPhysicalPosting
import P037ActualCapPostings
import P037ActualProductDeckCoordinates

/-! The literal outgoing cap/cylinder open copy, with its actual full
signed tail, unchanged physical boundary and original clock `t=2-u`. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCylinderPosting
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037OriginalFlat P037ActualProductDeck P037Postings
open P043RotationClockPosting

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Y" => OutgoingBoundary x d n
local notation "J" => OutgoingNativeProductModel
local notation "Tail" => Y×gg40SignedTailTime B.gamma
local notation "R" => outgoingTailPosting x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "cbase" => outgoingCylinderFiniteDiffeomorph x d n hn

def tailClock : PartialDiffeomorph J J Tail (OutgoingCylinder x d n) ∞ :=
  tailToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma

theorem tailClock_value (q : Tail) : tailClock x d n hn S anchor B q=(q.1,2-q.2.val) := rfl

theorem tailClock_source : (tailClock x d n hn S anchor B).source=univ :=
  tailToCylinder_source 𝓘(ℝ,BoundaryCoord) B.gamma

theorem tailClock_target : (tailClock x d n hn S anchor B).target={p | p.2<2+B.gamma} :=
  tailToCylinder_target 𝓘(ℝ,BoundaryCoord) B.gamma

theorem tailClock_inverse (p : OutgoingCylinder x d n) (hp : p.2<2+B.gamma) :
    (tailClock x d n hn S anchor B).symm p=
      (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩) :=
  tailToCylinder_inverse_value 𝓘(ℝ,BoundaryCoord) B.gamma p hp

def toCap : letI := CS; PartialDiffeomorph J 𝓘(ℝ,E4) (OutgoingCylinder x d n) N ∞ := by
  letI := CS
  exact (tailClock x d n hn S anchor B).symm.trans R

def fromCap : letI := CS; PartialDiffeomorph 𝓘(ℝ,E4) J N (OutgoingCylinder x d n) ∞ := by
  letI := CS
  exact (toCap x d n hn S anchor B hS).symm

theorem toCap_source : letI := CS;
    (toCap x d n hn S anchor B hS).source={p | p.2<2+B.gamma} := by
  letI := CS
  ext p
  change (p∈(tailClock x d n hn S anchor B).target ∧
    (tailClock x d n hn S anchor B).symm p∈(R).source) ↔ p.2<2+B.gamma
  rw [tailClock_target,outgoingTailPosting_source]
  simp only [mem_setOf_eq,mem_univ,and_true]

theorem toCap_target : letI := CS;
    (toCap x d n hn S anchor B hS).target=(R).target := by
  letI := CS
  ext p
  change (p∈(R).target ∧ (R).symm p∈(tailClock x d n hn S anchor B).source) ↔ p∈(R).target
  rw [tailClock_source]
  simp only [mem_univ,and_true]

theorem toCap_value (p : OutgoingCylinder x d n) (hp : p.2<2+B.gamma) : letI := CS;
    toCap x d n hn S anchor B hS p=
      actualGG40SignedTailPosting x d n hn S anchor B
        (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩) := by
  letI := CS
  change R ((tailClock x d n hn S anchor B).symm p)=_
  rw [tailClock_inverse x d n hn S anchor B p hp]
  rfl

theorem toCap_posted (q : Tail) : letI := CS;
    toCap x d n hn S anchor B hS (q.1,2-q.2.val)=
      actualGG40SignedTailPosting x d n hn S anchor B q := by
  letI := CS
  have hq : q∈(tailClock x d n hn S anchor B).source := by rw [tailClock_source];trivial
  change R ((tailClock x d n hn S anchor B).symm (tailClock x d n hn S anchor B q))=R q
  exact congrArg R ((tailClock x d n hn S anchor B).left_inv hq)

theorem fromCap_posted (q : Tail) : letI := CS;
    fromCap x d n hn S anchor B hS
      (actualGG40SignedTailPosting x d n hn S anchor B q)=(q.1,2-q.2.val) := by
  letI := CS
  have hq : (q.1,2-q.2.val)∈(toCap x d n hn S anchor B hS).source := by
    rw [toCap_source]
    have h := q.2.property
    change -B.gamma<q.2.val at h
    change 2-q.2.val<2+B.gamma
    linarith only [h]
  have he := toCap_posted x d n hn S anchor B hS q
  exact (congrArg (fromCap x d n hn S anchor B hS) he).symm.trans
    ((toCap x d n hn S anchor B hS).left_inv hq)

theorem source_deck (k : ZMod n) : letI := CS;
    MapsTo (cbase k) (toCap x d n hn S anchor B hS).source
      (toCap x d n hn S anchor B hS).source := by
  letI := CS
  intro p hp
  rw [toCap_source] at hp ⊢
  rw [outgoingCylinder_action]
  exact hp

theorem equivariant (k : ZMod n) (p : OutgoingCylinder x d n)
    (hp : p.2<2+B.gamma) : letI := CS;
    toCap x d n hn S anchor B hS (cbase k p)=base k (toCap x d n hn S anchor B hS p) := by
  letI := CS
  let q : Tail := (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩)
  calc
    toCap x d n hn S anchor B hS (cbase k p)=
        actualGG40SignedTailPosting x d n hn S anchor B (outgoingBoundaryAction n x d hn k q.1,q.2) := by
      rw [outgoingCylinder_action]
      exact toCap_value x d n hn S anchor B hS (outgoingBoundaryAction n x d hn k p.1,p.2) hp
    _=base k (actualGG40SignedTailPosting x d n hn S anchor B q) :=
      (outgoingTail_action n x d hn S anchor B hS k q).symm
    _=base k (toCap x d n hn S anchor B hS p) :=
      congrArg (base k) (toCap_value x d n hn S anchor B hS p hp).symm

theorem physical_square (p : OutgoingCylinder x d n) (hp : p.2<2+B.gamma) : letI := CS;
    outgoingNativeToPhysical x d n hn (toCap x d n hn S anchor B hS p)=
      P043OutgoingPhysical.physicalShortPosting x d n hn S anchor B
        (p.1.val.2,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩) := by
  letI := CS
  rw [toCap_value x d n hn S anchor B hS p hp]
  exact P043OutgoingPhysical.physicalShortPosting_commutes x d n hn S anchor B _

#print axioms toCap
#print axioms equivariant
#print axioms physical_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCylinderPosting
