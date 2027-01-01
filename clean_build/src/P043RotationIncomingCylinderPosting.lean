import P043RotationClockPosting
import P037ActualProductDeckCoordinates

/-! The actual incoming cap/cylinder copy uses the preserved full signed
short tail and the literal clock t=2-u. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCylinderPosting
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037OriginalFlat P037ActualProductDeck
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort
open P043RotationClockPosting
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "N" => ActualIncomingNativeCap x d
local notation "R" => shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "cbase" => incomingCylinderFiniteDiffeomorph n

def tailClock : PartialDiffeomorph SphereTimeModel SphereTimeModel
    (ShortTail B.gamma) IncomingCylinder ∞ := tailToCylinder (𝓡 3) B.gamma

theorem tailClock_value (q : ShortTail B.gamma) :
    tailClock x d n S hn anchor B q=(q.1,2-q.2.val) := rfl

theorem tailClock_source : (tailClock x d n S hn anchor B).source=univ :=
  tailToCylinder_source (𝓡 3) B.gamma

theorem tailClock_target : (tailClock x d n S hn anchor B).target={p | p.2<2+B.gamma} :=
  tailToCylinder_target (𝓡 3) B.gamma

theorem tailClock_inverse (p : IncomingCylinder) (hp : p.2<2+B.gamma) :
    (tailClock x d n S hn anchor B).symm p=
      (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩) :=
  tailToCylinder_inverse_value (𝓡 3) B.gamma p hp

def toCap : letI := CS; PartialDiffeomorph SphereTimeModel (𝓡 4) IncomingCylinder N ∞ := by
  letI := CS
  exact (tailClock x d n S hn anchor B).symm.trans R

def fromCap : letI := CS; PartialDiffeomorph (𝓡 4) SphereTimeModel N IncomingCylinder ∞ := by
  letI := CS
  exact (toCap x d n S hn anchor B).symm

theorem toCap_source : letI := CS;
    (toCap x d n S hn anchor B).source={p | p.2<2+B.gamma} := by
  letI := CS
  ext p
  change (p∈(tailClock x d n S hn anchor B).target ∧
    (tailClock x d n S hn anchor B).symm p∈(R).source) ↔ p.2<2+B.gamma
  rw [tailClock_target,shortTailPosting_source]
  simp only [mem_setOf_eq,mem_univ,and_true]

theorem toCap_target : letI := CS; (toCap x d n S hn anchor B).target=(R).target := by
  letI := CS
  ext p
  change (p∈(R).target ∧ (R).symm p∈(tailClock x d n S hn anchor B).source) ↔ p∈(R).target
  rw [tailClock_source]
  simp only [mem_univ,and_true]

theorem toCap_value (p : IncomingCylinder) (hp : p.2<2+B.gamma) : letI := CS;
    toCap x d n S hn anchor B p=shortTailPoint x d B.gamma B.gamma_lt_width.le
      (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩) := by
  letI := CS
  change R ((tailClock x d n S hn anchor B).symm p)=_
  rw [tailClock_inverse x d n S hn anchor B p hp]
  rfl

theorem toCap_posted (q : ShortTail B.gamma) : letI := CS;
    toCap x d n S hn anchor B (q.1,2-q.2.val)=shortTailPoint x d B.gamma B.gamma_lt_width.le q := by
  letI := CS
  have hq : q∈(tailClock x d n S hn anchor B).source := tailClock_source x d n S hn anchor B ▸ mem_univ q
  change R ((tailClock x d n S hn anchor B).symm (tailClock x d n S hn anchor B q))=R q
  exact congrArg R ((tailClock x d n S hn anchor B).left_inv hq)

theorem fromCap_posted (q : ShortTail B.gamma) : letI := CS;
    fromCap x d n S hn anchor B (shortTailPoint x d B.gamma B.gamma_lt_width.le q)=
      (q.1,2-q.2.val) := by
  letI := CS
  have hq : (q.1,2-q.2.val)∈(toCap x d n S hn anchor B).source := by
    rw [toCap_source]
    have h := q.2.property
    change -B.gamma<q.2.val at h
    change 2-q.2.val<2+B.gamma
    linarith only [h]
  have he := toCap_posted x d n S hn anchor B q
  exact (congrArg (fromCap x d n S hn anchor B) he).symm.trans
    ((toCap x d n S hn anchor B).left_inv hq)

theorem source_deck (k : ZMod n) : letI := CS;
    MapsTo (cbase k) (toCap x d n S hn anchor B).source (toCap x d n S hn anchor B).source := by
  letI := CS
  intro p hp
  rw [toCap_source] at hp ⊢
  rw [incomingCylinder_action]
  exact hp

theorem equivariant (k : ZMod n) (p : IncomingCylinder) (hp : p.2<2+B.gamma) : letI := CS;
    toCap x d n S hn anchor B (cbase k p)=base k (toCap x d n S hn anchor B p) := by
  letI := CS
  let q : ShortTail B.gamma :=
    (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩)
  calc
    toCap x d n S hn anchor B (cbase k p)=
        shortTailPoint x d B.gamma B.gamma_lt_width.le (incomingBoundaryAction n k q.1,q.2) := by
      rw [incomingCylinder_action]
      exact toCap_value x d n S hn anchor B (incomingBoundaryAction n k p.1,p.2) hp
    _=base k (shortTailPoint x d B.gamma B.gamma_lt_width.le q) :=
      (incomingTail_action n x d B.gamma B.gamma_pos B.gamma_lt_width.le k q).symm
    _=base k (toCap x d n S hn anchor B p) :=
      congrArg (base k) (toCap_value x d n S hn anchor B p hp).symm

theorem physical_square (p : IncomingCylinder) (hp : p.2<2+B.gamma) : letI := CS;
    physicalProjection x d n (toCap x d n S hn anchor B p)=
      shortTailPoint x d B.gamma B.gamma_lt_width.le
        (SourceActualIncomingBallNative001.incomingNativeSphereMap n p.1,
          ⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩) := by
  letI := CS
  rw [toCap_value x d n S hn anchor B p hp]
  exact physicalProjection_tail x d n
    (tailInclusion x d B.gamma B.gamma_lt_width.le
      (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [hp]⟩))

#print axioms toCap
#print axioms physical_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCylinderPosting
