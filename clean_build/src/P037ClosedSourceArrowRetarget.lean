import P037PairedAllRetainedCapDomain

/-! Pure index equality transport preserves the literal chosen SOURCE
arrow, its actual base, and the original coefficient. No arrow is reselected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedSourceArrowRetarget
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG02 Geometry.GG02.Incoming809
open Geometry.GG41Original Geometry.GG41Product
open P037BandPoints P037FullOriginalCapCenters
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001

open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open Geometry.GG02.Reentry983
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {i j k : Normalized809Index x d n S}

def retarget (A : Arrow x d n S hn β i j) (h : j=k) : Arrow x d n S hn β i k := h ▸ A

theorem retarget_base (A : Arrow x d n S hn β i j) (h : j=k) :
    (retarget A h).base = A.base := by
  cases h
  rfl

theorem retarget_coefficient (D : Family x d n S hn β)
    (A : Arrow x d n S hn β i j) (h : j=k) (y : E4) :
    D.E (retarget A h) y = D.E A y := by
  cases h
  rfl

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001

/-- Ordinary retained charts land in the original divisor complement even
after their true native950 reframe and beta restriction. -/
theorem ordinary_not_axis (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (y : E4)
    (hy : y∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) :
    (retained809OrdinaryNormalizedChart x d n S β q a).projection y∉
      actualTwoCapDivisor x d S.completion := by
  have hraw : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm y∈
      (retained949RegularCoordinate x d n S q).source := hy.1
  exact retained949_regular_target x d n S q
    ((retained949RegularCoordinate x d n S q).map_source hraw)

/-- At an actual divisor point the canonical all-retained SOURCE index
must be the original normal chart summand. Its actual value is preserved. -/
theorem allRetained_axis_normal (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (β : ℝ)
    (j : AllRetainedIndex x d n S) (y : E4)
    (hy : y∈(normalized809Family x d n S hn β (allRetainedIndex x d n S j)).domain)
    (axis : (normalized809Family x d n S hn β (allRetainedIndex x d n S j)).projection y∈
      actualTwoCapDivisor x d S.completion) :
    ∃ (p : Completion.Surface d.disk) (a : retained949Domain x d n S p),
      allRetainedIndex x d n S j=.inr (.inr (.inl ⟨p,a⟩)) := by
  obtain ⟨r,hr⟩ := j.property
  change allRetainedIndex x d n S j=.inr (.inr r) at hr
  rcases r with ⟨p,a⟩ | ⟨q,a⟩
  · exact ⟨p,a,hr⟩
  · rw [hr] at hy axis
    exact (ordinary_not_axis x d n S β q a y hy axis).elim

#print axioms ordinary_not_axis
#print axioms allRetained_axis_normal
#print axioms retarget_base
#print axioms retarget_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedSourceArrowRetarget
