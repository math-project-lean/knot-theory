import P043RotationPhysicalCutoff
import P053E29OriginalIncomingCylinderAtlas
import P053E29OriginalOutgoingCylinderAtlas

/-! The same rotation scalar on the two ACTUAL physical cylinders. Native
readbacks use the original finite boundary projections and positive charts;
the transition set is compact in the physical product carrier. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalEnds GG39bOriginalBounded
open Geometry.GG41Original Geometry.GG41Product
open P037ActualNative

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def thetaCylinder (side : Bool) (p : UnitS3×ℝ) : ℝ :=
  cutoff x d n S hn anchor B
    (openEndMap (d:=d.disk) side (p.1,positiveClock x d n S hn anchor B p.2))
def fCylinder (side : Bool) := entryF ∘ thetaCylinder x d n S hn anchor B side
def gCylinder (side : Bool) := entryG ∘ thetaCylinder x d n S hn anchor B side

theorem cylinder_circle (side : Bool) (p : UnitS3×ℝ) :
    fCylinder x d n S hn anchor B side p^2+gCylinder x d n S hn anchor B side p^2=1 :=
  entry_circle _

theorem incoming_f_physical (p : IncomingCylinder) :
    fIncoming x d n S hn anchor B p=
      fCylinder x d n S hn anchor B false (P043PhysicalCylinderProjection.Incoming.projection n p) :=
  congrArg entryF (incomingCutoff_clamped x d n S hn anchor B p)

theorem incoming_g_physical (p : IncomingCylinder) :
    gIncoming x d n S hn anchor B p=
      gCylinder x d n S hn anchor B false (P043PhysicalCylinderProjection.Incoming.projection n p) :=
  congrArg entryG (incomingCutoff_clamped x d n S hn anchor B p)

theorem outgoing_f_physical (p : OutgoingCylinder x d n) :
    fOutgoing x d n S hn anchor B p=
      fCylinder x d n S hn anchor B true (P043PhysicalCylinderProjection.Outgoing.projection x d n p) :=
  congrArg entryF (outgoingCutoff_clamped x d n S hn anchor B p)

theorem outgoing_g_physical (p : OutgoingCylinder x d n) :
    gOutgoing x d n S hn anchor B p=
      gCylinder x d n S hn anchor B true (P043PhysicalCylinderProjection.Outgoing.projection x d n p) :=
  congrArg entryG (outgoingCutoff_clamped x d n S hn anchor B p)

theorem cylinder_lower (side : Bool) (p : UnitS3×ℝ) (hp : p.2≤2+B.gamma/3) :
    fCylinder x d n S hn anchor B side p=1 ∧ gCylinder x d n S hn anchor B side p=0 := by
  have hh : thetaCylinder x d n S hn anchor B side p=1 := by
    apply originalCutoff_one
    rw [actualAttachedTime_openEnd_all]
    exact positiveClock_low x d n S hn anchor B p.2 hp
  simp only [fCylinder,gCylinder,Function.comp_apply,hh,entryF_one,entryG_one,and_self]

theorem cylinder_upper (side : Bool) (p : UnitS3×ℝ) (hp : 2+2*B.gamma/3≤p.2) :
    fCylinder x d n S hn anchor B side p=0 ∧ gCylinder x d n S hn anchor B side p=1 := by
  have hh : thetaCylinder x d n S hn anchor B side p=0 := by
    apply originalCutoff_zero
    rw [actualAttachedTime_openEnd_all]
    exact positiveClock_high x d n S hn anchor B p.2 hp
  simp only [fCylinder,gCylinder,Function.comp_apply,hh,entryF_zero,entryG_zero,and_self]

def cylinderTransition : Set (UnitS3×ℝ) := univ×ˢIcc (2+B.gamma/3) (2+2*B.gamma/3)

theorem cylinderTransition_compact : IsCompact (cylinderTransition x d n S hn anchor B) :=
  isCompact_univ.prod isCompact_Icc

theorem cylinder_plateau_germ (side : Bool) (p : UnitS3×ℝ)
    (hp : p∉cylinderTransition x d n S hn anchor B) :
    (∀ᶠ q in 𝓝 p,fCylinder x d n S hn anchor B side q=1 ∧ gCylinder x d n S hn anchor B side q=0) ∨
    (∀ᶠ q in 𝓝 p,fCylinder x d n S hn anchor B side q=0 ∧ gCylinder x d n S hn anchor B side q=1) := by
  by_cases hl : p.2<2+B.gamma/3
  · left
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hl] with q hq
    exact cylinder_lower x d n S hn anchor B side q hq.le
  · have hr : 2+2*B.gamma/3<p.2 := by
      by_contra h
      exact hp ⟨mem_univ _,le_of_not_gt hl,le_of_not_gt h⟩
    right
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hr] with q hq
    exact cylinder_upper x d n S hn anchor B side q hq.le

theorem cylinder_f_support (side : Bool) :
    tsupport (fCylinder x d n S hn anchor B side)⊆{p | p.2≤2+2*B.gamma/3} := by
  apply closure_minimal _ (isClosed_le continuous_snd continuous_const)
  intro p hp
  by_contra h
  exact hp (cylinder_upper x d n S hn anchor B side p (le_of_lt (lt_of_not_ge h))).1

theorem cylinder_g_support (side : Bool) :
    tsupport (gCylinder x d n S hn anchor B side)⊆{p | 2+B.gamma/3≤p.2} := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_snd)
  intro p hp
  by_contra h
  exact hp (cylinder_lower x d n S hn anchor B side p (le_of_lt (lt_of_not_ge h))).2

variable [NeZero n]

theorem incoming_f_native_smooth (i : P043IncomingCylinderAtlas.ChartIndex) :
    ContDiffOn ℝ ∞ (fun z=> fCylinder x d n S hn anchor B false
      (P043PhysicalCylinderProjection.Incoming.projection n ((P043IncomingCylinderAtlas.charts n i).symm z)))
      (P043IncomingCylinderAtlas.charts n i).target := by
  apply ((incoming_f_smooth x d n S hn anchor B).comp_contMDiffOn
    (P043IncomingCylinderAtlas.charts n i).symm.contMDiffOn_toFun).contDiffOn.congr
  intro z hz
  exact (incoming_f_physical x d n S hn anchor B _).symm

theorem incoming_g_native_smooth (i : P043IncomingCylinderAtlas.ChartIndex) :
    ContDiffOn ℝ ∞ (fun z=> gCylinder x d n S hn anchor B false
      (P043PhysicalCylinderProjection.Incoming.projection n ((P043IncomingCylinderAtlas.charts n i).symm z)))
      (P043IncomingCylinderAtlas.charts n i).target := by
  apply ((incoming_g_smooth x d n S hn anchor B).comp_contMDiffOn
    (P043IncomingCylinderAtlas.charts n i).symm.contMDiffOn_toFun).contDiffOn.congr
  intro z hz
  exact (incoming_g_physical x d n S hn anchor B _).symm

local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_f_native_smooth (hS : S.GeometryConditions)
    (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn) :
    ContDiffOn ℝ ∞ (fun z=> fCylinder x d n S hn anchor B true
      (P043PhysicalCylinderProjection.Outgoing.projection x d n ((P043OutgoingCylinderAtlas.charts x d n hn i).symm z)))
      (P043OutgoingCylinderAtlas.charts x d n hn i).target := by
  letI := outgoingBoundaryChartedSpace x d n hn
  apply ((outgoing_f_smooth x d n S hn anchor B hS).comp_contMDiffOn
    (P043OutgoingCylinderAtlas.charts x d n hn i).symm.contMDiffOn_toFun).contDiffOn.congr
  intro z hz
  exact (outgoing_f_physical x d n S hn anchor B _).symm

theorem outgoing_g_native_smooth (hS : S.GeometryConditions)
    (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn) :
    ContDiffOn ℝ ∞ (fun z=> gCylinder x d n S hn anchor B true
      (P043PhysicalCylinderProjection.Outgoing.projection x d n ((P043OutgoingCylinderAtlas.charts x d n hn i).symm z)))
      (P043OutgoingCylinderAtlas.charts x d n hn i).target := by
  letI := outgoingBoundaryChartedSpace x d n hn
  apply ((outgoing_g_smooth x d n S hn anchor B hS).comp_contMDiffOn
    (P043OutgoingCylinderAtlas.charts x d n hn i).symm.contMDiffOn_toFun).contDiffOn.congr
  intro z hz
  exact (outgoing_g_physical x d n S hn anchor B _).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
