import Registered984Positive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry987
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapShrunkCover
open GG01 GG25Canonical GG02

open GG06.Rescue809 GG02.Reentry981 GG02.Reentry982 GG02.Reentry983 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion
def retained987BaseSign (hn:0<n) (p:Completion.Surface d.disk)
    (bp:retained949Domain x d n S p) (a:ℝ):Set (ActualTwoCapAttachment x d S.completion) :=
  (retained949Chart x d n hn S p bp).projection '' retained984SignOpen x d n S p a

theorem retained987_base_sign_open (hn:0<n) (p:Completion.Surface d.disk)
    (bp:retained949Domain x d n S p) (a:ℝ):
    IsOpen (retained987BaseSign x d n S hn p bp a) := by
  exact (retained949Chart x d n hn S p bp).projection_open _
    (retained984_sign_open x d n S p a) inter_subset_left

theorem retained987_base_sign_iff (hn:0<n) (p:Completion.Surface d.disk)
    (bp:retained949Domain x d n S p) (a:ℝ) (z:Model 4)
    (hz:z∈retained949Domain x d n S p):
    (retained949Chart x d n hn S p bp).projection z∈retained987BaseSign x d n S hn p bp a ↔
      z∈retained984SignOpen x d n S p a := by
  constructor
  · rintro ⟨w,hw,heq⟩
    obtain ⟨k,hk⟩ := (retained949Chart x d n hn S p bp).projection_fibres w z hw.1 hz |>.mp heq
    have hm:=retained984_sign_deck_mem x d n S p a k w hw
    exact hk ▸ hm
  · intro h
    exact ⟨z,h,rfl⟩

theorem retained987_positive_center_base (hn:0<n) (p:Completion.Surface d.disk)
    (bp:retained949Domain x d n S p) (z:retained949Domain x d n S p):
    let a:=retained984Weight x d n S p z.val
    IsOpen (retained987BaseSign x d n S hn p bp a) ∧
    (retained949Chart x d n hn S p bp).projection z.val∈retained987BaseSign x d n S hn p bp a ∧
    ∀v∈retained949Domain x d n S p,
      (retained949Chart x d n hn S p bp).projection v∈retained987BaseSign x d n S hn p bp a →
        0<axis953Sign a * retained984Weight x d n S p v := by
  let a:=retained984Weight x d n S p z.val
  refine ⟨retained987_base_sign_open x d n S hn p bp a,?_,?_⟩
  · apply (retained987_base_sign_iff x d n S hn p bp a z.val z.property).mpr
    refine ⟨z.property,?_⟩
    exact axis953_sign_at_center
      ((GG06.Reentry981.source910_cover_evaluated_density S.completion n (S.atlas.charts p).chart).2 z.val z.property.1)
  · intro v hv h
    exact ((retained987_base_sign_iff x d n S hn p bp a v hv).mp h).2
#print axioms retained987_base_sign_open
#print axioms retained987_base_sign_iff
#print axioms retained987_positive_center_base
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry987
