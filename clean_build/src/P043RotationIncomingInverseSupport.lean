import P043RotationActualCapSupports
import P053E29OriginalIncomingPhysicalProjection
import P043RotationIncomingDeckArrow

/-! Compact support of the actual incoming inverse column in the genuine
radial E4 uniformizer, obtained from the original finite physical cover. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingInverseSupport
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG41Original Geometry.GG02 Geometry.GG02.Incoming809
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart incoming949_chart_exact)
open P043RotationActualCapSupports P043IncomingPhysicalProjection P037IncomingDeckOrientation
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (B : GG41OriginalSelection x d n S hn anchor)
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor B

def supportSet : Set E4 := incomingNativeCover n ⁻¹'
  ((Subtype.val : incomingCapBall→E4) '' incomingCoarseSet x d n S hn anchor B)

theorem supportSet_compact : IsCompact (supportSet x d n S hn anchor B) :=
  P043RotationFiniteOrbitProper.compact_preimage
    (fun k : ZMod n=>(originalLinearAction n k).toHomeomorph) (incomingNativeCover n)
    (incomingNativeCover_continuous n) (cover_isOpenMap n)
    (incomingNativeCover_surjective n (NeZero.pos n)) (full_fibre n)
    ((incomingCoarseSet_compact x d n S hn anchor B).image continuous_subtype_val)

theorem supportSet_domain (a : incomingCapBall) : supportSet x d n S hn anchor B⊆
    (incoming949Chart x d n S hn a).domain := by
  rintro z ⟨p,hp,he⟩
  change z∈(incoming863InverseChart a).source
  rw [(incoming949_chart_exact a).1]
  apply Metric.mem_ball.mpr
  rw [dist_zero_right]
  have hpball : p.val ∈ Metric.ball (0 : E4) 1 := p.property
  have hpn : ‖p.val‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using hpball
  rw [he,incomingNativeCover_norm] at hpn
  exact hpn

theorem cutoff_zero (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn a).domain)
    (hK : z∉supportSet x d n S hn anchor B) :
    g ((incoming949Chart x d n S hn a).projection z)=0 := by
  by_contra h
  let p := incoming863InverseChart a z
  have hp : p.val=z := (incoming949_chart_exact a).2.2 z hz
  have hg : incoming x d n S (incomingNativeBallMap n p)∈tsupport g := by
    apply subset_closure
    exact h
  apply hK
  refine ⟨incomingNativeBallMap n p,⟨hg,⟨incomingNativeBallMap n p,rfl⟩⟩,?_⟩
  change incomingNativeCover n p.val=incomingNativeCover n z
  rw [hp]

#print axioms supportSet_compact
#print axioms supportSet_domain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingInverseSupport
