import P037OriginalSourceBandRegions
import GG39bActualCoarseBoundary

/-! The literal full-native SOURCE-side matching images are open in the
unchanged original retained attachment. Native boundary surjectivity proves
the exact side/clock description, including branch axes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceBands
open P037BandPoints P037FullOriginalBand GG39bOriginalEnds
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def retainedSideBand (side : Bool) : Set (capAttachmentOriginalPiece x d S.completion) :=
  {q | q.val∈actualEndOpen S.completion side ∧
    actualAttachedTime d.disk q.val∈Ioo (2+B.gamma/3) (2+2*B.gamma/3)}

theorem retainedSideBand_isOpen (side : Bool) :
    IsOpen (retainedSideBand x d n hn S anchor B side) :=
  ((actualEndOpen S.completion side).isOpen.preimage continuous_subtype_val).inter
    (isOpen_Ioo.preimage ((actualAttachedTime_continuous d.disk).comp continuous_subtype_val))

theorem incomingSourceBand_eq_image :
    incomingSourceBand x d n hn S anchor B =
      rightInclusion (actualTwoCapOverlap x d S.completion) ''
        retainedSideBand x d n hn S anchor B false := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨incomingRetainedPoint x d n hn S anchor B p,⟨?_,?_⟩,rfl⟩
    · exact incoming_in_actual_end x d n S (p.1,rawTime x d n hn S anchor B p.2)
    · exact incoming_exact_band x d n hn S anchor B B.gamma rfl p
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨v,hv⟩ := hr.1
    have hclock : v.2.val∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
      have h := hr.2
      rw [←hv,actualAttachedTime_openEnd_all] at h
      exact h
    let s : BandOffset B.gamma := ⟨v.2.val-2,by
      constructor <;> linarith [hclock.1,hclock.2]⟩
    obtain ⟨y,hy⟩ := incomingNativeSphereMap_surjective n hn v.1
    refine ⟨(y,s),?_⟩
    apply congrArg (rightInclusion (actualTwoCapOverlap x d S.completion))
    apply Subtype.ext
    change openEndMap false (incomingNativeSphereMap n y,rawTime x d n hn S anchor B s)=r.val
    have ht : rawTime x d n hn S anchor B s=v.2 := by
      apply Subtype.ext
      change 2+(v.2.val-2)=v.2.val
      ring
    rw [hy,ht]
    exact hv

theorem outgoingSourceBand_eq_image :
    outgoingSourceBand x d n hn S anchor B =
      rightInclusion (actualTwoCapOverlap x d S.completion) ''
        retainedSideBand x d n hn S anchor B true := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨outgoingRetainedPoint x d n hn S anchor B p,⟨?_,?_⟩,rfl⟩
    · exact outgoing_in_actual_end x d n S (p.1,rawTime x d n hn S anchor B p.2)
    · exact outgoing_exact_band x d n hn S anchor B B.gamma rfl p
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨v,hv⟩ := hr.1
    have hclock : v.2.val∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
      have h := hr.2
      rw [←hv,actualAttachedTime_openEnd_all] at h
      exact h
    let s : BandOffset B.gamma := ⟨v.2.val-2,by
      constructor <;> linarith [hclock.1,hclock.2]⟩
    obtain ⟨y,hy⟩ := GG39bBoundaryDescent.outgoingProjection_surjective x d n v.1
    refine ⟨(y,s),?_⟩
    apply congrArg (rightInclusion (actualTwoCapOverlap x d S.completion))
    apply Subtype.ext
    change openEndMap true (GG39bBoundaryDescent.outgoingProjection x d n y,rawTime x d n hn S anchor B s)=r.val
    have ht : rawTime x d n hn S anchor B s=v.2 := by
      apply Subtype.ext
      change 2+(v.2.val-2)=v.2.val
      ring
    rw [hy,ht]
    exact hv

theorem incomingSourceBand_isOpen : IsOpen (incomingSourceBand x d n hn S anchor B) := by
  rw [incomingSourceBand_eq_image]
  exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).isOpenMap _
    (retainedSideBand_isOpen x d n hn S anchor B false)

theorem outgoingSourceBand_isOpen : IsOpen (outgoingSourceBand x d n hn S anchor B) := by
  rw [outgoingSourceBand_eq_image]
  exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).isOpenMap _
    (retainedSideBand_isOpen x d n hn S anchor B true)

#print axioms incomingSourceBand_eq_image
#print axioms outgoingSourceBand_eq_image
#print axioms incomingSourceBand_isOpen
#print axioms outgoingSourceBand_isOpen
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceBands
