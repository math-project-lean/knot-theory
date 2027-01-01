import P053N12OriginalN01CapWeights
import P053N12OriginalCylinderNativeWeights
import P053N12OriginalEndReadback
/-! Literal N01 equalities at the original points. The admitted original
rate is conditional on the original reducibility predicate; the two cap
outward rates remain independent. These are the exact nonzero rotation
entries' weight cancellations, not bounded-ratio assumptions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01ActualWeightMatching
open NativePositiveWeights P043N01 KnotHolonomy.P043OriginalWeight
open P037BandPoints P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry.GG41Original Geometry.GG41Product
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def bandPositiveTime (s : BandOffset B.gamma) : Completion.PositiveTime :=
  ⟨2+s.val,by
    have hs : 0<s.val := (BandOffset_bounds B.gamma B.gamma_pos s).1
    change 0<2+s.val
    linarith only [hs]⟩

theorem bandPositiveTime_gt_one (s : BandOffset B.gamma) :
    1<(bandPositiveTime x d n hn S anchor B s).val := by
  have hs : 0<s.val := (BandOffset_bounds B.gamma B.gamma_pos s).1
  change 1<2+s.val
  linarith only [hs]

namespace Incoming
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=delta) false

theorem original_common_band (p : IncomingBoundary × BandOffset B.gamma) :
    (originalBaseWeight S hphi).val
      (GG39bOriginalEnds.incomingPosting x d n
        (p.1,bandPositiveTime x d n hn S anchor B p.2))=
      Real.exp (-rate*(2+p.2.val)) :=
  GG39bOriginalEnds.incoming_original_weight x d n S hphi _
    (bandPositiveTime_gt_one x d n hn S anchor B p.2)

theorem cap_original_common_band (mu : ℝ) (p : IncomingBoundary × BandOffset B.gamma) :
    (P043N01CapWeights.Incoming.weight x d n hn S anchor B rate mu).val
      (incomingCapPoint x d n hn S anchor B p)=
    (originalBaseWeight S hphi).val
      (GG39bOriginalEnds.incomingPosting x d n
        (p.1,bandPositiveTime x d n hn S anchor B p.2)) := by
  rw [original_common_band x d n hn S anchor B hphi p]
  exact P043N01CapWeights.Incoming.value_common_band x d n hn S anchor B rate mu p

theorem cylinder_original_active_tail (mu : ℝ) (p : IncomingBoundary × Completion.PositiveTime)
    (hp : 2+B.gamma/3≤p.2.val) :
    (P043N01CylinderChannels.Incoming.weight B.gamma rate mu).val (p.1,p.2.val)=
      (originalBaseWeight S hphi).val (GG39bOriginalEnds.incomingPosting x d n p) := by
  have hg : 0<B.gamma := B.gamma_pos
  rw [GG39bOriginalEnds.incoming_original_weight x d n S hphi p (by linarith only [hp,hg])]
  exact signedCylinderValue_upper (gamma:=B.gamma) B.gamma_pos rate mu (by linarith only [hp,hg])

theorem cap_cylinder_active_tail (mu : ℝ) (q : ShortTail B.gamma)
    (hq : -5*B.gamma/6≤q.2.val) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (P043N01CapWeights.Incoming.weight x d n hn S anchor B rate mu).val ((shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le) q)=
      (P043N01CylinderChannels.Incoming.weight B.gamma rate mu).val (q.1,2-q.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P043N01CapWeights.Incoming.value_posted x d n hn S anchor B rate mu q hq
end Incoming

namespace Outgoing
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=delta) true

theorem original_common_band (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    (originalBaseWeight S hphi).val
      (GG39bOriginalEnds.outgoingPosting x d n
        (p.1,bandPositiveTime x d n hn S anchor B p.2))=
      Real.exp (-rate*(2+p.2.val)) :=
  GG39bOriginalEnds.outgoing_original_weight x d n S hphi _
    (bandPositiveTime_gt_one x d n hn S anchor B p.2)

theorem cap_original_common_band (mu : ℝ) (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    (P043N01CapWeights.Outgoing.weight x d n hn S hS anchor B rate mu).val
      (outgoingCapPoint x d n hn S anchor B p)=
    (originalBaseWeight S hphi).val
      (GG39bOriginalEnds.outgoingPosting x d n
        (p.1,bandPositiveTime x d n hn S anchor B p.2)) := by
  rw [original_common_band x d n hn S anchor B hphi p]
  exact P043N01CapWeights.Outgoing.value_common_band x d n hn S hS anchor B rate mu p

theorem cylinder_original_active_tail (mu : ℝ) (p : OutgoingBoundary x d n × Completion.PositiveTime)
    (hp : 2+B.gamma/3≤p.2.val) :
    (P043N01CylinderChannels.Outgoing.weight x d n hn B.gamma rate mu).val (p.1,p.2.val)=
      (originalBaseWeight S hphi).val (GG39bOriginalEnds.outgoingPosting x d n p) := by
  have hg : 0<B.gamma := B.gamma_pos
  rw [GG39bOriginalEnds.outgoing_original_weight x d n S hphi p (by linarith only [hp,hg])]
  exact signedCylinderValue_upper (gamma:=B.gamma) B.gamma_pos rate mu (by linarith only [hp,hg])

theorem cap_cylinder_active_tail (mu : ℝ) (q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma)
    (hq : -5*B.gamma/6≤q.2.val) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (P043N01CapWeights.Outgoing.weight x d n hn S hS anchor B rate mu).val ((outgoingTailPosting x d n hn S anchor B hS) q)=
      (P043N01CylinderChannels.Outgoing.weight x d n hn B.gamma rate mu).val (q.1,2-q.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043N01CapWeights.Outgoing.value_posted x d n hn S hS anchor B rate mu q hq
end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01ActualWeightMatching
