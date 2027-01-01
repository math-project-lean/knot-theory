import P053N12CompactWeightOriginal
import P053N12CompactWeightCollars
import P037FullOriginalBandMembership
/-! Exact original/core/cap readbacks of the new compact same-Q weight. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P043OriginalWeight
open GG39bOriginalNative GG39bOriginalEnds
open P037BandPoints P037FullOriginalBand
open Geometry.GG41Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  {reducible : Bool→Prop} {delta : Bool→ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight) (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem value_original_low (rates : Bool→ℝ) (p : capAttachmentOriginalPiece x d S.completion)
    (hp : actualAttachedTime d.disk p.val≤2+2*B.gamma/3) :
    value x d n S hn anchor B hphi hS rates mu (copy x d n S p)=
      (originalBaseWeight S hphi).val p.val :=
  compactValue_original_low x d n S hn anchor B hphi _ p hp

theorem value_original_openCore (p : capAttachmentOriginalPiece x d S.completion)
    (hp : actualAttachedTime d.disk p.val<2+5*B.gamma/6) :
    (originalCompactWeight x d n S hn hS anchor B hphi mu).val (copy x d n S p)=
      (originalBaseWeight S hphi).val p.val := by
  by_cases hlow : actualAttachedTime d.disk p.val≤2+2*B.gamma/3
  · exact value_original_low x d n S hn hS anchor B hphi mu _ p hlow
  · have hg : 0<B.gamma := B.gamma_pos
    obtain ⟨q,rfl⟩ := retained_far_parameter x d n S p (by linarith)
    apply compactValue_overlap_of_equal x d n S hn anchor B hphi _ _ (actualTwoCapPoint x d q)
      (GG39bOriginalSeam.seam_exact x d n S q)
    apply coarseCapValue_original_collar x d n hn S hS anchor B hphi mu q
    · rw [parameter_height] at hlow
      linarith
    · rw [parameter_height] at hp
      linarith

theorem cutoff_zero_outside_openCore (p : ActualTwoCapAttachment x d S.completion)
    (hp : p∉openCore x d n S (compactLevels x d n S hn anchor B)) :
    (compactCutoff x d n S hn anchor B).scalar p=0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hp ((compactCutoff x d n S hn anchor B).support h))

theorem value_cap_outside_openCore (p : actualTwoCapPieces x d)
    (hp : leftInclusion (actualTwoCapOverlap x d S.completion) p∉
      openCore x d n S (compactLevels x d n S hn anchor B)) :
    (originalCompactWeight x d n S hn hS anchor B hphi mu).val
      (leftInclusion (actualTwoCapOverlap x d S.completion) p)=
      coarseCapValue x d n hn S hS anchor B (effectiveRate (reducible:=reducible) (delta:=delta)) mu p :=
  compactValue_left_of_zero x d n S hn anchor B hphi _
    (coarseCapValue_positive x d n hn S hS anchor B _ mu) p
    (cutoff_zero_outside_openCore x d n S hn anchor B _ hp)

theorem value_upper_seam (q : actualTwoCapParameters x d)
    (hq : 2*B.gamma/3≤parameterOffset x d q) :
    (originalCompactWeight x d n S hn hS anchor B hphi mu).val
      (leftInclusion (actualTwoCapOverlap x d S.completion) (actualTwoCapPoint x d q))=
      coarseCapValue x d n hn S hS anchor B (effectiveRate (reducible:=reducible) (delta:=delta)) mu
        (actualTwoCapPoint x d q) := by
  by_cases hhigh : parameterOffset x d q<5*B.gamma/6
  · rw [GG39bOriginalSeam.seam_exact,value_original_openCore x d n S hn hS anchor B hphi mu]
    · exact (coarseCapValue_original_collar x d n hn S hS anchor B hphi mu q
        (by have hg : 0<B.gamma := B.gamma_pos; linarith) hhigh.le).symm
    · rw [parameter_height]
      linarith
  · apply value_cap_outside_openCore x d n S hn hS anchor B hphi mu
    rintro ⟨p,hp,he⟩
    have heq : p=actualTwoCapOriginalPoint x d S.completion q :=
      (copy_isOpenEmbedding x d n S).injective (he.trans (GG39bOriginalSeam.seam_exact x d n S q))
    rw [heq] at hp
    change actualAttachedTime d.disk (actualTwoCapOriginalPoint x d S.completion q).val <
      2+5*B.gamma/6 at hp
    rw [parameter_height] at hp
    linarith

theorem incoming_common_band (p : UnitS3×BandOffset B.gamma) :
    (originalCompactWeight x d n S hn hS anchor B hphi mu).val
      (copy x d n S (incomingRetainedPoint x d n hn S anchor B p))=
      P043N01CapWeights.Incoming.value x d n hn S anchor B (effectiveRate (reducible:=reducible) (delta:=delta) false)
        (mu false) (P037BandPoints.incomingCapPoint x d n hn S anchor B p) := by
  have hg : 0<B.gamma := B.gamma_pos
  have hp : actualAttachedTime d.disk (incomingRetainedPoint x d n hn S anchor B p).val≤2+2*B.gamma/3 := by
    change actualAttachedTime d.disk (incomingPoint x d n hn S anchor B p)≤2+2*B.gamma/3
    rw [incoming_raw_clock]
    have h : p.2.val<2*B.gamma/3 := p.2.property.2
    linarith
  change value x d n S hn anchor B hphi hS _ mu _=_
  rw [value_original_low x d n S hn hS anchor B hphi mu _ _ hp,
    P043N01CapWeights.Incoming.value_common_band]
  exact incoming_original_weight x d n S hphi (p.1,rawTime x d n hn S anchor B p.2)
    (by change 1<2+p.2.val; have h := (BandOffset_bounds B.gamma B.gamma_pos p.2).1; linarith)

theorem outgoing_common_band (p : OutgoingBoundary x d n×BandOffset B.gamma) :
    (originalCompactWeight x d n S hn hS anchor B hphi mu).val
      (copy x d n S (outgoingRetainedPoint x d n hn S anchor B p))=
      P043N01CapWeights.Outgoing.value x d n hn S hS anchor B (effectiveRate (reducible:=reducible) (delta:=delta) true)
        (mu true) (P037BandPoints.outgoingCapPoint x d n hn S anchor B p) := by
  have hp : actualAttachedTime d.disk (outgoingRetainedPoint x d n hn S anchor B p).val≤2+2*B.gamma/3 := by
    change actualAttachedTime d.disk (outgoingPoint x d n hn S anchor B p)≤2+2*B.gamma/3
    rw [outgoing_raw_clock]
    have h : p.2.val<2*B.gamma/3 := p.2.property.2
    linarith
  change value x d n S hn anchor B hphi hS _ mu _=_
  rw [value_original_low x d n S hn hS anchor B hphi mu _ _ hp,
    P043N01CapWeights.Outgoing.value_common_band]
  exact outgoing_original_weight x d n S hphi (p.1,rawTime x d n hn S anchor B p.2)
    (by change 1<2+p.2.val; have h := (BandOffset_bounds B.gamma B.gamma_pos p.2).1; linarith)

#print axioms value_original_openCore
#print axioms value_upper_seam
#print axioms incoming_common_band
#print axioms outgoing_common_band

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
