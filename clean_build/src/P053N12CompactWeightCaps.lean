import P053N12OriginalOutgoingCoarseProjection
import P053N12OriginalN01CapWeights
import P037OutgoingCapDeckReadback
import GG39bBoundaryDescent
/-! The two constructed auxiliary-cap weights descend through their actual
finite branched projections. Their positive coarse values read back to the
unchanged full native balls, including every ramification-axis point. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open P037IncomingAuxiliary P037IncomingGeometry
open P037ActualNative P037OriginalFlat
open Geometry Geometry.GG02.Outgoing809 Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037OutgoingOriginalCap P037OutgoingCapDeck
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem incomingFinite_cap (k : ZMod n) (a : incomingCapBall) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k (capPoint x d a) =
      capPoint x d ((P026GG28CapAssociated.incomingAction n hn).act k a) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have h : Semiconj (capPoint x d) (incomingMetricDeck n 1) (positiveDeck x d n) :=
    fun p => (positiveDeck_cap x d n p).symm
  change nativeIterateHomeomorph (positiveDeck x d n) k.val (capPoint x d a) = _
  rw [nativeIterateHomeomorph_apply,←h.iterate_right k.val a,incomingMetricDeck_iterate]
  rfl

def incomingNativeCapValue (delta mu : ℝ) (p : incomingCapBall) : ℝ :=
  P043N01CapWeights.Incoming.value x d n hn S anchor B delta mu (capPoint x d p)

theorem incomingNativeCapValue_fibre (delta mu : ℝ) (p q : incomingCapBall)
    (hpq : incomingNativeBallMap n p=incomingNativeBallMap n q) :
    incomingNativeCapValue x d n hn S anchor B delta mu p =
      incomingNativeCapValue x d n hn S anchor B delta mu q := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  obtain ⟨k,hk⟩ := P026GG28CapAssociated.incomingAction_fibre n hn q p hpq
  have h := P043N01CapWeights.Incoming.value_signed x d n hn S anchor B delta mu k
    (capPoint x d q)
  rw [incomingFinite_cap x d n hn S anchor B,hk] at h
  exact h

def incomingCoarseValue (delta mu : ℝ) : incomingCapBall → ℝ :=
  GG39bBoundaryDescent.descend (incomingNativeBallMap n) (incomingNativeBallMap_surjective n hn)
    (incomingNativeCapValue x d n hn S anchor B delta mu)

theorem incomingCoarseValue_readback (delta mu : ℝ) (p : incomingCapBall) :
    incomingCoarseValue x d n hn S anchor B delta mu (incomingNativeBallMap n p)=
      incomingNativeCapValue x d n hn S anchor B delta mu p :=
  GG39bBoundaryDescent.descend_readback _ _ _
    (incomingNativeCapValue_fibre x d n hn S anchor B delta mu) p

theorem incomingCoarseValue_positive (delta mu : ℝ) (p : incomingCapBall) :
    0 < incomingCoarseValue x d n hn S anchor B delta mu p :=
  P043N01CapWeights.Incoming.value_positive x d n hn S anchor B delta mu _

def outgoingNativeCapValue (delta mu : ℝ) (p : actual962FullPiece x d n) : ℝ :=
  P043N01CapWeights.Outgoing.value x d n hn S hS anchor B delta mu
    (leftInclusion (outgoingActualNativeOverlap x d n hn) (capIndex x d n p))

theorem outgoingCapIterate_val (r : ℕ) (a : nativeAuxCapInterior x d n) :
    (capIterate x d n r a).val=(capFilledPositiveDeck x d n)^[r] a.val := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change ((outgoingActualPositiveDeckInterior x d n)^[r+1] a).val = _
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (capFilledPositiveDeck x d n) ih

theorem outgoingNativeCapValue_fibre (delta mu : ℝ) (p q : actual962FullPiece x d n)
    (hpq : outgoingCoarseProjection x d n p=outgoingCoarseProjection x d n q) :
    outgoingNativeCapValue x d n hn S hS anchor B delta mu p =
      outgoingNativeCapValue x d n hn S hS anchor B delta mu q := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hbase : capBranchedProjection x d n p.val=capBranchedProjection x d n q.val := by
    apply Subtype.ext
    exact congrArg (fun z : capAttachmentBall x d => z.val) hpq
  obtain ⟨k,hk⟩ := (Geometry.GG02.originalFullCapProjection_fiber_iff_orbit x d n hn p.val q.val).mp hbase
  have he : capIterate x d n k.val (capIndex x d n q)=capIndex x d n p := by
    apply Subtype.ext
    exact (outgoingCapIterate_val x d n k.val (capIndex x d n q)).trans hk.symm
  have hkval : (k.val : ZMod n).val=k.val := ZMod.val_natCast_of_lt k.isLt
  have h := P043N01CapWeights.Outgoing.value_signed x d n hn S hS anchor B delta mu (k.val : ZMod n)
    (leftInclusion (outgoingActualNativeOverlap x d n hn) (capIndex x d n q))
  rw [finite_cap_posting x d n hn S anchor B hS,hkval,he] at h
  exact h

def outgoingCoarseValue (delta mu : ℝ) : capAttachmentBall x d → ℝ :=
  GG39bBoundaryDescent.descend (outgoingCoarseProjection x d n)
    (outgoingCoarseProjection_surjective x d n)
    (outgoingNativeCapValue x d n hn S hS anchor B delta mu)

theorem outgoingCoarseValue_readback (delta mu : ℝ) (p : actual962FullPiece x d n) :
    outgoingCoarseValue x d n hn S hS anchor B delta mu (outgoingCoarseProjection x d n p)=
      outgoingNativeCapValue x d n hn S hS anchor B delta mu p :=
  GG39bBoundaryDescent.descend_readback _ _ _
    (outgoingNativeCapValue_fibre x d n hn S hS anchor B delta mu) p

theorem outgoingCoarseValue_positive (delta mu : ℝ) (p : capAttachmentBall x d) :
    0<outgoingCoarseValue x d n hn S hS anchor B delta mu p :=
  P043N01CapWeights.Outgoing.value_positive x d n hn S hS anchor B delta mu _

def coarseCapValue (delta mu : Bool → ℝ) : actualTwoCapPieces x d → ℝ :=
  Sum.elim (outgoingCoarseValue x d n hn S hS anchor B (delta true) (mu true))
    (incomingCoarseValue x d n hn S anchor B (delta false) (mu false))

theorem coarseCapValue_positive (delta mu : Bool → ℝ) (p : actualTwoCapPieces x d) :
    0<coarseCapValue x d n hn S hS anchor B delta mu p := by
  cases p with
  | inl q => exact outgoingCoarseValue_positive x d n hn S hS anchor B _ _ q
  | inr q => exact incomingCoarseValue_positive x d n hn S anchor B _ _ q

#print axioms incomingCoarseValue_readback
#print axioms outgoingCoarseValue_readback
#print axioms coarseCapValue_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
