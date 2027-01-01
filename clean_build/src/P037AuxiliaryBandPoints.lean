import P037MatchingTensorTransport
import GG40ActualOutgoingSignedSmoothZero
import P037IncomingAuxiliaryCarrier

/-! Exact, side-specific native matching-band point maps. Original and
cylinder clocks are 2+u; both auxiliary caps use the outward clock -u.
Every inverse below is restricted to the stated open band. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandPoints
open P037Matching GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open Geometry.GG41Original Geometry.GG41 Geometry.GG01 Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

def BandOffset (γ : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (γ / 3) (2 * γ / 3), isOpen_Ioo⟩

theorem BandOffset_bounds (γ : ℝ) (hγ : 0 < γ) (s : BandOffset γ) :
    0 < s.val ∧ s.val < γ := by
  exact matching_band_positive_and_inside γ s.val hγ s.property

def CylinderBand (Y : Type*) (γ : ℝ) :=
  {p : Y × ℝ // p.2 ∈ Ioo (2 + γ / 3) (2 + 2 * γ / 3)}

def cylinderBandEquiv (Y : Type*) (γ : ℝ) :
    (Y × BandOffset γ) ≃ CylinderBand Y γ where
  toFun p := ⟨(p.1, 2 + p.2.val), (matching_band_raw_clock γ p.2.val).mpr p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2 - 2, by
    have h := p.property
    change γ / 3 < p.val.2 - 2 ∧ p.val.2 - 2 < 2 * γ / 3
    constructor <;> linarith [h.1,h.2]⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      ring
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      ring

theorem cylinderBandEquiv_clock (Y : Type*) (γ : ℝ) (p : Y × BandOffset γ) :
    (cylinderBandEquiv Y γ p).val.2 = 2 + p.2.val := rfl

/-- Reflection from the actual cap's outward signed time to the original
physical cylinder clock. The minus sign is part of the real map. -/
def capToCylinderClock (t : ℝ) : ℝ := 2 - t

theorem capToCylinderClock_derivative (t : ℝ) :
    fderiv ℝ capToCylinderClock t = -(ContinuousLinearMap.id ℝ ℝ) := by
  exact ((hasFDerivAt_const (2 : ℝ) t).sub (hasFDerivAt_id t)).fderiv.trans (by simp)

theorem capToCylinderClock_reflected (u : ℝ) : capToCylinderClock (-u) = 2 + u := by
  simp [capToCylinderClock]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def bandAttachmentTime (s : BandOffset B.gamma) : capAttachmentTimeOpen x d :=
  ⟨s.val, (BandOffset_bounds B.gamma B.gamma_pos s).1,
    (BandOffset_bounds B.gamma B.gamma_pos s).2.trans B.gamma_lt_width⟩

def bandOutgoingSmallTime (s : BandOffset B.gamma) : outgoingSmallTime B.gamma :=
  ⟨s.val, BandOffset_bounds B.gamma B.gamma_pos s⟩

def bandNegativeTime (s : BandOffset B.gamma) : gg40NegativeTime B.gamma :=
  ⟨-s.val, neg_lt_neg (BandOffset_bounds B.gamma B.gamma_pos s).2,
    neg_lt_zero.mpr (BandOffset_bounds B.gamma B.gamma_pos s).1⟩

def outgoingOriginalSeam (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    ActualOutgoingFilledSeam x d n :=
  outgoingFullProductHomeomorph x d n hn (p.1, bandAttachmentTime x d n hn S anchor B p.2)

def incomingOriginalSeam (p : UnitS3 × BandOffset B.gamma) :
    P012OriginalIncomingFullCollar x d n B.gamma :=
  ⟨incomingNativeProductHomeomorph x d n
      (p.1, bandAttachmentTime x d n hn S anchor B p.2),
    (BandOffset_bounds B.gamma B.gamma_pos p.2).2⟩

def outgoingWholeOriginalPoint (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    OriginalFullTwoCollarPoint x d B.gamma (n := n) :=
  .inr (outgoingOriginalSeam x d n hn S anchor B p)

def incomingWholeOriginalPoint (p : UnitS3 × BandOffset B.gamma) :
    OriginalFullTwoCollarPoint x d B.gamma (n := n) :=
  .inl (incomingOriginalSeam x d n hn S anchor B p)

theorem outgoingOriginalSeam_raw_clock (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    (outgoingCollarRawCylinder x d n hn (outgoingOriginalSeam x d n hn S anchor B p)).2.val =
      2 + p.2.val := by
  change (productAttachmentRawTime x d (OutgoingBoundary x d n)
    ((outgoingFullProductHomeomorph x d n hn).symm
      (outgoingFullProductHomeomorph x d n hn
        (p.1,bandAttachmentTime x d n hn S anchor B p.2)))).2.val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem incomingOriginalSeam_raw_clock (p : UnitS3 × BandOffset B.gamma) :
    (incomingCollarRawCylinder x d n (incomingOriginalSeam x d n hn S anchor B p).val).2.val =
      2 + p.2.val := by
  change (productAttachmentRawTime x d UnitS3
    ((incomingNativeProductHomeomorph x d n).symm
      (incomingNativeProductHomeomorph x d n
        (p.1,bandAttachmentTime x d n hn S anchor B p.2)))).2.val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

def outgoingCapPoint (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    ActualOutgoingAuxiliaryNativeCap x d n hn :=
  actualGG40SignedTailPosting x d n hn S anchor B
    (p.1, ⟨-p.2.val, neg_lt_neg (BandOffset_bounds B.gamma B.gamma_pos p.2).2⟩)

def incomingCapPoint (p : UnitS3 × BandOffset B.gamma) :
    P037IncomingAuxiliary.ActualIncomingNativeCap x d :=
  P037IncomingAuxiliary.tailPoint x d
    (P037IncomingAuxiliary.productLeg x d (p.1, bandAttachmentTime x d n hn S anchor B p.2))

theorem outgoingCapPoint_original_cap (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    actualOutgoingNativeClosedCoreMap x d n hn
      (actualGG40SignedNegativeCap x d n hn S anchor B
        (p.1,bandNegativeTime x d n hn S anchor B p.2)) =
      outgoingCapPoint x d n hn S anchor B p :=
  actualGG40SignedNegativeCap_eq_gluedPoint x d n hn S anchor B _

theorem outgoingCapPoint_accepted_cap (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    actualOutgoingNativeClosedCoreMap x d n hn
      (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
        (p.1,bandOutgoingSmallTime x d n hn S anchor B p.2)) =
      outgoingCapPoint x d n hn S anchor B p := by
  have hp := outgoingCapPoint_original_cap x d n hn S anchor B p
  have hraw : actualGG40SignedNegativeCap x d n hn S anchor B
      (p.1,bandNegativeTime x d n hn S anchor B p.2) =
      outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
        (p.1,bandOutgoingSmallTime x d n hn S anchor B p.2) := by
    apply congrArg (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact neg_neg p.2.val
  rwa [hraw] at hp

theorem incomingCapPoint_original_cap (p : UnitS3 × BandOffset B.gamma) :
    P037IncomingAuxiliary.capPoint x d
      (incomingAttachmentCapPoint x d (p.1,bandAttachmentTime x d n hn S anchor B p.2)) =
      incomingCapPoint x d n hn S anchor B p :=
  P037IncomingAuxiliary.actual_native_seam x d n _

theorem outgoingCapPoint_injective : Injective (outgoingCapPoint x d n hn S anchor B) := by
  intro p q hpq
  have h := (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).injective hpq
  apply Prod.ext
  · exact congrArg (fun z : OutgoingBoundary x d n × gg40SignedTailTime B.gamma => z.1) h
  · apply Subtype.ext
    have ht := congrArg (fun z => z.2.val) h
    change -p.2.val = -q.2.val at ht
    exact neg_injective ht

theorem incomingCapPoint_injective : Injective (incomingCapPoint x d n hn S anchor B) := by
  intro p q hpq
  have h := (P037IncomingAuxiliary.tailPoint_isOpenEmbedding x d).injective hpq
  have hprod := (P037IncomingAuxiliary.productLeg_isOpenEmbedding x d).injective h
  apply Prod.ext
  · exact congrArg (fun z : UnitS3 × capAttachmentTimeOpen x d => z.1) hprod
  · exact Subtype.ext (congrArg (fun z => z.2.val) hprod)

abbrev OutgoingCapBand := range (outgoingCapPoint x d n hn S anchor B)
abbrev IncomingCapBand := range (incomingCapPoint x d n hn S anchor B)

/-- The only cap inverse in the matching construction has precisely this
band as its domain, so no cap tip or full-cap point is sent to a cylinder. -/
def outgoingCapBandEquiv :
    (OutgoingBoundary x d n × BandOffset B.gamma) ≃ OutgoingCapBand x d n hn S anchor B :=
  Equiv.ofInjective (outgoingCapPoint x d n hn S anchor B)
    (outgoingCapPoint_injective x d n hn S anchor B)

def incomingCapBandEquiv :
    (UnitS3 × BandOffset B.gamma) ≃ IncomingCapBand x d n hn S anchor B :=
  Equiv.ofInjective (incomingCapPoint x d n hn S anchor B)
    (incomingCapPoint_injective x d n hn S anchor B)

def outgoingCapCylinderBandEquiv :
    OutgoingCapBand x d n hn S anchor B ≃ CylinderBand (OutgoingBoundary x d n) B.gamma :=
  (outgoingCapBandEquiv x d n hn S anchor B).symm.trans
    (cylinderBandEquiv (OutgoingBoundary x d n) B.gamma)

def incomingCapCylinderBandEquiv :
    IncomingCapBand x d n hn S anchor B ≃ CylinderBand UnitS3 B.gamma :=
  (incomingCapBandEquiv x d n hn S anchor B).symm.trans (cylinderBandEquiv UnitS3 B.gamma)

theorem outgoingCapCylinderBandEquiv_point (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    outgoingCapCylinderBandEquiv x d n hn S anchor B
      (outgoingCapBandEquiv x d n hn S anchor B p) =
      cylinderBandEquiv (OutgoingBoundary x d n) B.gamma p := by
  exact congrArg (cylinderBandEquiv (OutgoingBoundary x d n) B.gamma)
    ((outgoingCapBandEquiv x d n hn S anchor B).symm_apply_apply p)

theorem incomingCapCylinderBandEquiv_point (p : UnitS3 × BandOffset B.gamma) :
    incomingCapCylinderBandEquiv x d n hn S anchor B
      (incomingCapBandEquiv x d n hn S anchor B p) =
      cylinderBandEquiv UnitS3 B.gamma p := by
  exact congrArg (cylinderBandEquiv UnitS3 B.gamma)
    ((incomingCapBandEquiv x d n hn S anchor B).symm_apply_apply p)

theorem matching_band_away_from_signed_zero (s : BandOffset B.gamma) : -s.val < 0 :=
  neg_lt_zero.mpr (BandOffset_bounds B.gamma B.gamma_pos s).1

#print axioms outgoingWholeOriginalPoint
#print axioms incomingWholeOriginalPoint
#print axioms outgoingCapPoint_accepted_cap
#print axioms incomingCapPoint_original_cap
#print axioms outgoingCapCylinderBandEquiv
#print axioms incomingCapCylinderBandEquiv
#print axioms capToCylinderClock_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandPoints
