import P053OriginalCapWeights
import P037ActualProductDeckCoordinates
import P037ActualBandDiffeomorphs
import GG39bActualFiniteBoundary
import P053N12OriginalCapWeightSplice
/-! N01 constructs the two weights on the literal P039 caps by a compact
positive multiplier.  Every geometric/channel field is the original one.
The common collar is exactly the retained profile; the independent actual
outward rate and original finite deck action are preserved. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CapWeights
open NativePositiveWeights P037OriginalFlat P037ActualNative P037NativeAtlas P043N01
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17 Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local notation "f" => shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "U" => shortTime B.gamma
local notation "A" => P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le

def value (delta mu : ℝ) : ActualIncomingNativeCap x d → ℝ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact capSplicedValue (𝓡 4) (𝓡 3) U f B.gamma delta mu
    (P039ActualCapWeights.Incoming.value x d n hn S anchor B (-mu))

theorem value_positive (delta mu : ℝ) (p : ActualIncomingNativeCap x d) :
    0<value x d n hn S anchor B delta mu p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact capSplicedValue_positive (𝓡 4) (𝓡 3) U f B.gamma delta mu _
    (P039ActualCapWeights.Incoming.value_positive x d n hn S anchor B (-mu)) p

theorem value_smooth (delta mu : ℝ) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (value x d n hn S anchor B delta mu) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  apply capSplicedValue_smooth (𝓡 4) (𝓡 3) U f
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    B.gamma delta mu _ B.gamma_pos
  · intro t ht
    change -B.gamma<t
    have hg : 0<B.gamma := B.gamma_pos
    linarith only [ht.1,hg]
  · exact P039ActualCapWeights.Incoming.value_positive x d n hn S anchor B (-mu)
  · exact P039ActualCapWeights.Incoming.value_smooth x d n hn S anchor B (-mu)
  · exact P039ActualCapWeights.Incoming.value_posted x d n hn S anchor B (-mu)

def logCorrection (delta mu : ℝ) : ActualIncomingNativeCap x d → ℝ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact capLogCorrection (𝓡 4) (𝓡 3) U f B.gamma delta mu
    (P039ActualCapWeights.Incoming.value x d n hn S anchor B (-mu))

theorem logCorrection_compact (delta mu : ℝ) :
    HasCompactSupport (logCorrection x d n hn S anchor B delta mu) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  apply (capLogCorrection_compact_smooth (𝓡 4) (𝓡 3) U f
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    B.gamma delta mu _ B.gamma_pos ?_
    (P039ActualCapWeights.Incoming.value_positive x d n hn S anchor B (-mu))
    (P039ActualCapWeights.Incoming.value_smooth x d n hn S anchor B (-mu))
    (P039ActualCapWeights.Incoming.value_posted x d n hn S anchor B (-mu))).1
  intro t ht
  change -B.gamma<t
  have hg : 0<B.gamma := B.gamma_pos
  linarith only [ht.1,hg]

theorem value_eq_original_mul (delta mu : ℝ) (p : ActualIncomingNativeCap x d) :
    value x d n hn S anchor B delta mu p=
      (P039ActualCapWeights.Incoming.weight x d n hn S anchor B mu).val p *
        Real.exp (logCorrection x d n hn S anchor B delta mu p) := rfl

theorem value_posted (delta mu : ℝ) (q : ShortTail B.gamma)
    (hq : -5*B.gamma/6≤q.2.val) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    value x d n hn S anchor B delta mu ((f) q)=
      signedCylinderValue B.gamma delta mu (2-q.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact capSplicedValue_posted (𝓡 4) (𝓡 3) U f
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    B.gamma delta mu _ B.gamma_pos
    (P039ActualCapWeights.Incoming.value_positive x d n hn S anchor B (-mu)) q hq

theorem value_outward (delta mu : ℝ) (q : ShortTail B.gamma) (hq : 0≤q.2.val) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    value x d n hn S anchor B delta mu ((f) q)=Real.exp (-mu*q.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rw [value_posted x d n hn S anchor B delta mu q (by have hg : 0<B.gamma := B.gamma_pos; linarith only [hg,hq])]
  exact signedCylinderValue_cap_outward B.gamma_pos delta mu hq

theorem value_larger_collar (delta mu : ℝ) (q : ShortTail B.gamma)
    (hleft : -5*B.gamma/6≤q.2.val) (hright : q.2.val≤-B.gamma/4) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    value x d n hn S anchor B delta mu ((f) q)=Real.exp (-delta*(2-q.2.val)) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rw [value_posted x d n hn S anchor B delta mu q hleft]
  exact signedCylinderValue_upper (gamma:=B.gamma) B.gamma_pos delta mu (by
    change 2+B.gamma/4≤2-q.2.val
    linarith only [hright])

theorem value_common_band (delta mu : ℝ) (p : UnitS3 × P037BandPoints.BandOffset B.gamma) :
    value x d n hn S anchor B delta mu (P037BandPoints.incomingCapPoint x d n hn S anchor B p)=
      Real.exp (-delta*(2+p.2.val)) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let q : ShortTail B.gamma := (p.1,⟨-p.2.val,by
    exact neg_lt_neg (P037BandPoints.BandOffset_bounds B.gamma B.gamma_pos p.2).2⟩)
  have he : (f) q=P037BandPoints.incomingCapPoint x d n hn S anchor B p := by
    rw [shortTailPosting_value]
    apply congrArg (P037IncomingAuxiliary.tailPoint x d)
    exact Prod.ext rfl (Subtype.ext rfl)
  rw [←he,value_larger_collar x d n hn S anchor B delta mu q]
  · congr 1
    change -delta*(2-(-p.2.val))=-delta*(2+p.2.val)
    ring
  · change -5*B.gamma/6≤-p.2.val
    have hs : p.2.val<2*B.gamma/3 := p.2.property.2
    have hg : 0<B.gamma := B.gamma_pos
    linarith only [hs,hg]
  · change -p.2.val≤-B.gamma/4
    have hs : B.gamma/3<p.2.val := p.2.property.1
    have hg : 0<B.gamma := B.gamma_pos
    linarith only [hs,hg]

theorem value_signed (delta mu : ℝ) (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    value x d n hn S anchor B delta mu
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p)=
      value x d n hn S anchor B delta mu p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  apply capSplicedValue_invariant (𝓡 4) (𝓡 3) U f
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    B.gamma delta mu _
    (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k)
    (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k).injective
    (fun q => (P037ActualProductDeck.incomingBoundaryAction n k q.1,q.2))
  · intro q
    obtain ⟨y,hy⟩ := (P037ActualProductDeck.incomingBoundaryAction n k).surjective q.1
    exact ⟨(y,q.2),Prod.ext hy rfl⟩
  · exact P037ActualProductDeck.incomingTail_action n x d B.gamma B.gamma_pos B.gamma_lt_width.le k
  · intro q; rfl
  · exact P039ActualCapWeights.Incoming.value_signed x d n hn S anchor B (-mu) k

local notation "nativeCharts" => P037OrientedGeometry.charts (𝓡 4)
  (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "nativeCovers" => P037OrientedGeometry.charts_cover (𝓡 4)
  (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)

def weight (delta mu : ℝ) : BaseWeight A := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P039ActualPostedWeight.nativeBaseWeight (𝓡 4) nativeCharts nativeCovers
    (value x d n hn S anchor B delta mu)
    (value_positive x d n hn S anchor B delta mu)
    (value_smooth x d n hn S anchor B delta mu)

theorem weight_signed (delta mu : ℝ) (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (weight x d n hn S anchor B delta mu).val
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p)=
      (weight x d n hn S anchor B delta mu).val p :=
  value_signed x d n hn S anchor B delta mu k p

#print axioms value_outward
#print axioms value_common_band
#print axioms value_signed
#print axioms weight
end Incoming

namespace Outgoing
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : CompactSpace (OutgoingBoundary x d n) :=
  GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)
local notation "f" => outgoingTailPosting x d n hn S anchor B hS
local notation "U" => gg40SignedTailTime B.gamma
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS

def value (delta mu : ℝ) : ActualOutgoingAuxiliaryNativeCap x d n hn → ℝ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact capSplicedValue 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f B.gamma delta mu
    (P039ActualCapWeights.Outgoing.value x d n hn S hS anchor B (-mu))

theorem value_positive (delta mu : ℝ) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    0<value x d n hn S hS anchor B delta mu p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact capSplicedValue_positive 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f B.gamma delta mu _
    (P039ActualCapWeights.Outgoing.value_positive x d n hn S hS anchor B (-mu)) p

theorem value_smooth (delta mu : ℝ) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (value x d n hn S hS anchor B delta mu) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply capSplicedValue_smooth 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f
    (outgoingTailPosting_source x d n hn S anchor B hS)
    B.gamma delta mu _ B.gamma_pos
  · intro t ht
    change -B.gamma<t
    have hg : 0<B.gamma := B.gamma_pos
    linarith only [ht.1,hg]
  · exact P039ActualCapWeights.Outgoing.value_positive x d n hn S hS anchor B (-mu)
  · exact P039ActualCapWeights.Outgoing.value_smooth x d n hn S hS anchor B (-mu)
  · exact P039ActualCapWeights.Outgoing.value_posted x d n hn S hS anchor B (-mu)

def logCorrection (delta mu : ℝ) : ActualOutgoingAuxiliaryNativeCap x d n hn → ℝ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact capLogCorrection 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f B.gamma delta mu
    (P039ActualCapWeights.Outgoing.value x d n hn S hS anchor B (-mu))

theorem logCorrection_compact (delta mu : ℝ) :
    HasCompactSupport (logCorrection x d n hn S hS anchor B delta mu) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply (capLogCorrection_compact_smooth 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f
    (outgoingTailPosting_source x d n hn S anchor B hS)
    B.gamma delta mu _ B.gamma_pos ?_
    (P039ActualCapWeights.Outgoing.value_positive x d n hn S hS anchor B (-mu))
    (P039ActualCapWeights.Outgoing.value_smooth x d n hn S hS anchor B (-mu))
    (P039ActualCapWeights.Outgoing.value_posted x d n hn S hS anchor B (-mu))).1
  intro t ht
  change -B.gamma<t
  have hg : 0<B.gamma := B.gamma_pos
  linarith only [ht.1,hg]

theorem value_eq_original_mul (delta mu : ℝ) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    value x d n hn S hS anchor B delta mu p=
      (P039ActualCapWeights.Outgoing.weight x d n hn S hS anchor B mu).val p *
        Real.exp (logCorrection x d n hn S hS anchor B delta mu p) := rfl

theorem value_posted (delta mu : ℝ) (q : OutgoingBoundary x d n × U)
    (hq : -5*B.gamma/6≤q.2.val) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    value x d n hn S hS anchor B delta mu ((f) q)=
      signedCylinderValue B.gamma delta mu (2-q.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact capSplicedValue_posted 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f
    (outgoingTailPosting_source x d n hn S anchor B hS)
    B.gamma delta mu _ B.gamma_pos
    (P039ActualCapWeights.Outgoing.value_positive x d n hn S hS anchor B (-mu)) q hq

theorem value_outward (delta mu : ℝ) (q : OutgoingBoundary x d n × U) (hq : 0≤q.2.val) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    value x d n hn S hS anchor B delta mu ((f) q)=Real.exp (-mu*q.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rw [value_posted x d n hn S hS anchor B delta mu q (by have hg : 0<B.gamma := B.gamma_pos; linarith only [hg,hq])]
  exact signedCylinderValue_cap_outward B.gamma_pos delta mu hq

theorem value_larger_collar (delta mu : ℝ) (q : OutgoingBoundary x d n × U)
    (hleft : -5*B.gamma/6≤q.2.val) (hright : q.2.val≤-B.gamma/4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    value x d n hn S hS anchor B delta mu ((f) q)=Real.exp (-delta*(2-q.2.val)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rw [value_posted x d n hn S hS anchor B delta mu q hleft]
  exact signedCylinderValue_upper (gamma:=B.gamma) B.gamma_pos delta mu (by
    change 2+B.gamma/4≤2-q.2.val
    linarith only [hright])

theorem value_common_band (delta mu : ℝ)
    (p : OutgoingBoundary x d n × P037BandPoints.BandOffset B.gamma) :
    value x d n hn S hS anchor B delta mu (P037BandPoints.outgoingCapPoint x d n hn S anchor B p)=
      Real.exp (-delta*(2+p.2.val)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let q : OutgoingBoundary x d n × U := (p.1,⟨-p.2.val,by
    exact neg_lt_neg (P037BandPoints.BandOffset_bounds B.gamma B.gamma_pos p.2).2⟩)
  have he : (f) q=P037BandPoints.outgoingCapPoint x d n hn S anchor B p := rfl
  rw [←he,value_larger_collar x d n hn S hS anchor B delta mu q]
  · congr 1
    change -delta*(2-(-p.2.val))=-delta*(2+p.2.val)
    ring
  · change -5*B.gamma/6≤-p.2.val
    have hs : p.2.val<2*B.gamma/3 := p.2.property.2
    have hg : 0<B.gamma := B.gamma_pos
    linarith only [hs,hg]
  · change -p.2.val≤-B.gamma/4
    have hs : B.gamma/3<p.2.val := p.2.property.1
    have hg : 0<B.gamma := B.gamma_pos
    linarith only [hs,hg]

theorem value_signed (delta mu : ℝ) (k : ZMod n) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    value x d n hn S hS anchor B delta mu (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p)=
      value x d n hn S hS anchor B delta mu p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply capSplicedValue_invariant 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f
    (outgoingTailPosting_source x d n hn S anchor B hS)
    B.gamma delta mu _
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k).injective
    (fun q => (P037ActualProductDeck.outgoingBoundaryAction n x d hn k q.1,q.2))
  · intro q
    obtain ⟨y,hy⟩ := (P037ActualProductDeck.outgoingBoundaryAction n x d hn k).surjective q.1
    exact ⟨(y,q.2),Prod.ext hy rfl⟩
  · exact P037ActualProductDeck.outgoingTail_action n x d hn S anchor B hS k
  · intro q; rfl
  · exact P039ActualCapWeights.Outgoing.value_signed x d n hn S hS anchor B (-mu) k

local notation "nativeCharts" => P037OrientedGeometry.charts 𝓘(ℝ,E4)
  (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
  (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
local notation "nativeCovers" => P037OrientedGeometry.charts_cover 𝓘(ℝ,E4)
  (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
  (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)

def weight (delta mu : ℝ) : BaseWeight A := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P039ActualPostedWeight.nativeBaseWeight 𝓘(ℝ,E4) nativeCharts nativeCovers
    (value x d n hn S hS anchor B delta mu)
    (value_positive x d n hn S hS anchor B delta mu)
    (value_smooth x d n hn S hS anchor B delta mu)

theorem weight_signed (delta mu : ℝ) (k : ZMod n) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (weight x d n hn S hS anchor B delta mu).val (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p)=
      (weight x d n hn S hS anchor B delta mu).val p :=
  value_signed x d n hn S hS anchor B delta mu k p

#print axioms value_outward
#print axioms value_common_band
#print axioms value_signed
#print axioms weight
end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CapWeights
