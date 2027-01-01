import P053OriginalCapPostedWeight
import P037IncomingOriented
import P053E29OriginalOutgoingOriented
import P037ActualTensorConnections
import P037IncomingAuxiliaryMeasure
import P053OriginalCapTopology

/-! Weights on the two literal original C19 caps. The signed tail, deck
period, manifold and cover are all the frozen original constructions. The
scalar rate is retained exactly, and both the global signed law and the
literal outward exponential law are proved from those constructions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapWeights
open NativePositiveWeights P037OriginalFlat P037ActualNative P037NativeAtlas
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
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local instance : LocallyCompactSpace (ActualIncomingNativeCap x d) := by
  letI := actualChartedSpace x d
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _
local instance : SigmaCompactSpace (ActualIncomingNativeCap x d) :=
  GG39bActualCaps.sigmaCompact_of_height (endHeight x d) (endHeight_sublevel_compact x d)
local notation "f" => shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "U" => shortTime B.gamma
local notation "cap" => range (capPoint x d)
local notation "hcap" => (capPoint_isOpenEmbedding x d).isOpen_range
local notation "T" => positiveDeck x d n
local notation "tau" => shortTailRotation B.gamma (deckCircle n 1)

private theorem cover :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    cap ∪ (f).target = univ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rw [← (f).toPartialEquiv.image_source_eq_target,
    shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le, Set.image_univ]
  change range (capPoint x d) ∪ range (shortTailPoint x d B.gamma B.gamma_lt_width.le) = univ
  exact cap_shortTail_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le

private theorem outward (q : ShortTail B.gamma) (hq : 0≤q.2.val) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (f) q∉cap := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rintro ⟨a,ha⟩
  exact true_outward_not_cap x d a (tailInclusion x d B.gamma B.gamma_lt_width.le q) hq ha

/-- The original incoming cap exponential, on its own original carrier. -/
def value (delta : ℝ) : ActualIncomingNativeCap x d → ℝ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P039ActualPostedWeight.value (𝓡 4) (𝓡 3) U f cap hcap (cover x d n hn S anchor B) T n delta


theorem value_positive (delta : ℝ) (p : ActualIncomingNativeCap x d) :
    0<value x d n hn S anchor B delta p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P039ActualPostedWeight.value_positive _ _ _ _ _ _ _ _ _ _ _


theorem value_smooth (delta : ℝ) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
   
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (value x d n hn S anchor B delta) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P039ActualPostedWeight.value_smooth (𝓡 4) (𝓡 3) U f cap hcap (cover x d n hn S anchor B)
    T (nativeRotation_short_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le (deckCircle n 1)) n delta

theorem value_signed (delta : ℝ) (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
   
    value x d n hn S anchor B delta
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p) =
    value x d n hn S anchor B delta p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  change P039ActualPostedWeight.value (𝓡 4) (𝓡 3) U f cap hcap (cover x d n hn S anchor B)
      T n delta (nativeFiniteDeck T k p) = _
  rw [nativeFiniteDeck, nativeIterateHomeomorph_apply]
  exact P039ActualPostedWeight.value_iterate (𝓡 4) (𝓡 3) U f cap hcap (cover x d n hn S anchor B)
    T n (positiveDeck_period x d n hn) delta k.val p

theorem value_posted (delta : ℝ) (q : ShortTail B.gamma) (hq : 0≤q.2.val) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
   
    value x d n hn S anchor B delta ((f) q) = Real.exp (delta*q.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P039ActualPostedWeight.value_outward (𝓡 4) (𝓡 3) U f
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    cap hcap (cover x d n hn S anchor B) T n hn tau
    (nativeRotation_shortTail x d B.gamma B.gamma_lt_width.le (deckCircle n 1))
    (fun _ => rfl) (outward x d n hn S anchor B) delta q hq

theorem value_outward (delta : ℝ) (q : P037IncomingMeasure.ClosedTail) :
    value x d n hn S anchor B delta (P037IncomingMeasure.closedTailPoint x d q) =
      Real.exp (delta*q.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let qt : ShortTail B.gamma := (q.1,⟨q.2.val,(neg_lt_zero.mpr B.gamma_pos).trans_le q.2.property⟩)
  exact value_posted x d n hn S anchor B delta qt q.2.property

#print axioms value
#print axioms value_smooth
#print axioms value_signed
#print axioms value_outward
local notation "nativeCharts" => P037OrientedGeometry.charts (𝓡 4)
  (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "nativeCovers" => P037OrientedGeometry.charts_cover (𝓡 4)
  (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)

/-- The decaying native BaseWeight matches the fixed I13 physical transport
and original normalized conjugation convention. Its rate is exactly delta. -/
def weight (delta : ℝ) : BaseWeight (P037IncomingOriented.nativeAtlas
    x d B.gamma B.gamma_pos B.gamma_lt_width.le) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P039ActualPostedWeight.nativeBaseWeight (𝓡 4) nativeCharts nativeCovers
    (value x d n hn S anchor B (-delta))
    (value_positive x d n hn S anchor B (-delta))
    (value_smooth x d n hn S anchor B (-delta))

theorem weight_signed (delta : ℝ) (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
   
    (weight x d n hn S anchor B delta).val
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k p) =
    (weight x d n hn S anchor B delta).val p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact value_signed x d n hn S anchor B (-delta) k p


theorem weight_outward (delta : ℝ) (q : P037IncomingMeasure.ClosedTail) :
    (weight x d n hn S anchor B delta).val (P037IncomingMeasure.closedTailPoint x d q) =
      Real.exp (-delta*q.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact value_outward x d n hn S anchor B (-delta) q


theorem weight_continuous (delta : ℝ) :
    Continuous (weight x d n hn S anchor B delta).val := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact (value_smooth x d n hn S anchor B (-delta)).continuous


theorem weight_bound (delta : ℝ) (hdelta : 0≤delta) (p : ActualIncomingNativeCap x d) :
    (weight x d n hn S anchor B delta).val p ≤ Real.exp (delta*B.gamma) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have h := P039ActualPostedWeight.decay_value_bound (𝓡 4) (𝓡 3) U f cap hcap
    (cover x d n hn S anchor B) T n hn delta hdelta (-B.gamma)
    (neg_nonpos.mpr B.gamma_pos.le) (fun t => t.property.le) p
  simpa only [weight, P039ActualPostedWeight.nativeBaseWeight, value, neg_mul_neg] using h

#print axioms weight
#print axioms weight_bound
#print axioms weight_signed
#print axioms weight_outward


end Incoming

namespace Outgoing
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : LocallyCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  P037OutgoingMeasure.outgoingNative_locallyCompact x d n hn
local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d n hn
local notation "f" => outgoingTailPosting x d n hn S anchor B hS
local notation "U" => gg40SignedTailTime B.gamma
local notation "cap" => range (leftInclusion (outgoingActualNativeOverlap x d n hn))
local notation "hcap" => (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isOpen_range
local notation "T" => outgoingActualPositiveDeck x d n hn
local notation "tau" => P037OutgoingDeck.shortTailDeck x d n hn S anchor B

private theorem cover :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    cap ∪ (f).target = univ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  rw [← (f).toPartialEquiv.image_source_eq_target,
    outgoingTailPosting_source x d n hn S anchor B hS, Set.image_univ]
  change cap ∪ range (actualGG40SignedTailPosting x d n hn S anchor B) = univ
  exact actualGG40SignedTailPosting_cover x d n hn S anchor B

private theorem outward (q : OutgoingBoundary x d n × U) (hq : 0≤q.2.val) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (f) q∉cap := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  rintro ⟨a,ha⟩
  exact (not_lt_of_ge hq) (actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B q a ha)

/-- The original outgoing cap exponential, on the actual native signed seam. -/
def value (delta : ℝ) : ActualOutgoingAuxiliaryNativeCap x d n hn → ℝ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact P039ActualPostedWeight.value 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f cap hcap (cover x d n hn S hS anchor B) T n delta


theorem value_positive (delta : ℝ) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    0<value x d n hn S hS anchor B delta p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact P039ActualPostedWeight.value_positive _ _ _ _ _ _ _ _ _ _ _


theorem value_smooth (delta : ℝ) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
   
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (value x d n hn S hS anchor B delta) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact P039ActualPostedWeight.value_smooth 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f cap hcap (cover x d n hn S hS anchor B)
    T (P037OutgoingDeck.positiveDeck_smooth x d n hn S anchor B hS) n delta

theorem value_signed (delta : ℝ) (k : ZMod n) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
   
    value x d n hn S hS anchor B delta (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p) =
    value x d n hn S hS anchor B delta p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  change P039ActualPostedWeight.value 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f cap hcap (cover x d n hn S hS anchor B)
      T n delta (nativeFiniteDeck (outgoingActualPositiveDeckHomeomorph x d n hn) k p) = _
  rw [nativeFiniteDeck, nativeIterateHomeomorph_apply]
  exact P039ActualPostedWeight.value_iterate 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f cap hcap (cover x d n hn S hS anchor B)
    T n (outgoingActualPositiveDeck_iterate_period x d n hn) delta k.val p

theorem value_posted (delta : ℝ) (q : OutgoingBoundary x d n × U) (hq : 0≤q.2.val) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
   
    value x d n hn S hS anchor B delta ((f) q) = Real.exp (delta*q.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact P039ActualPostedWeight.value_outward 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f
    (outgoingTailPosting_source x d n hn S anchor B hS)
    cap hcap (cover x d n hn S hS anchor B) T n hn tau
    (P037OutgoingDeck.shortTailDeck_posting x d n hn S anchor B)
    (fun _ => rfl) (outward x d n hn S hS anchor B) delta q hq

theorem value_outward (delta : ℝ) (q : OriginalOutgoingNativeClosedTail x d n) :
    value x d n hn S hS anchor B delta (actualOutgoingNativeClosedTailMap x d n hn q) =
      Real.exp (delta*q.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  let qt : OutgoingBoundary x d n × U :=
    (q.1,⟨q.2.val,(neg_lt_zero.mpr B.gamma_pos).trans_le q.2.property⟩)
  exact value_posted x d n hn S hS anchor B delta qt q.2.property

#print axioms value
#print axioms value_smooth
#print axioms value_signed
#print axioms value_outward
local notation "nativeCharts" => P037OrientedGeometry.charts 𝓘(ℝ,E4)
  (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
  (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
local notation "nativeCovers" => P037OrientedGeometry.charts_cover 𝓘(ℝ,E4)
  (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
  (P037OutgoingCalibration.calibration x d n hn S anchor B hS)
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)

/-- Same selected outgoing cap, signed posting, orientation and original delta. -/
def weight (delta : ℝ) : BaseWeight
    (P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact P039ActualPostedWeight.nativeBaseWeight 𝓘(ℝ,E4) nativeCharts nativeCovers
    (value x d n hn S hS anchor B (-delta))
    (value_positive x d n hn S hS anchor B (-delta))
    (value_smooth x d n hn S hS anchor B (-delta))

theorem weight_signed (delta : ℝ) (k : ZMod n) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
   
    (weight x d n hn S hS anchor B delta).val (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k p) =
    (weight x d n hn S hS anchor B delta).val p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact value_signed x d n hn S hS anchor B (-delta) k p


theorem weight_outward (delta : ℝ) (q : OriginalOutgoingNativeClosedTail x d n) :
    (weight x d n hn S hS anchor B delta).val (actualOutgoingNativeClosedTailMap x d n hn q) =
      Real.exp (-delta*q.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact value_outward x d n hn S hS anchor B (-delta) q


theorem weight_continuous (delta : ℝ) :
    Continuous (weight x d n hn S hS anchor B delta).val := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  exact (value_smooth x d n hn S hS anchor B (-delta)).continuous


theorem weight_bound (delta : ℝ) (hdelta : 0≤delta) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    (weight x d n hn S hS anchor B delta).val p ≤ Real.exp (delta*B.gamma) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI := P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS
  have h := P039ActualPostedWeight.decay_value_bound 𝓘(ℝ,E4) 𝓘(ℝ,BoundaryCoord) U f cap hcap
    (cover x d n hn S hS anchor B) T n hn delta hdelta (-B.gamma)
    (neg_nonpos.mpr B.gamma_pos.le) (fun t => t.property.le) p
  simpa only [weight, P039ActualPostedWeight.nativeBaseWeight, value, neg_mul_neg] using h

#print axioms weight
#print axioms weight_bound
#print axioms weight_signed
#print axioms weight_outward


end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapWeights
