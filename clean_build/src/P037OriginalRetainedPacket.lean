import P037OriginalFullNativePacket

/-! ORIGINAL A full normal-cover packets, including branch points, enter a
real retained normalized native chart through its unchanged 950 gauge.
The source Hodge is the historical full-cover matrix, the source metric is
the actual original normal metric, and both tangent slots use that gauge.
The fibre remains the actual original adjoint coordinates here; the genuine
GG28 family transition is applied only in the following cap-arrow port. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFullNative
open P026Hodge P030ExactHodge P037Hodge P037BandFields P037Matching
open Geometry Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeNormalFullCoverOrientation NativeEuclideanMetricTensor NativeNormalCoverLeviCivita

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (gcap : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (i : D7.native.Chart) (p : Completion.Surface d.disk)
  (a : retained949Domain x d n S p)
  (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
  (z : E4) (hz : z∈D7.native.domain i)

local notation "L" => retained950NativeGauge (retained984Weight x d n S p a.val)

include hi hz in
theorem retainedSourceSign :
    sourceSign x d n S p ((L).symm z)=axis953Sign (retained984Weight x d n S p a.val) := by
  have hdom : z∈(retained809NormalizedChart x d n S hn D7.charts.beta p a).domain := by
    have h := hz
    rw [GG07Data.literal_domain] at h
    change z∈(normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at h
    rw [hi] at h
    exact h
  have hp := retained809_normalized_positive x d n S hn D7.charts.beta p a z hdom
  change nativeScalarOrientationSign (retained984Weight x d n S p ((L).symm z)) = _
  have hs := axis953_sign_sq (retained984Weight x d n S p a.val)
  rcases mul_pos_iff.mp hp with hp | hp
  · have he : axis953Sign (retained984Weight x d n S p a.val)=1 := by nlinarith [hp.1]
    rw [he]
    exact if_pos hp.2
  · have he : axis953Sign (retained984Weight x d n S p a.val) = -1 := by nlinarith [hp.1]
    rw [he]
    exact if_neg (not_lt_of_ge hp.2.le)

include hi hz in
theorem retainedSourceSign_square : (sourceSign x d n S p ((L).symm z))^2=1 := by
  rw [retainedSourceSign x d n S hn D7 i p a hi z hz,pow_two]
  exact axis953_sign_sq _

include hi hz in
theorem retainedSourceCalibration :
    0 < sourceSign x d n S p ((L).symm z) * (L).symm.toLinearMap.det * (1:ℝ) := by
  rw [retainedSourceSign x d n S hn D7 i p a hi z hz,gauge1097_symm_det,mul_one]
  rw [axis953_sign_sq]
  norm_num

include hi in
theorem retainedSourceMetric (v w : E4) :
    sourceTensor x d n S hS p ((L).symm z) ((L).symm v) ((L).symm w) =
      D8.metric.tensor i z v w :=
  (P026SelectedDerivative.retained_metric_read x d S hS hn gcap D7 D8 i p a hi z v w).symm

/-- Genuine original A→retained-native scalar/source-one/SD2 equivalence.
Its type retains the original full-cover Hodge and actual native metric. -/
def retainedPacket :=
  (calibratedPacket (V:=V) x d n S hS p ((L).symm z)).trans
    (calibratedScalarOneSD nativeBasis (D8.metric.tensor i z)
      (sourceTensor x d n S hS p ((L).symm z)) (L).symm (LinearIsometryEquiv.refl ℝ V)
      1 (sourceSign x d n S p ((L).symm z)) (by norm_num)
      (retainedSourceSign_square x d n S hn D7 i p a hi z hz)
      (retainedSourceCalibration x d n S hn D7 i p a hi z hz)
      (fun v w => retainedSourceMetric x d n S hS hn gcap D7 D8 i p a hi z v w))

theorem retainedPacket_scalar (s : OriginalFullPacket (V:=V) x d n S p ((L).symm z)) :
    (retainedPacket x d n S hS hn gcap D7 D8 i p a hi z hz s).1=s.1 := rfl

theorem retainedPacket_one_slot (s : OriginalFullPacket (V:=V) x d n S p ((L).symm z)) (v : E4) :
    (retainedPacket x d n S hS hn gcap D7 D8 i p a hi z hz s).2.1 v=s.2.1 ((L).symm v) := rfl

theorem retainedPacket_two_slots (s : OriginalFullPacket (V:=V) x d n S p ((L).symm z))
    (v : Fin 2 → E4) :
    (retainedPacket x d n S hS hn gcap D7 D8 i p a hi z hz s).2.2.val v=
      s.2.2.val (fun k => (L).symm (v k)) := rfl

def retainedPacket_left_inverse :=
  (retainedPacket (V:=V) x d n S hS hn gcap D7 D8 i p a hi z hz).symm_apply_apply

def retainedPacket_right_inverse :=
  (retainedPacket (V:=V) x d n S hS hn gcap D7 D8 i p a hi z hz).apply_symm_apply

include hS hi in
/-- The genuine dependent field equivalence on the whole retained native
chart. Restrictions to the exact original band use the same pointwise map. -/
def retainedFieldCopy :
    (∀ q : D7.native.domain i,
      OriginalFullPacket (V:=V) x d n S p ((L).symm q.val)) ≃
    (∀ q : D7.native.domain i, Packet (V:=V) (D8.metric.tensor i q.val) 1) :=
  Equiv.piCongrRight (fun q => retainedPacket x d n S hS hn gcap D7 D8 i p a hi q.val q.property)

theorem retainedFieldCopy_scalar
    (s : ∀ q : D7.native.domain i, OriginalFullPacket (V:=V) x d n S p ((L).symm q.val))
    (q : D7.native.domain i) :
    (retainedFieldCopy x d n S hS hn gcap D7 D8 i p a hi s q).1=(s q).1 := rfl

theorem retainedFieldCopy_one_slot
    (s : ∀ q : D7.native.domain i, OriginalFullPacket (V:=V) x d n S p ((L).symm q.val))
    (q : D7.native.domain i) (v : E4) :
    (retainedFieldCopy x d n S hS hn gcap D7 D8 i p a hi s q).2.1 v=(s q).2.1 ((L).symm v) := rfl

theorem retainedFieldCopy_two_slots
    (s : ∀ q : D7.native.domain i, OriginalFullPacket (V:=V) x d n S p ((L).symm q.val))
    (q : D7.native.domain i) (v : Fin 2 → E4) :
    (retainedFieldCopy x d n S hS hn gcap D7 D8 i p a hi s q).2.2.val v=
      (s q).2.2.val (fun k => (L).symm (v k)) := rfl

#print axioms retainedSourceSign
#print axioms retainedSourceMetric
#print axioms retainedPacket
#print axioms retainedPacket_two_slots
#print axioms retainedFieldCopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFullNative
