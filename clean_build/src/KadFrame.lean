import ActualJacobian
import GaugeSign
import QuarterWedge
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

open scoped BigOperators
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDSectors
open EndpointIndexContracts
open ASDNormalConventions
open ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.ContractRevision20261029
open P030Original
open P026OriginalContext

namespace Knot036.Chart

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (i : Q.D7.native.Chart) (z : E4)


open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open Geometry.GG02.Reentry983
open Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809
open P044GlobalKad
open P044NativeKad
open P044NativeKadD8
local notation "κ" => chartDensity x d n S hS hAb pos anchor hn Q hR i z
local notation "g" => Q.D8.metric.tensor i z
local notation "e" => EuclideanSpace.basisFun (Fin 4) ℝ
local notation "c" => ((1/(8*Real.pi^2)):ℝ)
local notation "qt" => quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z
local notation "density" => (c * (qt) (e)) / Real.sqrt (metricGram (e).toBasis (g)).det

private theorem gauge_cancel (t h r : ℝ) (hh : h*h = 1) :
    c * (h * t) / (h * r) = c * t / r := by
  have h0 : h ≠ 0 := by intro e₀; rw [e₀,zero_mul] at hh; exact zero_ne_one hh
  rw [mul_left_comm, mul_div_mul_left _ _ h0]

theorem kad_normal (hz : z ∈ Q.D7.native.domain i) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩))) :
    κ = density := by
  let t := retained984Weight x d n S p a.val
  let L := retained950NativeGauge t
  have hs := P030ExactHodge.retainedOriginalFullOrientationSign x d n S hn anchor Q i p a hi z hz
  have hv : normalD8SignedVolume x d n S anchor hn Q i p a z =
      axis953Sign t * Real.sqrt (metricGram (e).toBasis (g)).det := by
    change NativeNormalFullCoverOrientation.actualNormalFullCoverOrientationSign
      S.completion n (S.atlas.charts p).chart (L.symm z) *
      Real.sqrt (Matrix.of (fun j k : Fin 4 => (g) (L ((e) j)) (L ((e) k)))).det = _
    erw [pull_volume (g) L, gauge_absolute t,one_mul]
    exact congrArg (fun r => r * Real.sqrt (metricGram (e).toBasis (g)).det) hs
  rw [chartDensity_normal x d n S hS hAb pos anchor hn Q hR i p a hi,
    normalDensity_same_D8 x d n S hS hAb pos anchor hn Q hR i p a hi,
    hv,quarter_change x d n S hS hAb pos anchor hn Q hR i z L,gauge_det t]
  exact gauge_cancel _ _ _ (axis953_sign_sq t)

theorem kad_ordinary (hz : z ∈ Q.D7.native.domain i)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩))) :
    κ = density := by
  have hu := nativeOrdinaryDomain_mem x d n S anchor hn Q i q a hi z hz
  have hs : NativeCovariantCalculus.nativeScalarOrientationSign
      (orientationForm S.completion (P026Ordinary.ordinaryPoint x d S q a z)
        (ordinaryOriginalPhysicalBasis x d n S Q.D7.charts.beta q a z hu)) = 1 := by
    k036_done P030ExactHodge.ordinaryOriginalOrientationSign x d n S hn anchor Q i q a hi z hz
  rw [chartDensity_ordinary x d n S hS hAb pos anchor hn Q hR i q a hi z hz]
  unfold ordinaryPH01SignedDensity ordinaryD8SignedVolume
  rw [hs,one_mul]
  rfl

theorem kad_chart (hz : z ∈ Q.D7.native.domain i) : κ = density := by
  have hcap (ht : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i)) :
      κ = density := by
    rw [chartDensity_cap x d n S hS hAb pos anchor hn Q hR i ht,
      P030PH01.quarterCurvatureSix_cap_zero x d n S hS hAb pos anchor hn Q hR i ht,
      mul_zero,zero_div]
  cases hi : Q.D7.charts.finite.index i with
  | inl q => apply hcap; rw [hi]; trivial
  | inr j =>
    cases j with
    | inl q => apply hcap; rw [hi]; trivial
    | inr j =>
      cases j with
      | inl q => exact kad_normal x d n S hS hAb pos anchor hn Q hR i z hz _ _ hi
      | inr q => exact kad_ordinary x d n S hS hAb pos anchor hn Q hR i z hz _ _ hi

theorem quarter_frame (hz : z ∈ Q.D7.native.domain i) :
    c * (qt) (P038Geometry.actualTangentFrame Q.D8.metric i z) = κ := by
  let L : Frame4 := P038Geometry.actualTangentFrameCLE Q.D8.metric i z
  obtain ⟨hD,hL,hV,_⟩ := actual_jacobian x d n S anchor hn Q i z hz
  have ht : (fun j => L ((e) j)) = P038Geometry.actualTangentFrame Q.D8.metric i z := funext hL
  erw [← ht,quarter_change x d n S hS hAb pos anchor hn Q hR i z L,
    kad_chart x d n S hS hAb pos anchor hn Q hR i z hz, ← hV]
  unfold volumeFactor
  have rearr (r u : ℝ) (hr : 0 < r) : c * (r * u) = c * u / |r|⁻¹ := by
    rw [abs_of_pos hr, div_inv_eq_mul]; ring
  k036_done rearr (LinearMap.det L.toLinearEquiv.toLinearMap) ((qt) (e)) hD

#print axioms kad_normal
#print axioms kad_ordinary
#print axioms kad_chart
#print axioms quarter_frame
end Knot036.Chart
end
