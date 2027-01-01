import K036OutgoingMixed
import ReverseMatched
import CylinderRanks
import CapSupport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back.Local
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P043CoreCapCylinderRefinementTarget Knot036.Atlas P043RotationRestrictedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043QuotientAtlasAllRefinement
open P043CoreCapCylinderAlternatingTransport
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I
    (charts I C base base_zero base_add dichotomy) base X)
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "V0" => nativeFibres x d S hS hAb anchor A0
local notation "B0" => nativeCoefficients x d S hS hAb anchor A0
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A0
local notation "Ro1" => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I Cs base D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A0 2
local notation "Ra1" => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26 I Cs base D 2
local notation "OC" q => OrderedCore x d S hS hAb anchor I C covers q
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I Cs base D q

variable (g0 : NativeMetricData (ofDiffeomorphicCover I C covers))
  (g1 : NativeMetricData (P043LocalQuotientAtlas.atlas I
    (charts I C base base_zero base_add dichotomy) base D))
  (hmetric : ∀(p : Index I C) (z : NativeE 4),g1.tensor p z=g0.tensor p.1 z)
local notation "H0" => P039ActualCapHodge.nativeData x d S hS hAb anchor A0 g0 nativeBasis
local notation "TC0" => ActualNativeCores.Target A0 V0 B0 Ra0 H0 (Ro0 0)


local notation "up" => upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
local notation "lower" => downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
local notation "signedFor" => OrderedSigned x d S hS hAb anchor D26 I C covers base
local notation "inc0" => NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2)
local notation "inc1" => NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2)
local notation "down" => downTarget x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D g0 g1 hmetric

theorem ordered_injective (q : ℕ) : Function.Injective (runLinear ((up) q)) := by
  intro s t h
  apply NativeCompactCore.ext_on
  intro p z hz
  have hs := upOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D q s p z hz
  have ht := upOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D q t p z hz
  exact hs.symm.trans ((congrArg (fun a : OC q => a.val p.1 z) h).trans ht)

theorem down_cancel {q : ℕ} (s : OC q) (hs : (signedFor) s) :
    runLinear ((up) q) ((lower) s hs) = s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := pointIndex I C i z hz
  have hp := pointIndex_target I C base base_zero base_add dichotomy i z hz
  exact (upOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D q ((lower) s hs) p z hp).trans
    (downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs p z hp)

theorem down_alt (s : TC0) (h0 : (signedFor) s.1) (h2 : (signedFor) ((inc0) s.2.val)) :
    (inc1) ((down) s h0 h2).2.val = (lower) ((inc0) s.2.val) h2 := by
  apply NativeCompactCore.ext_on
  intro p z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have h := downTwo_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s.2.val h2 p z hz
  have h' := downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ h2 p z hz
  change (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s.2.val h2).val p z v = _
  rw [h,h']
  rfl

theorem down_target_cancel (s : TC0) (h0 : (signedFor) s.1) (h2 : (signedFor) ((inc0) s.2.val)) :
    runLinear ((up) 0) ((down) s h0 h2).1 = s.1 ∧
    runLinear ((up) 2) ((inc1) ((down) s h0 h2).2.val) = (inc0) s.2.val := by
  rw [down_alt]
  exact ⟨down_cancel x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ h0,down_cancel x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ h2⟩

#print axioms ordered_injective
#print axioms down_cancel
#print axioms down_alt
#print axioms down_target_cancel
end Knot036.Back.Local
end
