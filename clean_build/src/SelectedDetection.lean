import K036OutgoingMixed
import SelectedFull
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1030000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "R" => D29.tensor.ordered
local notation "Ra" => D29.tensor.alternating 2
local notation "O[" q "]" => NativeCompactCore.Core D7.native
  (fun i => NativeOrdered 4 q (F i)) ((R) q).toNativeLinearTransport

variable (H : NativeHodgeTwoData D7.native (selectedFibre x d n S hS hAb anchor hn D7))
   (s : ActualNativeCores.Target D7.native (selectedFibre x d n S hS hAb anchor hn D7)
     D28.native (D29.tensor.alternating 2) H (D29.tensor.ordered 0))

open P043RotationCanonicalSection
local notation "stage" => sectionOut x d n S hS hAb anchor hn D7 D28 D29 H
local notation "allV" => full x d n S hS hAb anchor hn D7 D28 D29 H
variable (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g D7.charts.beta)

include g D5 in
theorem full_zero_read (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i) :
    ((allV) s).scalar (D7.charts.finite.index i) z = e i (s.1.val i z Fin.elim0) := by
  have hdom := P043RotationSelectedSource.sourceDomain_all x d n S hn D7 g D5
    (D7.charts.finite.index i) z hz
  k036_done scalar_on_source ((stage) s) i z hdom

include g D5 in
theorem full_two_read (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i) :
    ((allV) s).two (D7.charts.finite.index i) z =
      (e i).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (s.2.val.val i z) := by
  have hdom := P043RotationSelectedSource.sourceDomain_all x d n S hn D7 g D5
    (D7.charts.finite.index i) z hz
  k036_done two_on_source ((stage) s) i z hdom

include g D5 in
theorem detect (t : ActualNativeCores.Target D7.native F D28.native Ra H ((R) 0))
    (hs : ∀ (i : D7.native.Chart) (z : E4), z ∈ D7.native.domain i →
      ((allV) s).scalar (D7.charts.finite.index i) z = ((allV) t).scalar (D7.charts.finite.index i) z)
    (ht : ∀ (i : D7.native.Chart) (z : E4), z ∈ D7.native.domain i →
      ((allV) s).two (D7.charts.finite.index i) z = ((allV) t).two (D7.charts.finite.index i) z) :
    s = t := by
  apply Prod.ext
  · apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    rw [hv]
    apply (e i).injective
    exact (full_zero_read x d n S hS hAb anchor hn D7 D28 D29 H s g D5 i z hz).symm.trans
      ((hs i z hz).trans (full_zero_read x d n S hS hAb anchor hn D7 D28 D29 H t g D5 i z hz))
  · apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    apply (e i).injective
    have he := (full_two_read x d n S hS hAb anchor hn D7 D28 D29 H s g D5 i z hz).symm.trans
      ((ht i z hz).trans (full_two_read x d n S hS hAb anchor hn D7 D28 D29 H t g D5 i z hz))
    exact congrArg (fun b : NativeAlternating 4 2 AdjointModel => b v) he

theorem canonical_agree
    (u : SourceSection x d n S hn D7.charts.beta D29.ordinary.family (Normalized809Index x d n S) id)
    (h0 : ∀ (i : D7.native.Chart) (z : E4), z ∈ D7.native.domain i →
      e i (s.1.val i z Fin.elim0) = u.scalar (D7.charts.finite.index i) z)
    (h2 : ∀ (i : D7.native.Chart) (z : E4), z ∈ D7.native.domain i →
      ∀ v : Fin 2 → E4, e i (s.2.val.val i z v) = u.two (D7.charts.finite.index i) z v)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z ∈ (normalized809Family x d n S hn D7.charts.beta i).domain)
    (hcover : z ∈ sourceDomain (hn:=hn) (β:=D7.charts.beta) D7.charts.finite.index i) :
    ((allV) s).scalar i z = u.scalar i z ∧ ((allV) s).two i z = u.two i z := by
  obtain ⟨j,A,hA⟩ := hcover
  have hj := A.target (A.base.map_source hA)
  constructor
  · change canonicalScalar ((stage) s) i z = _
    rw [canonicalScalar_eqOn_fixed ((stage) s) j A hA]
    change (D29.ordinary.family.E A z).symm (e j (s.1.val j (A.base z) Fin.elim0)) = _
    rw [h0 j (A.base z) hj]
    exact (congrArg (D29.ordinary.family.E A z).symm
      (u.scalar_compatible i (D7.charts.finite.index j) A z hA)).trans
        ((D29.ordinary.family.E A z).symm_apply_apply _)
  · change canonicalTwo ((stage) s) i z = _
    rw [canonicalTwo_eqOn_fixed ((stage) s) j A hA]
    apply ContinuousAlternatingMap.ext
    intro v
    change (D29.ordinary.family.E A z).symm (e j (s.2.val.val j (A.base z)
      (fun l => fderiv ℝ A.base z (v l)))) = _
    rw [h2 j (A.base z) hj]
    exact (congrArg (D29.ordinary.family.E A z).symm
      (u.two_compatible i (D7.charts.finite.index j) A z hA v)).trans
        ((D29.ordinary.family.E A z).symm_apply_apply _)

#print axioms full_zero_read
#print axioms full_two_read
#print axioms detect
#print axioms canonical_agree
end Knot036.SelectedOutput
end
