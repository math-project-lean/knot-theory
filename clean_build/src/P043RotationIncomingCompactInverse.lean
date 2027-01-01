import P043RotationIncomingDeckArrow
import P043RotationFullOrderedSection
import P043IncomingPhysicalChannel
import P043RotationQuotientCore
import P043InitialFibreInstances
import P053E29OriginalIncomingActionOrbitTypes

/-! The genuine incoming inverse compact column from a full compact
SOURCE. Its support data are compact subsets of the original ball, to be
supplied by the exact physical cap projection. Every signed law follows
from the actual original full-family finite-deck arrow. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCompactInverse
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open P037OriginalFlat P043RotationIncomingDeckArrow
universe u
variable (n : ℕ) [NeZero n] (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "cover" => P043IncomingPhysicalAtlas.cover x d n
local notation "B" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 cover
variable (β : ℝ) (D : Family x d n S hn β) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) z,
    D.E A z=P026FullModelPieces.capAction (S:=S) anchor (A.incoming.index z))
  (a : incomingCapBall)
  (χ : SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion→ℝ)
local notation "C" => incoming949Chart x d n S hn a
local notation "i" => (Sum.inr (Sum.inl a) : Normalized809Index x d n S)
local notation "R" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 cover r

def value (z : E4) : NativeOrdered 4 r V := by
  classical
  exact if z∈(C).domain then
    (F).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      (χ ((C).projection z) • s.value i z) else 0

theorem value_on (z : E4) (hz : z∈(C).domain) (v : Fin r→E4) :
    value n x d S hS hAb anchor hn β D s a χ z v=
      χ ((C).projection z) • (F) (s.value i z v) := by
  classical
  rw [value,if_pos hz]
  change (F) (χ ((C).projection z) • s.value i z v)=_
  exact map_smul (F) _ _

theorem value_zero (K : Set E4)
    (hzero : ∀z,z∈(incoming949Chart x d n S hn a).domain→z∉K→
      χ ((incoming949Chart x d n S hn a).projection z)=0)
    (z : E4) (hz : z∉K) :
    value n x d S hS hAb anchor hn β D s a χ z=0 := by
  classical
  by_cases hu : z∈(C).domain
  · apply ContinuousMultilinearMap.ext
    intro v
    rw [value_on n x d S hS hAb anchor hn β D s a χ z hu v,hzero z hu hz,zero_smul]
    rfl
  · simp only [value,if_neg hu]

theorem value_smooth (K : Set E4) (hK : IsCompact K)
    (hKU : K⊆(incoming949Chart x d n S hn a).domain)
    (hzero : ∀z,z∈(incoming949Chart x d n S hn a).domain→z∉K→
      χ ((incoming949Chart x d n S hn a).projection z)=0)
    (hχ : ContDiffOn ℝ ∞ (χ∘(incoming949Chart x d n S hn a).projection)
      (incoming949Chart x d n S hn a).domain) :
    ContDiff ℝ ∞ (value n x d S hS hAb anchor hn β D s a χ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z∈(C).domain
  · let post : NativeOrdered 4 r AdjointModel→L[ℝ]NativeOrdered 4 r V :=
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) AdjointModel V
        (F).toContinuousLinearEquiv.toContinuousLinearMap
    have hp := post.contDiff.comp_contDiffOn (hχ.smul (s.smooth i))
    apply (hp.contDiffAt ((C).domain_open.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [(C).domain_open.mem_nhds hz] with y hy
    simp only [value,if_pos hy]
    rfl
  · have hk : z∉K := fun hk=>hz (hKU hk)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hk] with y hy
    exact value_zero n x d S hS hAb anchor hn β D s a χ K hzero y hy

include hD in
theorem value_signed (k : ZMod n) (z : E4) (v : Fin r→E4) :
    value n x d S hS hAb anchor hn β D s a χ
        (P037IncomingDeckOrientation.originalLinearAction n k z)
        (fun j=>P037IncomingDeckOrientation.originalLinearAction n k (v j))=
      signedTransport x d S hS hAb anchor D26 k
        (value n x d S hS hAb anchor hn β D s a χ z v) := by
  classical
  simp only [P043IncomingActionOrbitTypes.linearAction_actual]
  by_cases hz : z∈(C).domain
  · let A := P043RotationIncomingDeckArrow.arrow x d n S hn a k β
    have ha : z∈A.base.source := (base_source x d n S hn a k).symm ▸ hz
    have h := s.covariant A z ha v
    have hi : A.incoming.index z=k := arrow_index x d n S hn a k β z hz
    rw [hD A z,hi,arrow_value,arrow_derivative] at h
    have hf := congrArg (F) (D26.read k ((F) (s.value i z v)))
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply] at hf
    have hslots : s.value i (actual958AmbientCLE n k z)
        (fun j=>actual958AmbientCLE n k (v j))=
        P026FullModelPieces.capAction (S:=S) anchor k (s.value i z v) := h
    have hcolour : (F) (P026FullModelPieces.capAction (S:=S) anchor k (s.value i z v))=
        signedTransport x d S hS hAb anchor D26 k ((F) (s.value i z v)) := hf.symm
    rw [value_on n x d S hS hAb anchor hn β D s a χ _
      (maps_domain x d n S hn a k z hz),value_on n x d S hS hAb anchor hn β D s a χ z hz,
      projection_read x d n S hn a k z hz,map_smul]
    exact (congrArg (fun b : AdjointModel=>χ ((C).projection z) • (F) b) hslots).trans
      (congrArg (fun w : V=>χ ((C).projection z) • w) hcolour)
  · have hz' : actual958AmbientCLE n k z∉(C).domain :=
      fun h=>hz ((domain_iff x d n S hn a k z).mp h)
    simp only [value,if_neg hz,if_neg hz',ContinuousMultilinearMap.zero_apply,map_zero]

include hD in
def core (K : Set E4) (hK : IsCompact K)
    (hKU : K⊆(incoming949Chart x d n S hn a).domain)
    (hzero : ∀z,z∈(incoming949Chart x d n S hn a).domain→z∉K→
      χ ((incoming949Chart x d n S hn a).projection z)=0)
    (hχ : ContDiffOn ℝ ∞ (χ∘(incoming949Chart x d n S hn a).projection)
      (incoming949Chart x d n S hn a).domain) :
    P043RotationQuotientAtlas.OrderedCore cover V B R :=
  P043RotationQuotientAtlas.ofField cover V B R
    (value n x d S hS hAb anchor hn β D s a χ)
    (value_smooth n x d S hS hAb anchor hn β D s a χ K hK hKU hzero hχ)
    K hK (value_zero n x d S hS hAb anchor hn β D s a χ K hzero)
    (value_signed n x d S hS hAb anchor hn D26 β D s hD a χ)
    (fun _ _=>rfl)

#print axioms value_zero
#print axioms value_smooth
#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCompactInverse
