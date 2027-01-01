import P053N12OriginalNativeCompleteness
import PatchScalar036
import SurfaceSplit036
import P044CompactSurfaceIntegral
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian

local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature


open Manifold
open P044SurfaceExtension
open P044CompactIntegral
open P044CompactSource
open P044NativeSurface
open scoped Manifold
local notation "ch" => P044GlobalColour.c_form x d n S hS
local notation "onΣ" => Retained x d n S
local notation "atΣ" => retainedPullback x d n S (ch)

open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029 ActualNormalChartThomIntegral ActualNormalSurfaceOrientation
open KnotHolonomy.ContractRevision20261025


open GP031050 GP031047 Geometry.GG02.FieldTransport809
local notation "reg" => originalSurfacePortion x d S.completion
local notation "atIn" => retainedInDivisor x d S.completion
local notation "pa" => patch (A)
local notation "co" => chart_scalar (A)

open SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open EndpointIndexContracts
local notation "left₀" => leftInclusion (actualTwoCapOverlap x d S.completion)
local notation "core" => Completion.surfaceCore d.disk
local notation "ep" => surfaceEndParam d.disk
local notation "cd" => coreDensity x d n S (ch)
local notation "ed" => endDensity x d n S (ch)

def surface_weight (l : Label (A)) (p : Completion.Surface d.disk) : ℝ := by
  classical
  exact if h : p ∈ (reg) then (co) l ((atIn) ⟨p,h⟩).val else 0

local notation "cw" => surface_weight x d n S anchor hn w

theorem weight_retained (l : Label (A)) (r : (onΣ)) :
    (cw) l r.val = (co) l ((atIn) r).val := by
  classical
  exact dif_pos r.property

theorem weight_preimage (l : Label (A)) (p : Completion.Surface d.disk)
    (hw : (cw) l p ≠ 0) :
    ∃ (h : p ∈ (reg)), ∃ y ∈ (A).domain ((pa) l),
      (A).projection ((pa) l) y = ((atIn) ⟨p,h⟩).val := by
  by_cases hp : p ∈ (reg)
  · refine ⟨hp,chart_scalar_preimage (A) l _ ?_⟩
    exact fun hh => hw ((weight_retained x d n S anchor hn w l ⟨p,hp⟩).trans hh)
  · classical
    exact False.elim (hw (dif_neg hp))

theorem partition_retained (r : (onΣ)) (v : ℝ) :
    ∑ l, ((cw) l r.val)^2 * v = v := by
  simp_rw [weight_retained x d n S anchor hn w]
  exact chart_scalar_weight (A) _ v

def core_weighted (l : Label (A)) (p : PuncturedSource d.disk) : ℝ :=
  ((cw) l ((core) p))^2 * (cd) p

def end_weighted (l : Label (A)) (b : Bool) (z : Axis2) : ℝ :=
  ((cw) l ((ep) b z))^2 * (ed) b z

local notation "uc" => core_weighted x d n S hS anchor hn w
local notation "ve" => end_weighted x d n S hS anchor hn w

theorem compact_core_sum (p : PuncturedSource d.disk) :
    ∑ l, (uc) l p = (cd) p :=
  partition_retained x d n S anchor hn w ⟨(core) p,original_core_retained x d n S p⟩ _

theorem off_original_form (p : Completion.Surface d.disk) (hp : p ∉ (reg))
    (v : Fin 2 → Axis2) : ((atΣ) p v).re = 0 := by
  unfold retainedPullback
  rw [dif_neg hp]
  rfl

theorem compact_end_sum (b : Bool) (z : Axis2) :
    ∑ l, (ve) l b z = (ed) b z := by
  by_cases hp : (ep) b z ∈ (reg)
  · exact partition_retained x d n S anchor hn w ⟨(ep) b z,hp⟩ _
  have he : (ed) b z = 0 := by
    unfold endDensity
    dsimp only
    rw [off_original_form x d n S hS _ hp,mul_zero]
  simp only [end_weighted,he,mul_zero,Finset.sum_const_zero]

include hAb in
theorem cap_zero_form (r : (onΣ)) (hp : ((atIn) r).val ∈ Set.range (left₀))
    (v : Fin 2 → Axis2) : ((atΣ) r.val v).re = 0 := by
  rw [retainedPullback_apply,P044GlobalColour.normalized_caps_zero x d n S hS hAb _ hp]
  rfl

#print axioms surface_weight
#print axioms weight_retained
#print axioms weight_preimage
#print axioms partition_retained
#print axioms core_weighted
#print axioms end_weighted
#print axioms compact_core_sum
#print axioms off_original_form
#print axioms compact_end_sum
#print axioms cap_zero_form
end Knot036.Chart
end
