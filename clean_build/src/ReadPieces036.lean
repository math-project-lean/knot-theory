import NativeSites036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import NaturalFrame036
import FoldSheet036
import RowsIntegrable036
import ReadTangent036
import AreaFormula036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1410000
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
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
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

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature

local notation "site" => w.Q.D7.charts.finite.index

open Manifold P044SurfaceExtension P044CompactIntegral P044CompactSource P044NativeSurface P044SelectedSurface
open scoped Manifold
local notation "ch" => P044GlobalColour.c_form x d n S hS
local notation "atΣ" => retainedPullback x d n S (ch)

open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029 ActualNormalChartThomIntegral ActualNormalSurfaceOrientation
open KnotHolonomy.ContractRevision20261025

local notation "psc" => plane_surface x d n S
local notation "liftP" => tangent_surface x d n S
local notation "sigΩ" => source_orientation x d n S
local notation "eu" => EuclideanSpace.basisFun (Fin 2) ℝ

open GP031050 GP031047 Geometry.GG02.FieldTransport809
local notation "pa" => patch (A)

open SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open P044IntegrationGeometry EndpointIndexContracts
local notation "colD" => colour_row x d n S hS hAb pos anchor hn w hR
local notation "core" => Completion.surfaceCore d.disk
local notation "ep" => surfaceEndParam d.disk

local notation "cw" => surface_weight x d n S anchor hn w
local notation "uc" => core_weighted x d n S hS anchor hn w
local notation "ve" => end_weighted x d n S hS anchor hn w
local notation "𝒰" => surface_region x d n S anchor hn w
open Geometry.GG02.NormalizedFamily809

local notation "ort" => fun p => fun D₀ : Axis2 →L[ℝ] Axis2 =>
  (sigΩ) p D₀
local notation "az" => fun s => fun a => fun p => planeFirst.comp ((liftP) s a p)
local notation "mass" => fun l => fun p => fun D₀ : Axis2 →L[ℝ] Axis2 =>
  ((cw) l p)^2 * ((atΣ) p (fun j => D₀ ((eu) j))).re
local notation "retSite" => fun l =>
  ∃ (s : Completion.Surface d.disk) (a : retained949Domain x d n S s),
    (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩))

local notation "coreD" => from_core S.completion
local notation "endD" => from_end S.completion
local notation "area" => properSourceAreaMeasure d.disk

theorem core_weight_value (l : Label (A)) (p : PuncturedSource d.disk) :
    (uc) l p = (mass) l ((core) p) ((coreD) p) /
      properSourceReferenceArea d.disk p (sourceBasis p) := by
  unfold core_weighted coreDensity
  exact (mul_div_assoc _ _ _).symm

theorem end_weight_value (l : Label (A)) (b : Bool) (z : Axis2) :
    (ve) l b z = (sigΩ) ((ep) b z) ((endD) b z) * (mass) l ((ep) b z) ((endD) b z) := by
  change ((cw) l ((ep) b z))^2 * ((sigΩ) ((ep) b z) ((endD) b z) *
    ((atΣ) ((ep) b z) (fun j => (endD) b z ((eu) j))).re) = _
  exact mul_left_comm _ _ _

private theorem zero_square_product {b : ℝ} (v : ℝ) (hb : b = 0) : b^2 * v = 0 := by
  rw [hb, zero_pow (by decide : 2 ≠ 0), zero_mul]

private theorem zero_of_mass_div {u m : ℝ} (a : ℝ) (hu : u = m / a) (hm : m = 0) :
    u = 0 := hu.trans (by rw [hm, zero_div])

private theorem zero_of_mass_mul {u m : ℝ} (a : ℝ) (hu : u = a * m) (hm : m = 0) :
    u = 0 := hu.trans (by rw [hm, mul_zero])

include hAb in
theorem no_site_weights (l : Label (A)) (h : ¬ (retSite) l) :
    (uc) l = 0 ∧ ∀ b, (ve) l b = 0 := by
  have hz (p : Completion.Surface d.disk) (D₀ : Axis2 →L[ℝ] Axis2) : (mass) l p D₀ = 0 := by
    by_contra hf
    exact h (positive_weight_sites x d n S hS hAb anchor hn w l p D₀ hf)
  constructor
  · funext p
    k036_done zero_of_mass_div _ (core_weight_value x d n S hS anchor hn w l p)
      (hz ((core) p) ((coreD) p))
  · intro b
    funext z
    k036_done zero_of_mass_mul _ (end_weight_value x d n S hS anchor hn w l b z)
      (hz ((ep) b z) ((endD) b z))

theorem core_sheet_integral (h3 : 2 < n) (l : Label (A))
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩)))
    (hg : Integrable ((colD) l) volume) :
    let Y := ((psc) s a ∘ (core)) '' ((core) ⁻¹' ((𝒰) ((pa) l) s a))
    MeasurableSet Y ∧ Integrable ((uc) l) (area) ∧
      (∫ y in Y, (colD) l y) = ∫ p, (uc) l p ∂(area) := by
  let i := (pa) l
  let U := (𝒰) i s a
  letI := S.completion.surfaceCharts
  have ho := surface_region_open x d n S anchor hn w i s a
  have hj := surface_region_inj x d n S anchor hn w i s a
  have hd : ∀ p ∈ U, HasMFDerivAt (𝓡 2) (𝓡 2) ((psc) s a) p ((az) s a p) :=
    fun p hp => surface_plane_diff x d n S s a p hp.2.1
  refine core_source_patch S.completion U ho ((psc) s a) ((az) s a) hj hd ((colD) l) hg ((uc) l) ?_ ?_
  · intro p hp
    have hw : (cw) l ((core) p) = 0 := by
      by_contra h
      exact hp (region_of_weight x d n S anchor hn w l s a hi _ h)
    k036_done zero_square_product (coreDensity x d n S (ch) p) hw
  · intro p hp
    have hf := weighted_area_formula x d n S hS hAb pos anchor hn w hR h3 l s a hi
      ((core) p) hp ((coreD) p)
    let J := ((az) s a ((core) p)).comp ((coreD) p)
    let v := ((atΣ) ((core) p) (fun j => (coreD) p ((eu) j))).re
    k036_bind (core_plane_formula S.completion p J v ((cw) l ((core) p))
      ((colD) l ((psc) s a ((core) p)))) from_slots [hf]

theorem end_sheet_integral (h3 : 2 < n) (l : Label (A))
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩)))
    (hg : Integrable ((colD) l) volume) (b : Bool) :
    let Y := ((psc) s a ∘ (ep) b) '' (endFundamentalDomain ∩ ((ep) b ⁻¹' ((𝒰) ((pa) l) s a)))
    MeasurableSet Y ∧ IntegrableOn ((ve) l b) endParameterRegion volume ∧
      (∫ y in Y, (colD) l y) = ∫ z in endParameterRegion, (ve) l b z := by
  let i := (pa) l
  let U := (𝒰) i s a
  letI := S.completion.surfaceCharts
  have ho := surface_region_open x d n S anchor hn w i s a
  have hj := surface_region_inj x d n S anchor hn w i s a
  have hd : ∀ p ∈ U, HasMFDerivAt (𝓡 2) (𝓡 2) ((psc) s a) p ((az) s a p) :=
    fun p hp => surface_plane_diff x d n S s a p hp.2.1
  refine end_source_patch S.completion U ho ((psc) s a) ((az) s a) hj hd ((colD) l) hg b ((ve) l b) ?_ ?_
  · intro z _ hz
    have hw : (cw) l ((ep) b z) = 0 := by
      by_contra h
      exact hz (region_of_weight x d n S anchor hn w l s a hi _ h)
    k036_done zero_square_product (endDensity x d n S (ch) b z) hw
  · intro z _ hz
    exact (weighted_area_formula x d n S hS hAb pos anchor hn w hR h3 l s a hi
      ((ep) b z) hz ((endD) b z)).trans (end_weight_value x d n S hS anchor hn w l b z).symm

#print axioms core_weight_value
#print axioms end_weight_value
#print axioms no_site_weights
#print axioms core_sheet_integral
#print axioms end_sheet_integral
end Knot036.Chart
end
