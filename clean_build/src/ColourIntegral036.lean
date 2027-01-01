import NativeSites036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import NaturalFrame036
import FoldSheet036
import RowsIntegrable036
import ReadTangent036
import ActualRows036
import AreaFormula036
import ReadPieces036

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
local notation "sigΩ" => source_orientation x d n S
local notation "eu" => EuclideanSpace.basisFun (Fin 2) ℝ

open GP031050 GP031047 Geometry.GG02.FieldTransport809
local notation "pa" => patch (A)

open SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open P044IntegrationGeometry EndpointIndexContracts
local notation "colD" => colour_row x d n S hS hAb pos anchor hn w hR
local notation "cd" => coreDensity x d n S (ch)
local notation "ed" => endDensity x d n S (ch)

local notation "cw" => surface_weight x d n S anchor hn w
local notation "uc" => core_weighted x d n S hS anchor hn w
local notation "ve" => end_weighted x d n S hS anchor hn w
local notation "𝒰" => surface_region x d n S anchor hn w
open Geometry.GG02.NormalizedFamily809

local notation "ort" => fun p => fun D₀ : Axis2 →L[ℝ] Axis2 =>
  (sigΩ) p D₀
local notation "mass" => fun l => fun p => fun D₀ : Axis2 →L[ℝ] Axis2 =>
  ((cw) l p)^2 * ((atΣ) p (fun j => D₀ ((eu) j))).re
local notation "retSite" => fun l =>
  ∃ (s : Completion.Surface d.disk) (a : retained949Domain x d n S s),
    (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩))

local notation "area" => properSourceAreaMeasure d.disk
local notation "musc" => volume.restrict endParameterRegion

private theorem zero_source_rows {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (t : Axis2 → ℝ) (c : X → ℝ) (e : Bool → Y → ℝ)
    (ht : t = 0) (hc : c = 0) (he : ∀ b, e b = 0) :
    Integrable c μ ∧ (∀ b, Integrable (e b) ν) ∧
    (∫ u, t u) = (∫ p, c p ∂μ) + ∑ b, ∫ z, e b z ∂ν := by
  have hzero : e = 0 := funext he
  rw [ht, hc, hzero]
  simp

theorem chart_to_source_rows (h3 : 2 < n) (l : Label (A))
    (hg : Integrable ((colD) l) volume) :
    Integrable ((uc) l) (area) ∧ (∀ b, Integrable ((ve) l b) (musc)) ∧
    (∫ u, (colD) l u) = (∫ p, (uc) l p ∂(area)) + ∑ b, ∫ z in endParameterRegion, (ve) l b z := by
  by_cases hr : (retSite) l
  · let s := hr.choose
    let a := hr.choose_spec.choose
    have hi := hr.choose_spec.choose_spec
    have hcore := core_sheet_integral x d n S hS hAb pos anchor hn w hR h3 l s a hi hg
    have hend := end_sheet_integral x d n S hS hAb pos anchor hn w hR h3 l s a hi hg
    refine ⟨hcore.2.1,fun b => (hend b).2.1,?_⟩
    have hs := point_of_sheet x d n S hS hAb pos anchor hn w hR l s a hi
    have hf := surface_region_inj x d n S anchor hn w ((pa) l) s a
    exact glue_surface d.disk ((𝒰) ((pa) l) s a) ((psc) s a) hf ((colD) l)
      (∫ p, (uc) l p ∂(area)) (fun b => ∫ z in endParameterRegion, (ve) l b z)
      hg hs ⟨hcore.1,hcore.2.2⟩ (fun b => ⟨(hend b).1,(hend b).2.2⟩)
  have hw := no_site_weights x d n S hS hAb anchor hn w l hr
  have ht : (colD) l = 0 := by
    funext u
    exact not_ne_iff.mp (fun hu =>
      hr (positive_colour_sites x d n S hS hAb pos anchor hn w hR l u hu))
  k036_bind (zero_source_rows (area) (musc)) from_slots
    [(colD) l, (uc) l, (ve) l, ht, hw.1, hw.2]

theorem colour_integral (h3 : 2 < n) :
    colour_total x d n S hS hAb pos anchor hn w hR =
      P044CompactIntegral.C x d n S hS hAb := by
  have h (l : Label (A)) :=
    chart_to_source_rows x d n S hS hAb pos anchor hn w hR h3 l
      (actual_rows_integrable x d n S hS hAb pos anchor hn w hR h3 l).2.2.2
  have hu := compact_core_sum x d n S hS anchor hn w
  have hv := compact_end_sum x d n S hS anchor hn w
  have H₁ := surface_partition (μ := (area)) (ν := (musc))
    (colD) (uc) (ve) (cd) (ed) h (Eventually.of_forall hu)
      (fun b => Eventually.of_forall (hv b))
  k036_done H₁

#print axioms chart_to_source_rows
#print axioms colour_integral
end Knot036.Chart
end
