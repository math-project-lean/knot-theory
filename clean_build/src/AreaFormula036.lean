import K036ExplicitApplication
import NativeSites036
import SheetPartition036
import NaturalFrame036
import FoldSheet036
import RowsIntegrable036
import ReadTangent036
import SurfaceRegion036
import SurfaceRows036
import SurfaceWeights036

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
local notation "E₀" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

local notation "cl" => localCartan x d n S hS hAb pos anchor hn w hR
local notation "site" => w.Q.D7.charts.finite.index
local notation "fibre" => fun i => fun y => (cl) i y (unit 0) (unit 1)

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

local notation "cw" => surface_weight x d n S anchor hn w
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

private theorem weight_ne_of_mass_ne {b v : ℝ} (h : b^2 * v ≠ 0) : b ≠ 0 := by
  intro hb
  exact h (by rw [hb, zero_pow (by decide : 2 ≠ 0), zero_mul])

private theorem colour_order_ne (j : ℕ) (v : ℝ)
    (h : (if j = 1 then 0 else v) ≠ 0) : j ≠ 1 :=
  fun hj => h (if_pos hj)

private theorem colour_at_point (j : ℕ) (hj : j ≠ 1) (g : Plane → ℝ)
    (y z : Plane) (hy : y = z) : (if j = 1 then 0 else g y) = g z :=
  Eq.trans (if_neg hj) (congrArg g hy)

private theorem colour_scalar_zero : formScalar036 0 = 0 := by
  simpa only [zero_smul, zero_mul] using formScalar_smul (0 : AdjointModel) 0

private theorem area_cap_coordinate_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : E ≃ₗᵢ[ℝ] AdjointModel)
    (T : NativeAlternating 4 2 E) (h : T = 0) : P (T ![unit 0,unit 1]) = 0 := by
  rw [h]
  exact P.map_zero

private theorem area_mass_zero (b v : ℝ) (hv : v = 0) : b^2 * v = 0 :=
  (congrArg (fun t => b^2 * t) hv).trans (mul_zero _)

include hAb in
theorem positive_weight_sites (l : Label (A)) (p : Completion.Surface d.disk)
    (D₀ : Axis2 →L[ℝ] Axis2) (hp : (mass) l p D₀ ≠ 0) : (retSite) l := by
  have hw : (cw) l p ≠ 0 := weight_ne_of_mass_ne hp
  have hpre := weight_preimage x d n S anchor hn w l p hw
  let r : Retained x d n S := ⟨p,hpre.choose⟩
  have hz := hpre.choose_spec
  let z := hz.choose
  have hproj := hz.choose_spec
  have hsite := k036_call (site_over_surface x d n S anchor hn w)
    [(pa) l,z,hproj.1,r,hproj.2]
  refine hsite.resolve_left ?_
  intro hcap
  have h₀ := k036_call (cap_zero_form x d n S hS hAb)
    [r,hcap,(fun j => D₀ ((eu) j))]
  apply hp
  k036_done area_mass_zero ((cw) l p) _ h₀

theorem positive_colour_sites (l : Label (A)) (u : Axis2) (hu : (colD) l u ≠ 0) :
    (retSite) l := by
  let i := (pa) l
  let g := fun y : Plane => rowColour (formScalar036 ((fibre) i y)) (factor (A) l y)
  have hO : (A).order i ≠ 1 := by
    k036_bind colour_order_ne from_slots [(A).order i, g (axisBase u), hu]
  have hsite := k036_call (cap_or_retained x d n hn S w.Q.D7.charts.beta ((site) i)) [hO]
  refine hsite.resolve_left ?_
  intro hcap
  have hz : (fibre) i (axisBase u) = 0 := by
    k036_bind (area_cap_coordinate_zero ((E₀) i) ((N).D32.curvature i (axisBase u)))
      from_slots [(N).D32.capZero i hcap (axisBase u)]
  have h₀ := (congrArg formScalar036 hz).trans colour_scalar_zero
  have hg : g (axisBase u) = 0 := by
    k036_done area_mass_zero (factor (A) l (axisBase u)) _ h₀
  apply hu
  k036_done (colour_at_point ((A).order i) hO g (axisBase u) (axisBase u) rfl).trans hg

private theorem determinant_weight (D f a b c₀ r v : ℝ)
    (hs : |D| = a*D) (hm : r = D*f) (hw : b = c₀)
    (hv : v = rowColour f c₀) : |D| * v = a * (b^2 * r) := by
  rw [hv,hs,hm,hw]
  unfold rowColour
  ring

theorem weighted_area_formula (h3 : 2 < n) (l : Label (A))
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩)))
    (p : Completion.Surface d.disk) (hp : p ∈ (𝒰) ((pa) l) s a) (D₀ : Axis2 →L[ℝ] Axis2) :
    |(((az) s a p).comp D₀).det| * (colD) l ((psc) s a p) =
      (sigΩ) p D₀ * ((mass) l p D₀) := by
  let i := (pa) l
  have hO : (A).order ((pa) l) ≠ 1 := by
    have hn1 : n ≠ 1 := (lt_trans (by decide : 1 < 2) h3).ne'
    exact fun h => hn1 ((retained_order x d n S anchor hn w i s a hi).symm.trans h)
  have hs := surface_sign_det x d n S hS pos anchor hn w i s a hi p hp.2.1 hp.2.2 D₀
  have hm := form_plane_det x d n S hS hAb pos anchor hn w hR i s a hi ⟨p,hp.1⟩ hp.2.1 hp.2.2 D₀
  have hw := weight_in_region x d n S anchor hn w l s a hi p hp
  have hc := surface_on_plane x d n S s a p hp.2.1
  let g := fun y : Plane => rowColour (formScalar036 ((fibre) i y)) (factor (A) l y)
  have hv : (colD) l ((psc) s a p) = g (gauge_surface x d n S s a p) := by
    k036_done colour_at_point ((A).order i) hO g _ _ hc
  k036_done determinant_weight _ _ _ _ _ _ _ hs hm hw hv

#print axioms positive_weight_sites
#print axioms positive_colour_sites
#print axioms weighted_area_formula
end Knot036.Chart
end
