import GaugeAxes036
import CartanAngles036
import NaturalFrame036
import ChartRepresentation036
import FoldSheet036
import RowsIntegrable036
import ActualSheet036
import OffIndex036
import SurfaceRows036
import ChartCartan036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 980000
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

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature
local notation "E₀" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

local notation "cl" => localCartan x d n S hS hAb pos anchor hn w hR
local notation "fieldK" => (N).D32.curvature
local notation "fibre" => fun i => fun y => (cl) i y (unit 0) (unit 1)

local notation "sheet" => actual_sheet x d n S hS hAb pos anchor hn w hR
local notation "obs" => fun i => fun y => formScalar036 ((fibre) i y)
local notation "clearD" => clear_row x d n S anchor hn w
local notation "tangD" => tangent_row x d n S anchor hn w
local notation "normD" => normal_row x d n S anchor hn w
local notation "colD" => colour_row x d n S hS hAb pos anchor hn w hR

section
local notation "g" => w.Q.D8.metric
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) (g)
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "B" => (N).D28.native
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (B)
local notation "hue" => fun i => fun k => colourMatrix (colourPull ((clr) i) ((B).deck i k))
local notation "M₀" => fun i => fun y => axisR ((RR) i) ((GG) i) y
local notation "K₀" => fun i => fun y => colourSix036 ((KK) i) ((RR) i y) y
local notation "J₀" => fun i => fun y => axisDet ((RR) i y)

private theorem guarded_sector_sum (j : ℕ) [NeZero j] (m ell : ℕ) (om : ℝ)
    (hj : 0 < j) (hord : j = m ∨ j = 1) (h3 : 2 < m)
    (ho : 0 < om) (ho' : om < 1/2) (he : (m:ℝ)*om = ell)
    (M : CurvatureArray) (V : Fin 6 → Hue) (L : ZMod j → Hue)
    (b J c : ℝ) (Q : Prop) (hs : b ≠ 0 → Q)
    (hp : 2 < j → Q → 0 < J) (hm : Q → M 3 0 = M 0 3)
    (ht : ∀ k, k ≠ 0 → (L k).trace - 3 = 2*Real.cos ((2*ell:ℕ)*turnAngle j k)-2)
    (hv : ∀ k, k ≠ 0 → Q → Matrix.trace (L k * V 0) =
      -8*Real.pi*Real.sin ((2*ell:ℕ)*turnAngle j k)*(J*c)) :
    (j:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod j),
      b^2 / J * spinAverage (-turnAngle j k) M V (L k)) =
      sheetCombination om (if j = 1 then 0 else rowBase j M b J)
        (if j = 1 then 0 else rowEuler M b J) (if j = 1 then 0 else rowNormal j M b J)
        (if j = 1 then 0 else rowColour c b) := by
  by_cases h : j = 1
  · simp only [if_pos h, sheetCombination, mul_zero, add_zero]
    exact order_one_zero j h (fun k => b^2 / J * spinAverage (-turnAngle j k) M V (L k))
  have hjm := hord.resolve_right h
  have hj3 : 2 < j := hjm.symm ▸ h3
  have hjell : (j:ℝ)*om = ell := by rw [hjm, he]
  simp only [if_neg h]
  exact sum_clear_surface hj ho ho' hjell M V L b J c fun hb =>
    ⟨hp hj3 (hs hb), hm (hs hb), ht, fun k hk => hv k hk (hs hb)⟩

theorem unfold_sector (l : Label (A)) (u : Axis2) (h3 : 2 < n) (ell : ℕ)
    (hcomp : (n:ℝ)*(x.omega:ℝ) = (ell:ℝ)) :
    (((A).order (patch (A) l) : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase
      (0 : ZMod ((A).order (patch (A) l))), (sheet) l k u) =
      sheetCombination x.omega ((clearD) l u) ((tangD) l u) ((normD) l u) ((colD) l u) := by
  let i := patch (A) l
  let y := axisBase u
  have hs (hb : factor (A) l y ≠ 0) : y ∈ (A).domain i :=
    factor_support (A) l (subset_tsupport _ hb)
  have hp (hO : 2 < (A).order i) := axis_jacobian_pos x d n S anchor hn w i hO u
  have hm (hy : y ∈ (A).domain i) :=
    ((actual_frames x d n S anchor hn w i).symmetry y hy).2.1 3 0
  have ht (k : ZMod ((A).order i)) (hk : k ≠ 0) :=
    cartan_trace_value x d n S hS hAb pos anchor hn w hR i k hk ell hcomp
  have hv (k : ZMod ((A).order i)) (hk : k ≠ 0) (hy : y ∈ (A).domain i) :=
    axis_colour_moment x d n S hS hAb pos anchor hn w hR h3 i k hk u hy ell hcomp
  k036_bind (guarded_sector_sum ((A).order i) n ell (x.omega:ℝ)) from_slots
    [(A).order_pos i, order_or_one x d n S anchor hn w i, h3,
     x.omega.property.1, x.omega.property.2, hcomp, (M₀) i y, (K₀) i y, (hue) i,
     factor (A) l y, (J₀) i y, (obs) i y, y ∈ (A).domain i, hs, hp, hm, ht, hv]

#print axioms unfold_sector
end

private theorem guarded_rows_integrable (j m : ℕ) (hord : j = m ∨ j = 1) (h3 : 2 < m)
    (a t r c : Axis2 → ℝ)
    (hs : 2 < j → Integrable a volume ∧ Integrable t volume ∧
      Integrable r volume ∧ Integrable c volume) :
    Integrable (fun u => if j = 1 then 0 else a u) volume ∧
    Integrable (fun u => if j = 1 then 0 else t u) volume ∧
    Integrable (fun u => if j = 1 then 0 else r u) volume ∧
    Integrable (fun u => if j = 1 then 0 else c u) volume := by
  by_cases h : j = 1
  · simp [h]
  simp only [if_neg h]
  exact hs ((hord.resolve_right h).symm ▸ h3)

theorem actual_rows_integrable (h3 : 2 < n) (l : Label (A)) :
    Integrable ((clearD) l) volume ∧ Integrable ((tangD) l) volume ∧
    Integrable ((normD) l) volume ∧ Integrable ((colD) l) volume := by
  let i := patch (A) l
  have hc := cartan_continuous ((E₀) i) ((fieldK) i) ((A).domain i)
    ((N).D32.smooth i).continuousOn
  have hRows (hO : 2 < (A).order i) :=
    rows_integrable ((A).order i) (actual_frames x d n S anchor hn w i)
      ((A).domain_open i) (factor_smooth (A) w.Q.D7.laws l).continuous (factor_compact (A) l)
      (factor_support (A) l) (axis_jacobian_pos x d n S anchor hn w i hO) ((obs) i) hc
  let R := P038Geometry.actualTangentFrameCLE w.Q.D8.metric i
  let Γ := P026LC.nativeLC (A) w.Q.D8.metric i
  let b := factor (A) l
  k036_bind (guarded_rows_integrable ((A).order i) n) from_slots
    [order_or_one x d n S anchor hn w i, h3,
     fun u : Axis2 => rowBase ((A).order i) (axisR R Γ (axisBase u))
       (b (axisBase u)) (axisDet (R (axisBase u))),
     fun u : Axis2 => rowEuler (axisR R Γ (axisBase u))
       (b (axisBase u)) (axisDet (R (axisBase u))),
     fun u : Axis2 => rowNormal ((A).order i) (axisR R Γ (axisBase u))
       (b (axisBase u)) (axisDet (R (axisBase u))),
     fun u : Axis2 => rowColour ((obs) i (axisBase u)) (b (axisBase u)), hRows]

local notation "rad" => actual_off x d n S hS hAb pos anchor hn w hR
local notation "ot" => patch_total x d n S hS hAb pos anchor hn w hR
local notation "total" => off_total x d n S hS hAb pos anchor hn w hR

include hphi mu in
theorem patch_four_integrals (h3 : 2 < n) (ell : ℕ) (he : (n:ℝ)*(x.omega:ℝ) = (ell:ℝ))
    (l : Label (A)) :
    ((A).order (patch (A) l) : ℝ)⁻¹ * (ot) l =
      sheetCombination x.omega (∫ u, (clearD) l u) (∫ u, (tangD) l u)
        (∫ u, (normD) l u) (∫ u, (colD) l u) := by
  have h := fold_sheet_rows ((A).order (patch (A) l)) x.omega ((sheet) l) ((rad) l)
    ((clearD) l) ((tangD) l) ((normD) l) ((colD) l)
    (actual_sheet_value x d n S hS hAb pos anchor hn w hR hphi mu h3 l)
    (actual_rows_integrable x d n S hS hAb pos anchor hn w hR h3 l)
    (fun u => unfold_sector x d n S hS hAb pos anchor hn w hR l u h3 ell he)
  k036_done h

def clear_total : ℝ := ∑ l : Label (A), ∫ u, (clearD) l u
def tangent_total : ℝ := ∑ l : Label (A), ∫ u, (tangD) l u
def normal_total : ℝ := ∑ l : Label (A), ∫ u, (normD) l u
def colour_total : ℝ := ∑ l : Label (A), ∫ u, (colD) l u

include hphi mu in
theorem actual_four_integrals (h3 : 2 < n) (ell : ℕ)
    (he : (n:ℝ)*(x.omega:ℝ) = (ell:ℝ)) :
    (total) = sheetCombination x.omega
      (clear_total x d n S anchor hn w) (tangent_total x d n S anchor hn w)
      (normal_total x d n S anchor hn w) (colour_total x d n S hS hAb pos anchor hn w hR) := by
  have hh := combination_sum (x.omega:ℝ)
    (fun l : Label (A) => ∫ u, (clearD) l u) (fun l => ∫ u, (tangD) l u)
    (fun l => ∫ u, (normD) l u) (fun l => ∫ u, (colD) l u)
  refine Eq.trans ?_ hh
  exact Finset.sum_congr rfl (fun l _ =>
    patch_four_integrals x d n S hS hAb pos anchor hn w hR hphi mu h3 ell he l)

#print axioms actual_rows_integrable
#print axioms patch_four_integrals
#print axioms clear_total
#print axioms tangent_total
#print axioms normal_total
#print axioms colour_total
#print axioms actual_four_integrals
end Knot036.Chart
end
