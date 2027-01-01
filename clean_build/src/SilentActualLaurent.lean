import FlatActualModelRow036
import BackgroundSeries
import FlatActualHeat036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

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
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "piece" => Knot036.NativeGraph.graphPiece (CC) (P)
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "grid" => flat_actual_row x d n S hS hAb pos anchor hn w hR hphi mu


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
local notation "Sel" => background_series x d n S hS hAb pos anchor hn w hR hphi mu
local notation "SW" => flat_srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => flat_tgtWeight x d n S hS hAb pos anchor hn w hR
local notation "Qtest" => flat_actual_heat x d n S hS hAb pos anchor hn w hR hphi mu
local notation "TR" => flat_actual_trace x d n S hS hAb pos anchor hn w hR hphi mu
local notation "wt" => fun l : Label (A) => (((A).order (patch (A) l) : ℝ)⁻¹)
local notation "diag" => fun l : Label (A) => ((Sel) l).coeff

def flat_trace_patch (h : ℝ) (l : Label (A)) :=
  ∑ k : Fin 12, ((∫ y, ((Qtest) (l,k)).d (h^2) y) - ∫ y, ((Qtest) (l,k)).d' (h^2) y)

def flat_moving_patch (h : ℝ) (l : Label (A)) :=
  let i := patch (A) l
  ∑ a ∈ Finset.univ.erase (0 : ZMod ((A).order i)),
    k036_call (((Sel) l).sector) [(A).deck i a, (SW) i a, (TW) i a, h]

local notation "tile" => flat_trace_patch x d n S hS hAb pos anchor hn w hR hphi mu
local notation "moving" => flat_moving_patch x d n S hS hAb pos anchor hn w hR hphi mu

def flat_fixed_coeff (m : ℕ) := ∑ l, (wt) l * (diag) l m
def flat_moving_sum (h : ℝ) := ∑ l, (wt) l * (moving) h l

local notation "base" => flat_fixed_coeff x d n S hS hAb pos anchor hn w hR hphi mu
local notation "orb" => flat_moving_sum x d n S hS hAb pos anchor hn w hR hphi mu

theorem flat_patch_expansion (h : ℝ) (hh : 0 < h) (l : Label (A)) :
    (tile) h l =
      (wt) l * ((∑ j ∈ Finset.range 5, (diag) l (4-j) / h^j) + h * (diag) l 5 +
        (moving) h l) := by
  let i := patch (A) l
  have hx := ((grid) (l,0)).localPair
  have hd := fun a : ZMod ((A).order i) => ((A).deck_smooth i a).continuousOn
  have hw := fun a : ZMod ((A).order i) => (flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i a).continuousOn
  have hz := fun a : ZMod ((A).order i) => (flat_tgtWeight_smooth x d n S hS hAb pos anchor hn w hR i a).continuousOn
  have h0 := (A).deck_zero i
  have hs0 := silent_src_zero x d n S hS hAb pos anchor hn w hR i
  have ht0 := silent_tgt_zero x d n S hS hAb pos anchor hn w hR i
  k036_bind (((Sel) l).patch_trace (G := ZMod ((A).order i)) ((wt) l)) from_slots
    [(A).deck i, (SW) i, (TW) i, hx.smoothA, hx.smoothB, hd, hw, hz, h0, hs0, ht0, h, hh]

private theorem combine_trace_rows (L : Type*) [Fintype L] (row : L × Fin 12 → ℝ)
    (c : L → ℝ) (a : L → ℕ → ℝ) (g : L → ℝ) (h : ℝ)
    (he : ∀ l, (∑ k : Fin 12, row (l, k)) =
      c l * ((∑ j ∈ Finset.range 5, a l (4 - j) / h ^ j) + h * a l 5 + g l)) :
    (∑ i, row i) = (∑ j ∈ Finset.range 5, (∑ l, c l * a l (4 - j)) / h ^ j) +
      h * (∑ l, c l * a l 5) + (∑ l, c l * g l) := by
  rw [Fintype.sum_prod_type]
  exact Gaussian.combine_patches (fun l => ∑ k : Fin 12, row (l, k)) c a g h he

theorem flat_laurent (h : ℝ) (hh : 0 < h) :
    (TR) (h^2) = (∑ j ∈ Finset.range 5, (base) (4-j) / h^j) + h * (base) 5 + (orb) h := by
  k036_bind (combine_trace_rows (Label (A))
    (fun j : Label (A) × Fin 12 =>
      (∫ y, ((Qtest) j).d (h^2) y) - ∫ y, ((Qtest) j).d' (h^2) y)) from_slots
    [(wt), (diag), (moving) h, h,
     flat_patch_expansion x d n S hS hAb pos anchor hn w hR hphi mu h hh]

theorem flat_fixed_moving (M : ℝ) (hm : Tendsto (orb) (𝓝[>] (0:ℝ)) (𝓝 M)) :
    ((piece).D.index : ℝ) = (base) 4 + M ∧ ∀ k < 4, (base) k = 0 := by
  have ht := flat_trace_index x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (Gaussian.sector_finite_part (TR) ((piece).D.index : ℝ) (base) (orb)) from_slots
    [ht.2.2.2,flat_laurent x d n S hS hAb pos anchor hn w hR hphi mu,M,hm]

#print axioms flat_trace_patch
#print axioms flat_moving_patch
#print axioms flat_fixed_coeff
#print axioms flat_moving_sum
#print axioms flat_patch_expansion
#print axioms combine_trace_rows
#print axioms flat_laurent
#print axioms flat_fixed_moving
end Knot036.Clear
end
