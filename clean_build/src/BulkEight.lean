import SectorFinitePart
import EraseActual
import DeckIdentity
import KadBalance
import ClosedFormula
import PatchDensity
import ActualFreeze
import ActualHeat
import ActualLaurent
import BackgroundSeries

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

local notation "grid" => actual_row x d n S hS hAb pos anchor hn w hR hphi mu


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


local notation "cc" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "Sel" => canonical_series x d n S hS hAb pos anchor hn w hR hphi mu
local notation "wt" => fun l : Label (A) => (((A).order (patch (A) l) : ℝ)⁻¹)
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn w.Q
local notation "den" => P044NativeKad.chartDensity x d n S hS hAb pos anchor hn w.Q hR
local notation "bb" => fun l : Label (A) => eraseColour ((grid) (l,0)).A ((grid) (l,0)).B ((cc) (patch (A) l))


local notation "Sel₀" => background_series x d n S hS hAb pos anchor hn w hR hphi mu
local notation "bare" => background_four x d n S hS hAb pos anchor hn w hR hphi mu
local notation "diag4" => fixed_coeff x d n S hS hAb pos anchor hn w hR hphi mu 4

theorem actual_spin (l : Label (A)) :
    regularSpin ((grid) (l,0)).A ((bb) l) ((A).domain (patch (A) l)) := by
  let i := patch (A) l
  let r := (grid) (l,0)
  let rowPair := r.localPair
  have hA := rowPair.smoothA
  have hB := rowPair.smoothB
  have hC := connection_good x d n S hS hAb pos anchor hn w hR i
  have hN := (actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)).2.2
  have hB₀ := k036_call (@erase_smooth ((A).domain i) r.A r.B ((cc) i))
    [hA, hB, hC.1]
  have hSp (j : Fin 4) (z : Plane) (hz : z ∈ (A).domain i) : IsSpin (r.A j z) := by
    k036_bind (spin_of_freeze r.A ((FrameAt) l z) z) from_slots [hN z hz, j]
  refine ⟨hA, hB₀, hSp, fun z hz => ?_⟩
  k036_bind (erase_actual x d n S hS hAb pos anchor hn w hR i r.A r.B) from_slots
    [actual_row_op x d n S hS hAb pos anchor hn w hR hphi mu (l,0), z,hz,fun j : Fin 4 => hSp j z hz]

theorem identity_difference (l : Label (A)) :
    (wt) l * ((Sel) l).coeff 4 - (wt) l * ((Sel₀) l).coeff 4 =
      8 * ∫ z in (A).domain (patch (A) l), factor (A) l z ^ 2 *
        ((ρ) (patch (A) l) z * (den) (patch (A) l) z) := by
  let i := patch (A) l
  let r := (grid) (l,0)
  have hN := (actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)).2.2
  have hS₀ := actual_spin x d n S hS hAb pos anchor hn w hR hphi mu l
  let b₀ := eraseColour r.A r.B ((cc) i)
  k036_bind (patch_density_eq x d n S hS hAb pos anchor hn w hR) from_slots
    [i, r.A, r.B, b₀, factor (A) l, restore r.A r.B ((cc) i), hS₀, hN, (Sel) l, (Sel₀) l]

private theorem sumIdentity {ι : Type*} [Fintype ι] (f g q : ι → ℝ) (c : ℝ)
      (h : ∀ l, f l - g l = 8 * q l) (hq : (∑ l, q l) = c) :
      (∑ l, f l) = (∑ l, g l) + 8 * c := by
    rw [add_comm, ← sub_eq_iff_eq_add, ← hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ => h l)

theorem bulk_eight (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (diag4) = (bare) + 8 * ∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn w.Q hR y ∂w.Q.mu := by
  have hL := identity_difference x d n S hS hAb pos anchor hn w hR hphi mu
  have hK := kad_balance x d n hn S hS hAb pos anchor w hR a
  k036_bind (sumIdentity (ι := Label (A))) from_slots
    [fun l : Label (A) => (wt) l * ((Sel) l).coeff 4,
     fun l : Label (A) => (wt) l * ((Sel₀) l).coeff 4,
     fun l : Label (A) => ∫ z in (A).domain (patch (A) l), factor (A) l z ^ 2 *
       ((ρ) (patch (A) l) z * (den) (patch (A) l) z),
     (∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn w.Q hR y ∂w.Q.mu), hL, hK]
#print axioms actual_spin
#print axioms identity_difference
#print axioms bulk_eight
end Knot036.Chart
end
