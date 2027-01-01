import NativeSites036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import SheetFrame036
import SourceHue036
import CartanAngles036
import SelectedSign036
import OrientationScalar036
import NeutralFourier036
import NaturalFrame036
import ChartRepresentation036
import FoldSheet036
import TwoCurlRows036
import RowsIntegrable036
import LinearNeutral036
import ActualRows036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1280000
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
local notation "g" => w.Q.D8.metric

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
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) (g)

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature
local notation "M₀" => fun i => fun y => axisR ((RR) i) ((GG) i) y


local notation "J₀" => fun i => fun y => axisDet ((RR) i y)
local notation "clearD" => clear_row x d n S anchor hn w
local notation "tangD" => tangent_row x d n S anchor hn w
local notation "normD" => normal_row x d n S anchor hn w

private theorem guarded_neutral_linear (j m : ℕ) [NeZero j] (hj : 0 < j)
    (ho : j = m ∨ j = 1) (M : CurvatureArray) (b J : ℝ)
    (hm : b ≠ 0 → M 3 0 = M 0 3) :
    (if j = 1 then 0 else rowBase j M b J) =
      tangentRatio m * (if j = 1 then 0 else rowEuler M b J) -
      normalRatio m * (if j = 1 then 0 else rowNormal j M b J) := by
  by_cases h : j = 1
  · simp only [if_pos h, mul_zero, sub_zero]
  have he := ho.resolve_right h
  simp only [if_neg h, ← he]
  exact neutral_linear_row hj (neutral_fourier hj) M b J hm

theorem clear_point (l : Label (A)) (u : Axis2) :
    (clearD) l u = tangentRatio n * (tangD) l u - normalRatio n * (normD) l u := by
  let i := patch (A) l
  let y := axisBase u
  have hm (hb : factor (A) l y ≠ 0) : (M₀) i y 3 0 = (M₀) i y 0 3 :=
    ((actual_frames x d n S anchor hn w i).symmetry y
      (factor_support (A) l (subset_tsupport _ hb))).2.1 3 0
  k036_bind (guarded_neutral_linear ((A).order i) n ((A).order_pos i)) from_slots
    [order_or_one x d n S anchor hn w i, (M₀) i y, factor (A) l y, (J₀) i y, hm]

include hS hAb pos hR in
theorem clear_integral (h3 : 2 < n) :
    clear_total x d n S anchor hn w =
      tangentRatio n * tangent_total x d n S anchor hn w -
      normalRatio n * normal_total x d n S anchor hn w := by
  have h (l : Label (A)) := actual_rows_integrable x d n S hS hAb pos anchor hn w hR h3 l
  exact linear_neutral_sum (tangentRatio n) (normalRatio n) (clearD) (tangD) (normD)
    (fun l => ⟨(h l).2.1,(h l).2.2.1⟩) (clear_point x d n S anchor hn w)

#print axioms clear_point
#print axioms clear_integral
end Knot036.Chart
end
