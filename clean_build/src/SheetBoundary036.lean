import NativeSites036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import SheetFrame036
import SourceHue036
import CartanAngles036
import SelectedSign036
import OrientationScalar036
import NaturalFrame036
import ChartRepresentation036
import FoldSheet036
import TwoCurlRows036
import RowsIntegrable036
import ActualRows036
import SheetParallel036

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

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)
local notation "tangD" => tangent_row x d n S anchor hn w
local notation "normD" => normal_row x d n S anchor hn w

def sheet_boundary (l : Label (A)) (p q : Fin 4) : ℝ :=
  let i := patch (A) l
  if (A).order i = 1 then 0 else
    ∫ u, boundaryRow (factor (A) l) ((channel) i) p q u

local notation "edge" => sheet_boundary x d n S anchor hn w

def total_boundary (p q : Fin 4) : ℝ := ∑ l : Label (A), (edge) l p q
local notation "edges" => total_boundary x d n S anchor hn w

private theorem sheet_commutes_of_spin (U : Set Plane) (R : Plane → Frame4)
    (Γ : TangentConn)
    (hs : ∀ u : Axis2, axisBase u ∈ U → ∀ v z : Axis2,
      let J := frameConn Γ R (axisBase u)
      J (axisBase v) * J (axisBase z) = J (axisBase z) * J (axisBase v)) :
    sheetCommuting U (frameConn Γ R) := by
  intro u hu
  have hj (k : Fin 2) :
      axisBase (axialBasis k) = unit (Fin.castAdd 2 k) :=
    (inclAxis_apply _).symm.trans (inclAxis_unit k)
  have h := hs u hu (axialBasis 0) (axialBasis 1)
  dsimp only at h
  rw [hj, hj] at h
  exact h

private theorem guarded_boundary_integrals (j m : ℕ) (ho : j = m ∨ j = 1)
    (h3 : 2 < m) (t r : Axis2 → ℝ) (a b : ℝ)
    (hs : 2 < j → (∫ u, t u) = a ∧ (∫ u, r u) = j * b) :
    (∫ u, if j = 1 then 0 else t u) = (if j = 1 then 0 else a) ∧
    (∫ u, if j = 1 then 0 else r u) = m * (if j = 1 then 0 else b) := by
  by_cases h : j = 1
  · simp [h]
  have he := ho.resolve_right h
  have hp := hs (he.symm ▸ h3)
  simp only [if_neg h]
  exact ⟨hp.1, hp.2.trans (congrArg (fun k : ℕ => (k : ℝ) * b) he)⟩

private theorem boundary_integral_sums {ι : Type*} [Fintype ι] (m : ℕ)
    (t r : ι → Axis2 → ℝ) (a b : ι → ℝ)
    (hs : ∀ l, (∫ u, t l u) = a l ∧ (∫ u, r l u) = m * b l) :
    (∑ l, ∫ u, t l u) = (∑ l, a l) ∧
    (∑ l, ∫ u, r l u) = m * (∑ l, b l) := by
  constructor
  · exact Finset.sum_congr rfl (fun l _ => (hs l).1)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => (hs l).2)

theorem sheet_commutes (i : (A).Chart) (hO : 2 < (A).order i) :
    sheetCommuting ((A).domain i) ((channel) i) := by
  k036_bind (sheet_commutes_of_spin) from_slots
    [(A).domain i, (RR) i, (GG) i, sheet_spin_commute x d n S anchor hn w i hO]

theorem two_boundary_rows (h3 : 2 < n) (l : Label (A)) :
    (∫ u, (tangD) l u) = (edge) l 1 0 ∧
      (∫ u, (normD) l u) = n * (edge) l 3 2 := by
  let i := patch (A) l
  let R := (RR) i
  let Γ := (GG) i
  let b := factor (A) l
  have hs (hO : 2 < (A).order i) :=
    two_curl_integrals ((A).order i) (actual_frames x d n S anchor hn w i)
      (actual_axis_frame x d n S anchor hn w i hO) (axis_jacobian_pos x d n S anchor hn w i hO)
      (sheet_commutes x d n S anchor hn w i hO) (factor_smooth (A) w.Q.D7.laws l)
      (factor_compact (A) l) (factor_support (A) l)
  k036_bind (guarded_boundary_integrals ((A).order i) n) from_slots
    [order_or_one x d n S anchor hn w i, h3,
     fun u : Axis2 => rowEuler (axisR R Γ (axisBase u))
       (b (axisBase u)) (axisDet (R (axisBase u))),
     fun u : Axis2 => rowNormal ((A).order i) (axisR R Γ (axisBase u))
       (b (axisBase u)) (axisDet (R (axisBase u))),
     (∫ u, boundaryRow b (frameConn Γ R) 1 0 u),
     (∫ u, boundaryRow b (frameConn Γ R) 3 2 u), hs]

theorem total_boundary_rows (h3 : 2 < n) :
    tangent_total x d n S anchor hn w = (edges) 1 0 ∧
    normal_total x d n S anchor hn w = n * (edges) 3 2 := by
  k036_bind (boundary_integral_sums (ι := Label (A)) n) from_slots
    [(tangD), (normD), fun l : Label (A) => (edge) l 1 0,
     fun l : Label (A) => (edge) l 3 2, two_boundary_rows x d n S anchor hn w h3]

#print axioms sheet_boundary
#print axioms total_boundary
#print axioms sheet_commutes
#print axioms two_boundary_rows
#print axioms total_boundary_rows
end Knot036.Chart
end
