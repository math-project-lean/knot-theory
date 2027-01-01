import K036TargetAllOrders
import PhysicalGradient
import AtlasSquare
import RetainedMassProduct
import AtlasDetect
import LeftCapTarget
import RetainedLift
import Observation
import CylinderReturnSD
import RetainTargetInverse
import ReverseCapBound
import SlotLift
import AddedData
import CapTangentSquare

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4480000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Filter Topology
open scoped Topology ContDiff
namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFiniteJets NativePositiveWeights P043GlobalAddedChartEnergy
open Knot036.Cutoff P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open P026FullBundle P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j:arg => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "enc" j:arg => selectedCoordinates x d n S hS hAb anchor hn (D7 j)
local notation "idx" j:arg => (D7 j).charts.finite.index
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR

variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)


local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "I₀" => w.Q.D7.native
local notation "idx₀" => w.Q.D7.charts.finite.index
local notation "J" => Normalized809Index x d n S
local notation "p₀" => (0 : Fin (w.Q.D7.charts.finite.size+1))
local notation "enc₀" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "F₀" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "HA" j:arg => selectedHodgeTwo x d n S hn w.Q.g (D7 j) (D8 j) (FA j)
local notation "encA" j:arg => (enc j) (p₀)
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR
local notation "extA" => expand x d n S hS hAb pos anchor hn w hR hphi mu
local notation "dom" j:arg => (D7 j).native.domain (p₀)
local notation "π₁" j:arg => (D7 j).native.projection (p₀)
local notation "col" j:arg => (FA j) (p₀)
local notation "metric₁" j:arg => (D8 j).metric

local notation "Ord₁" j:arg => NativeOrdered 4 1 (col j)
local notation "Ord₂" j:arg => NativeOrdered 4 2 (col j)

def readPair (t : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
    (j : J) (y : E4) (v : Fin 2 → E4) : (col j) × (col j) :=
  Prod.map (encA j).symm (encA j).symm (Obs t j y v)

local notation "Obs₁" => readPair x d n S hS hAb pos anchor hn w hR

def leg (j : J) (i : (I₀).Chart) (a : (D7 j).native.Arrow)
    (hk : (D7 j).native.sourceChart a = i.succ) (hl : (D7 j).native.targetChart a = p₀) :
    Arrow x d n S hn w.Q.D7.charts.beta (idx₀ i) j :=
  selectedArrow x d n S hn (D7 j) a ((idx j) i.succ) ((idx j) (p₀))
    (congrArg (idx j) hk) (congrArg (idx j) hl)

local notation "arrow" => leg x d n S anchor hn w
def colourLift (j : J) (i : (I₀).Chart) (a : (D7 j).native.Arrow)
    (hk : (D7 j).native.sourceChart a = i.succ) (hl : (D7 j).native.targetChart a = p₀)
    (z : E4) : (col j) ≃ₗᵢ[ℝ] ((F₀) i) :=
  (coordinateIsometry (enc₀ i) (encA j) ((QF).E (arrow j i a hk hl) z)).symm
local notation "clr" => colourLift x d n S hS hAb pos anchor hn w hR

private theorem undo_coordinate {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (f : W ≃ₗᵢ[ℝ] AdjointModel)
    (r : AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (x : V) (y : W)
    (h : f y = r (e x)) : x = (coordinateIsometry e f r).symm y := by
  apply (coordinateIsometry e f r).injective
  rw [LinearIsometryEquiv.apply_symm_apply, coordinateIsometry_apply, ← h,
    LinearIsometryEquiv.symm_apply_apply]

private theorem undo_pair {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (f : W ≃ₗᵢ[ℝ] AdjointModel)
    (r : AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (x : V × V) (y : AdjointModel × AdjointModel)
    (h : y = Prod.map r r (Prod.map e e x)) :
    let c := (coordinateIsometry e f r).symm
    x = Prod.map c c (Prod.map f.symm f.symm y) := by
  subst y
  exact Prod.ext
    (undo_coordinate e f r x.1 _ (f.apply_symm_apply _))
    (undo_coordinate e f r x.2 _ (f.apply_symm_apply _))

private theorem read_moved_pair {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (f : W ≃ₗᵢ[ℝ] AdjointModel)
    (r : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (v : Fin 2 → E4) (D D' : E4 →L[ℝ] E4)
    (b : (Fin 2 → E4) → AdjointModel × AdjointModel)
    (old : AdjointModel × AdjointModel) (p : V × V)
    (hd : D = D')
    (ha : b (fun k => D' (v k)) = Prod.map r r old)
    (ho : old = Prod.map e e p) :
    let c := (coordinateIsometry e f r).symm
    p = Prod.map c c (Prod.map f.symm f.symm (b (fun k => D (v k)))) := by
  subst D'
  exact undo_pair e f r p _ (ha.trans (congrArg (Prod.map r r) ho))

private theorem read_moved_jet {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (f : W ≃ₗᵢ[ℝ] AdjointModel)
    (r : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (v u : Fin 2 → E4)
    (X X' : NativeOrdered 4 2 V) (Y Y' : NativeOrdered 4 2 W)
    (hx : X' = X) (hy : Y' = Y) (hc : f (Y' u) = r (e (X' v))) :
    X v = (coordinateIsometry e f r).symm (Y u) := by
  subst X'
  subst Y'
  exact undo_coordinate e f r (X v) (Y u) hc

theorem pair_arrow (t : (CC).TargetCore) (j : J) (i : (I₀).Chart)
    (a : (D7 j).native.Arrow) (hk : (D7 j).native.sourceChart a = i.succ)
    (hl : (D7 j).native.targetChart a = p₀)
    (z : E4) (hz : z ∈ (D7 j).native.arrowDomain a) (hi : z ∈ (I₀).domain i)
    (v : Fin 2 → E4) :
    let c := clr j i a hk hl z
    ((observe (CC) i z t).1,(observe (CC) i z t).2 v) =
      Prod.map c c (Obs₁ t j ((D7 j).native.arrow a z) (fun k => (D7 j).native.derivative a z (v k))) := by
  let F := arrow j i a hk hl
  have hf : z ∈ F.base.source := hz
  p053_kernel_application (read_moved_pair (enc₀ i) (encA j) ((QF).E F z) v) [
    ((D7 j).native.derivative a z).toContinuousLinearMap,
    fderiv ℝ F.base z,
    Obs t j (F.base z),
    Obs t (idx₀ i) z v,
    ((observe (CC) i z t).1, (observe (CC) i z t).2 v),
    derivative_univ (D7 j).native a z hz,
    Knot036.SelectedOutput.along_arrow x d n S hS hAb anchor hn w pos hR t F z hf v,
    Knot036.SelectedOutput.on_selected x d n S hS hAb anchor hn w pos hR t i z hi v]

theorem jet_arrow (s : (CC).SourceCore) (j : J) (i : (I₀).Chart)
    (a : (D7 j).native.Arrow) (hk : (D7 j).native.sourceChart a = i.succ)
    (hl : (D7 j).native.targetChart a = p₀)
    (z : E4) (hz : z ∈ (D7 j).native.arrowDomain a) (v : Fin 2 → E4) :
    orderedCovariantTensor (CC).connection i (s.val i) z v =
      clr j i a hk hl z (orderedCovariantTensor (CA j) (p₀) ((extA s j).val (p₀))
        ((D7 j).native.arrow a z) (fun k => (D7 j).native.derivative a z (v k))) := by
  let y := (D7 j).native.arrow a z
  let s' := extA s j
  p053_kernel_application (read_moved_jet (enc₀ i) (encA j)
      ((QF).E (arrow j i a hk hl) z) v) [
    fun k : Fin 2 => (D7 j).native.derivative a z (v k),
    orderedCovariantTensor (CC).connection i (s.val i) z,
    orderedCovariantTensorJet (q := 1) (Rq := (D29 j).tensor.ordered 1)
      (CA j) s' 1 i.succ z,
    orderedCovariantTensor (CA j) (p₀) (s'.val (p₀)) y,
    orderedCovariantTensorJet (q := 1) (Rq := (D29 j).tensor.ordered 1)
      (CA j) s' 1 (p₀) y,
    expand_old x d n S hS hAb pos anchor hn w hR hphi mu s j i z,
    core_jet_one (R := (D29 j).tensor.ordered 1) (CA j) s' (p₀) y,
    first_arrow x d n S hS hAb pos anchor hn w hR j s' a z hz i.succ (p₀) hk hl v]

#print axioms readPair
#print axioms leg
#print axioms colourLift
#print axioms pair_arrow
#print axioms jet_arrow
end Knot036.Added
end
