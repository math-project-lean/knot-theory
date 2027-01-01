import K036ExplicitApplication
import SpinResidual
import ColourDirection
import EraseColour
import BlockTwist
import CapClosedIntegral
import AtlasRead
import ReadConstant
import NeckBinding

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR


local notation "cc" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "spinF" => spinResidual x d n S hS hAb pos anchor hn w hR

private theorem slot_split (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NativeOrdered 4 1 E →L[ℝ] Fibre) (X Y Z : NativeOrdered 4 2 E) (j : Fin 4)
    (colour : Fibre) (hc : P (takeSlot Y j) = colour) :
    P (takeSlot (X + Y - Z) j) =
      P (takeSlot (X - Z) j) + colour := by
  rw [show X + Y - Z = X - Z + Y by abel, takeSlot_add, map_add, hc]

theorem read_decompose (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (v : Fibre) (j : Fin 4) :
    (PS) i z (takeSlot (orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z) j) =
      (spinF) i z v j + spread ((cc) i z (unit j)) v := by
  let f := fun y : Plane => (SI) i y v
  p053_kernel_application (slot_split ((F) i))
    [(PS) i z, orderedDerivativeTensor f z,
     colourConnectionTensor (Conn) i z (f z), tangentConnectionTensor (Conn) i z (f z),
     j, spread ((cc) i z (unit j)) v,
     k036_call (colour_direction x d n S hS hAb pos anchor hn w hR) [i, z, hz, v, j]]

private theorem erase_from_slots (c : FirstMatrix) (e : ZeroMatrix) (C : Connection RGB)
    (y : Plane) (hc : ∀ j, IsSpin (c j y)) (G R : Fibre → Fin 4 → Fibre)
    (hG : ∀ K v j, G (spread K v) j = spread K (G v j))
    (hr : ∀ v, e y v = ∑ j, c j y (R v j))
    (hd : ∀ v j, R v j = G v j + spread (C y (unit j)) v) :
    IsSpin (eraseColour c e C y) := by
  refine erase_spin c e C y hc G hG ?_
  intro v
  refine (hr v).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (c j y) (hd v j)

variable (i : w.Q.D7.native.Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f (w.Q.D7.native.domain i) →
      ∀ z ∈ w.Q.D7.native.domain i, chartOp x d n S hS hAb pos anchor hn w hR i f z = operate a b f z)
    (z : Plane) (hz : z ∈ w.Q.D7.native.domain i)

include hL hz


theorem erase_actual (hA : ∀ j, IsSpin (a j z)) :
    IsSpin (eraseColour a b ((cc) i) z) := by
  let slots := fun (v : Fibre) (j : Fin 4) =>
    (PS) i z (takeSlot (orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z) j)
  p053_kernel_application (erase_from_slots)
    [a, b, (cc) i, z, hA, (spinF) i z, slots,
     k036_call (spinResidual_commute x d n S hS hAb pos anchor hn w hR) [i, z, hz],
     k036_call (read_constant x d n S hS hAb pos anchor hn w hR) [i, a, b, hL, z, hz],
     k036_call (read_decompose x d n S hS hAb pos anchor hn w hR) [i, z, hz]]
#print axioms read_decompose
#print axioms erase_actual
end Knot036.Chart
end
