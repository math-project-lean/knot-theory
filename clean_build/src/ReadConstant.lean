import K036ExplicitApplication
import TensorSlots
import OriginalProjection
import TargetMatch
import RetainedClosedOutside
import PureOutput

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR

variable (i : w.Q.D7.native.Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f (w.Q.D7.native.domain i) →
      ∀ z ∈ w.Q.D7.native.domain i, chartOp x d n S hS hAb pos anchor hn w hR i f z = operate a b f z)
    (z : Plane) (hz : z ∈ w.Q.D7.native.domain i)

private theorem project_slots_sum (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : NativeOrdered 4 2 E)
    (pr : NativeOrdered 4 2 E →ₗ[ℝ] (E × NativeAlternating 4 2 E))
    (out : (E × NativeAlternating 4 2 E) →L[ℝ] Fibre)
    (parts : Fin 4 → NativeOrdered 4 2 E) (values : Fin 4 → Fibre)
    (he : T = ∑ j, parts j) (hp : ∀ j, out (pr (parts j)) = values j) :
    out (pr T) = ∑ j, values j := by
  rw [he, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hp j

private theorem read_constant_chain (D : Set Plane)
    (op : (Plane → Fibre) → Plane → Fibre) (c : FirstMatrix) (e : ZeroMatrix)
    (y : Plane) (v rhs : Fibre)
    (hlaw : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f D →
      ∀ t ∈ D, op f t = operate c e f t)
    (hy : y ∈ D) (hp : op (fun _ => v) y = rhs) :
    e y v = rhs := by
  have hc : operate c e (fun _ => v) y = e y v := by
    simp [operate]
  exact hc.symm.trans ((hlaw (fun _ => v) contDiffOn_const y hy).symm.trans hp)

include hL hz


theorem project_slots (T : NativeOrdered 4 2 ((F) i)) :
    (PT) i z (Knot036.Cutoff.project (g) (H) i z T) =
      ∑ j, a j z ((PS) i z (takeSlot T j)) := by
  let parts := fun j : Fin 4 =>
    P038Commutator.pureTensor x d n S hS hAb anchor hn w.Q i
      (EuclideanSpace.proj j) (takeSlot T j)
  let values := fun j : Fin 4 => a j z ((PS) i z (takeSlot T j))
  p053_kernel_application (project_slots_sum ((F) i) T)
    [Knot036.Cutoff.project (g) (H) i z, (PT) i z, parts, values,
     k036_call (pure_slots x d n S hS hAb anchor hn w) [i, T],
     (fun j : Fin 4 => k036_call (pure_output x d n S hS hAb pos anchor hn w hR)
       [i, a, b, hL, z, hz, j, takeSlot T j])]

theorem read_constant (v : Fibre) :
    b z v = ∑ j, a j z ((PS) i z (takeSlot
      (orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z) j)) := by
  let T := orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z
  let rhs := ∑ j : Fin 4, a j z ((PS) i z (takeSlot T j))
  p053_kernel_application (read_constant_chain)
    [w.Q.D7.native.domain i, chartOp x d n S hS hAb pos anchor hn w hR i,
     a, b, z, v, rhs, hL, hz,
     k036_call (project_slots x d n S hS hAb pos anchor hn w hR)
       [i, a, b, hL, z, hz, T]]
#print axioms project_slots
#print axioms read_constant
end Knot036.Chart
end
