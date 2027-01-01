import K036ExplicitApplication
import NeutralPost036
import NeutralStrip036
import ColourDirection
import EraseColour
import NeutralSpace036
import ReadConstant

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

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
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR

open Gaussian

variable (i : w.Q.D7.native.Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f (w.Q.D7.native.domain i) →
      ∀ z ∈ w.Q.D7.native.domain i, chartOp x d n S hS hAb pos anchor hn w hR i f z = operate a b f z)
    (z : Plane) (hz : z ∈ w.Q.D7.native.domain i)





def flat_chartOp (i : (A).Chart) (f : Plane → Fibre) (z : Plane) : Fibre :=
  readOperator (A) (F) (g) (Trivial.silent (A) (F) (g)) (H) i ((SI) i) ((PT) i) f z

local notation "C₀" => chartConnection x d n S hS hAb pos anchor hn w hR

local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR

private theorem flat_project_sub (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pr : NativeOrdered 4 2 E →ₗ[ℝ] (E × NativeAlternating 4 2 E))
    (out : (E × NativeAlternating 4 2 E) →L[ℝ] Fibre)
    (src : NativeOrdered 4 1 E →L[ℝ] Fibre)
    (W Z Y : NativeOrdered 4 2 E)
    (c : FirstMatrix) (e : ZeroMatrix) (R : Connection RGB)
    (φ : Plane → Fibre) (y : Plane)
    (hs : W = Z - Y)
    (ha : out (pr Z) = operate c e φ y)
    (hp : out (pr Y) = ∑ j, c j y (src (takeSlot Y j)))
    (hc : ∀ j : Fin 4, src (takeSlot Y j) = spread (R y (unit j)) (φ y)) :
    out (pr W) = operate c (eraseColour c e R) φ y := by
  have he : out (pr Y) = extra c (originalForm R) y (φ y) := by
    refine hp.trans ?_
    simp only [extra, originalForm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (c j y) (hc j)
  rw [hs, map_sub, map_sub, ha, he]
  simp only [operate, eraseColour, ContinuousLinearMap.sub_apply]
  abel

include hL hz in
theorem flat_chart_match (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f ((A).domain i)) :
    flat_chartOp x d n S hS hAb pos anchor hn w hR i f z =
      operate a (eraseColour a b ((C₀) i)) f z := by
  let T : Plane → NativeOrdered 4 1 ((F) i) := fun y => (SI) i y (f y)
  let W := orderedCovariantTensor (Trivial.silent (A) (F) (g)) i T z
  let Z := orderedCovariantTensor (Conn) i T z
  let Y := colourConnectionTensor (Conn) i z (T z)
  let hu := strip_tensor (Conn) (g) (by rfl) i T z
  p053_kernel_application (flat_project_sub ((F) i))
    [Knot036.Cutoff.project (g) (H) i z, (PT) i z, (PS) i z,
     W, Z, Y, a, b, (C₀) i, f, z, hu, hL f hf z hz,
     k036_call (project_slots x d n S hS hAb pos anchor hn w hR)
       [i, a, b, hL, z, hz, Y],
     k036_call (colour_direction x d n S hS hAb pos anchor hn w hR)
       [i, z, hz, f z]]
#print axioms flat_chartOp
#print axioms flat_chart_match
end Knot036.Clear
end