import K036ExplicitApplication
import ActualResidual036
import CapSelectedZero
import EraseActual
import PairedTravel036
import LocalDensity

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
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR


local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR

local notation "ZC" => fun i => srcConn ((RFr) i) ((ΓFr) i) ((HH) i) ((KK) i)
local notation "ZP" => fun i => frameSymbol primary (frameMap ((RFr) i))

private theorem covariant_from_parts (R : Plane → Frame4) (Γ : TangentConn)
    (h : Plane → ℝ) (K : Connection RGB) (z : Plane) (v : Fibre) (j : Fin 4)
    (value residual : Fibre)
    (hd : value = residual + spread (K z (unit j)) v)
    (hr : residual = spinLift (frameConn Γ R z (unit j)) v + logHalf h z (unit j) • v) :
    value = srcConn R Γ h K z (unit j) v := by
  rw [hd, hr, srcConn, sumConn_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  abel

private theorem term_from_slots (a : FirstMatrix) (b : ZeroMatrix)
    (p : FirstMatrix) (C : FibreConn) (z : Plane)
    (slots : Fibre → Fin 4 → Fibre)
    (ha : ∀ j, a j z = p j z)
    (hc : ∀ v, b z v = ∑ j, a j z (slots v j))
    (hs : ∀ v j, slots v j = C z (unit j) v) :
    b z = diracTerm p C z := by
  apply ContinuousLinearMap.ext
  intro v
  refine (hc v).trans ?_
  unfold diracTerm
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg (a j z) (hs v j)).trans
    (congrArg (fun T : FlatOp => T (C z (unit j) v)) (ha j))

theorem read_covariant (i : w.Q.D7.native.Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (v : Fibre) (j : Fin 4) :
    (PS) i z (takeSlot (orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z) j) =
      (ZC) i z (unit j) v := by
  let value := (PS) i z (takeSlot (orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z) j)
  let residual := spinResidual x d n S hS hAb pos anchor hn w hR i z v j
  p053_kernel_application (covariant_from_parts)
    [(RFr) i, (ΓFr) i, (HH) i, (KK) i, z, v, j, value, residual,
     k036_call (read_decompose x d n S hS hAb pos anchor hn w hR) [i, z, hz, v, j],
     k036_call (physical_residual x d n S hS hAb pos anchor hn w hR) [i, z, hz, v, j]]

theorem original_term (i : w.Q.D7.native.Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f ((A).domain i) →
      ∀ z ∈ (A).domain i, (L) i f z = operate a b f z)
    (ha : ∀ j, EqOn (a j) ((ZP) i j) ((A).domain i)) :
    EqOn b (diracTerm ((ZP) i) ((ZC) i)) ((A).domain i) := by
  intro z hz
  let slots := fun (v : Fibre) (j : Fin 4) =>
    (PS) i z (takeSlot (orderedCovariantTensor (Conn) i (fun y => (SI) i y v) z) j)
  p053_kernel_application (term_from_slots)
    [a, b, (ZP) i, (ZC) i, z, slots, (fun j : Fin 4 => ha j hz),
     k036_call (read_constant x d n S hS hAb pos anchor hn w hR) [i, a, b, hL, z, hz],
     k036_call (read_covariant x d n S hS hAb pos anchor hn w hR) [i, z, hz]]
#print axioms read_covariant
#print axioms original_term
end Knot036.Chart
end
