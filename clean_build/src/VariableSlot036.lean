import K036ExplicitApplication
import K036IncomingRetainedTensor
import K036HomComponents
import K036CylinderIncoming
import K036GapIncoming
import K036GapOutgoing
import TargetBackBound
import CapClosedOutside
import IncomingCapGap
import PhysicalMixed
import TargetDeckObservation
import DualColumn
import RetainedClosedGap
import OriginalTerm036

set_option linter.unusedSectionVars false

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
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

private theorem derivative_slot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane → NativeOrdered 4 1 E) (z : Plane) (j : Fin 4) :
    takeSlot (orderedDerivativeTensor T z) j = fderiv ℝ T z (unit j) := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hHead : (Fin.cons (unit j) v : Fin 2 → Plane) 0 = unit j := rfl
  rw [takeSlot_apply, orderedDerivativeTensor_apply, hHead, Fin.tail_cons]

private theorem slot_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U T : Plane → NativeOrdered 4 1 E) (z : Plane) (j : Fin 4)
    (d : NativeOrdered 4 1 E) (c t : NativeOrdered 4 2 E)
    (h : fderiv ℝ U z (unit j) = d + fderiv ℝ T z (unit j)) :
    takeSlot (orderedDerivativeTensor U z + c - t) j =
      d + takeSlot (orderedDerivativeTensor T z + c - t) j := by
  have h0 : takeSlot (orderedDerivativeTensor U z) j = d + takeSlot (orderedDerivativeTensor T z) j :=
    (derivative_slot U z j).trans (h.trans (congrArg (d + ·) (derivative_slot T z j).symm))
  apply ContinuousMultilinearMap.ext
  intro v
  change takeSlot (orderedDerivativeTensor U z) j v + takeSlot c j v - takeSlot t j v =
    d v + (takeSlot (orderedDerivativeTensor T z) j v + takeSlot c j v - takeSlot t j v)
  rw [h0]
  change d v + takeSlot (orderedDerivativeTensor T z) j v + takeSlot c j v - takeSlot t j v = _
  abel

private theorem physical_slot_delta (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Plane → Fibre →L[ℝ] NativeOrdered 4 1 E)
    (P : NativeOrdered 4 1 E →L[ℝ] Fibre)
    (f : Plane → Fibre) (z : Plane) (j : Fin 4)
    (c t : NativeOrdered 4 2 E) (q : Fibre)
    (s : Set Plane) (hs : IsOpen s) (hz : z ∈ s)
    (hR : ContDiffOn ℝ ∞ R s) (hf : DifferentiableAt ℝ f z)
    (hInv : ∀ v : Fibre, P (R z v) = v)
    (hRead : P (takeSlot (orderedDerivativeTensor (fun y => R y (f z)) z + c - t) j) = q) :
    P (takeSlot (orderedDerivativeTensor (fun y => R y (f y)) z + c - t) j) =
      fderiv ℝ f z (unit j) + q := by
  let U : Plane → NativeOrdered 4 1 E := fun y => R y (f y)
  let T : Plane → NativeOrdered 4 1 E := fun y => R y (f z)
  have hr : DifferentiableAt ℝ R z :=
    (hR.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hVariable : fderiv ℝ U z (unit j) =
      R z (fderiv ℝ f z (unit j)) + fderiv ℝ R z (unit j) (f z) := by
    change fderiv ℝ (fun y => R y (f y)) z (unit j) = _
    rw [fderiv_clm_apply hr hf] <;> rfl
  have hFixed : fderiv ℝ T z (unit j) = fderiv ℝ R z (unit j) (f z) := by
    change fderiv ℝ (fun y => R y (f z)) z (unit j) = _
    rw [fderiv_clm_apply hr (differentiableAt_const (f z))]
    simp
  let D : NativeOrdered 4 1 E := R z (fderiv ℝ f z (unit j))
  have hDerivative : fderiv ℝ U z (unit j) = D + fderiv ℝ T z (unit j) :=
    hVariable.trans (congrArg (fun E : NativeOrdered 4 1 E => D + E) hFixed.symm)
  exact (congrArg P (slot_delta U T z j D c t hDerivative)).trans
    ((map_add P D _).trans (congrArg₂ (· + ·) (hInv (fderiv ℝ f z (unit j))) hRead))

private theorem physical_slot_basis (L M : Plane →L[ℝ] Fibre) (v : Plane)
    (hUnit : ∀ j : Fin 4, L (unit j) = M (unit j)) : L v = M v := by
  have hBasis : (∑ j : Fin 4, v j • unit j) = v := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  rw [← hBasis]
  simp only [map_sum, map_smul, hUnit]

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
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "ZC" => fun i => srcConn ((RFr) i) ((ΓFr) i) ((HH) i) ((KK) i)

theorem variable_slot (i : w.Q.D7.native.Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (f : Plane → Fibre) (hf : DifferentiableAt ℝ f z) (j : Fin 4) :
    (PS) i z (takeSlot (orderedCovariantTensor (Conn) i (fun y => (SI) i y (f y)) z) j) =
      fderiv ℝ f z (unit j) + (ZC) i z (unit j) (f z) := by
  let V := (SI) i z (f z)
  k036_bind (physical_slot_delta ((F) i)) from_slots
    [(SI) i, (PS) i z, f, z, j,
     colourConnectionTensor (Conn) i z V, tangentConnectionTensor (Conn) i z V,
     (ZC) i z (unit j) (f z), (A).domain i, (A).domain_open i, hz,
     P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i,
     hf, P038Geometry.originalPhysicalSource_source_inverse x d n S hS hAb pos anchor hn w.Q hR i z hz,
     k036_call (read_covariant x d n S hS hAb pos anchor hn w hR) [i, z, hz, f z, j]]

theorem variable_slot_all (i : w.Q.D7.native.Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (f : Plane → Fibre) (hf : DifferentiableAt ℝ f z) (v : Plane) :
    (PS) i z ((orderedCovariantTensor (Conn) i (fun y => (SI) i y (f y)) z).curryLeft v) =
      fderiv ℝ f z v + (ZC) i z v (f z) := by
  let T := orderedCovariantTensor (Conn) i (fun y => (SI) i y (f y)) z
  let L : Plane →L[ℝ] Fibre := ((PS) i z).comp T.curryLeft
  let M : Plane →L[ℝ] Fibre := fderiv ℝ f z +
    (ContinuousLinearMap.apply ℝ Fibre (f z)).comp ((ZC) i z)
  k036_bind (physical_slot_basis L M v) from_slots
    [variable_slot x d n S hS hAb pos anchor hn w hR i z hz f hf]

#print axioms variable_slot
#print axioms variable_slot_all

end Knot036.Chart

end
