import P037SameOriginalWitness
import TwistedMatrix
import OriginalD31Symbol

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory
open Topology
open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

section Slots
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def takeSlot (T : NativeOrdered 4 2 E) (j : Fin 4) : NativeOrdered 4 1 E :=
  T.curryLeft (unit j)

theorem takeSlot_apply (T : NativeOrdered 4 2 E) (j : Fin 4) (v : Fin 1 → Plane) :
    takeSlot T j v = T (Fin.cons (unit j) v) :=
  ContinuousMultilinearMap.curryLeft_apply T (unit j) v

theorem takeSlot_add (T U : NativeOrdered 4 2 E) (j : Fin 4) :
    takeSlot (T + U) j = takeSlot T j + takeSlot U j := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem takeSlot_sub (T U : NativeOrdered 4 2 E) (j : Fin 4) :
    takeSlot (T - U) j = takeSlot T j - takeSlot U j := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

private theorem slot_basis_sum (T : NativeOrdered 4 2 E)
    (C : Fin 4 → NativeOrdered 4 2 E)
    (hRead : ∀ j (v : Fin 2 → Plane), C j v = (v 0) j • T (Fin.cons (unit j) (Fin.tail v))) :
    T = ∑ j, C j := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hBasis : (∑ j : Fin 4, (v 0) j • unit j) = v 0 := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (v 0)
  calc
    T v = (T.curryLeft (v 0)) (Fin.tail v) := by
      rw [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    _ = (T.curryLeft (∑ j : Fin 4, (v 0) j • unit j)) (Fin.tail v) :=
      congrArg (fun y : Plane => (T.curryLeft y) (Fin.tail v)) hBasis.symm
    _ = ∑ j : Fin 4, (v 0) j • T (Fin.cons (unit j) (Fin.tail v)) := by
      simp only [map_sum, map_smul]
      exact map_sum (ContinuousMultilinearMap.applyAddHom (Fin.tail v))
        (fun j => (v 0) j • T.curryLeft (unit j)) Finset.univ
    _ = ∑ j, C j v := Finset.sum_congr rfl (fun j _ => (hRead j v).symm)
    _ = _ := (map_sum (ContinuousMultilinearMap.applyAddHom v) C Finset.univ).symm

private theorem tensor_from_unit (P : (Plane →L[ℝ] ℝ) →
    NativeOrdered 4 1 E →L[ℝ] NativeOrdered 4 2 E)
    (hP : ∀ (ξ : Plane →L[ℝ] ℝ) (a : NativeOrdered 4 1 E) (v : Fin 2 → Plane),
      P ξ a v = ξ (v 0) • a (Fin.tail v))
    (T : NativeOrdered 4 2 E) :
    T = ∑ j : Fin 4, P (EuclideanSpace.proj j) (takeSlot T j) :=
  slot_basis_sum T (fun j => P (EuclideanSpace.proj j) (takeSlot T j)) (fun j v =>
    (hP (EuclideanSpace.proj j) (takeSlot T j) v).trans
      (congrArg (fun z => (v 0) j • z) (takeSlot_apply T j (Fin.tail v))))

end Slots

open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02
open Geometry.GG26CanonicalFibre
open GG28Construction
open P037SameWitness

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
  (w : Paired x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7

theorem pure_slots (i : w.Q.D7.native.Chart) (T : NativeOrdered 4 2 ((F) i)) :
    T = ∑ j : Fin 4, P038Commutator.pureTensor x d n S hS hAb anchor hn w.Q i
      (EuclideanSpace.proj j) (takeSlot T j) := by
  exact tensor_from_unit (P038Commutator.pureTensor x d n S hS hAb anchor hn w.Q i)
    (P038Commutator.pureTensor_apply x d n S hS hAb anchor hn w.Q i) T

#print axioms takeSlot
#print axioms takeSlot_apply
#print axioms takeSlot_add
#print axioms takeSlot_sub
#print axioms pure_slots

end Knot036.Chart
end
