import P053KernelApplication
import TensorSlots
import SourceRecolour
import BlockJet
import ChartConnection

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

private theorem transportColourSlot {Y : Type*} (P : Y → Fibre)
    (L : Fibre → Fibre) (v : Fibre) (f a b : Y)
    (he : a=b) (hc : P b=L (P f)) (hi : P f=v) :
    P a=L v :=
  (congrArg P he).trans (hc.trans (congrArg L hi))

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
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR


theorem colour_direction (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (v : Fibre) (j : Fin 4) :
    (PS) i z (takeSlot (colourConnectionTensor (Conn) i z ((SI) i z v)) j) =
      spread (chartConnection x d n S hS hAb pos anchor hn w hR i z (unit j)) v := by
  let M := (Conn).coefficient i z (unit j)
  let he : takeSlot (colourConnectionTensor (Conn) i z ((SI) i z v)) j =
      tensorColour M ((SI) i z v) := by
    apply ContinuousMultilinearMap.ext
    intro q
    have ha := colourConnectionTensor_apply (Conn) i z ((SI) i z v) (Fin.cons (unit j) q)
    have hq : Fin.tail (Fin.cons (unit j) q : Fin 2 → Plane) = q := by
      funext k
      fin_cases k
      rfl
    have hb := congrArg (fun l => M ((SI) i z v l)) hq
    k036_done (takeSlot_apply (colourConnectionTensor (Conn) i z ((SI) i z v)) j q).trans
      (ha.trans hb)
  let hc := original_source_colour x d n S hS hAb pos anchor hn w hR i z hz M ((SI) i z v)
  let hi := P038Geometry.originalPhysicalSource_source_inverse x d n S hS hAb pos anchor hn w.Q hR i z hz v
  p053_kernel_application (transportColourSlot (fun a => (PS) i z a)
    (fun x' => spread (chartConnection x d n S hS hAb pos anchor hn w hR i z (unit j)) x') v
    ((SI) i z v) (takeSlot (colourConnectionTensor (Conn) i z ((SI) i z v)) j)
    (tensorColour M ((SI) i z v))) [he,hc,hi]
#print axioms colour_direction
end Knot036.Chart
end
