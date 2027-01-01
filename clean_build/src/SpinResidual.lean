import TensorSlots
import SourceRecolour
import BlockJet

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

private theorem takeSlot_colour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (T : NativeOrdered 4 2 E) (j : Fin 4) :
    takeSlot (tensorColour L T) j = tensorColour L (takeSlot T j) := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [takeSlot_apply, tensorColour_apply]

private theorem commute_in_fibre {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y]
    (U : Set Plane) (z : Plane) (hz : z ∈ U) (hU : IsOpen U)
    (e : Y ≃ₗᵢ[ℝ] RGB) (K : ColOp) (v : Fibre) (j : Fin 4)
    (P : NativeOrdered 4 1 Y → Fibre)
    (I : Plane → Fibre →L[ℝ] NativeOrdered 4 1 Y)
    (T : NativeOrdered 4 1 Y → NativeOrdered 4 2 Y)
    (hs : ContDiffOn ℝ ∞ I U)
    (hi : ∀ y ∈ U, ∀ L : Y →L[ℝ] Y, I y (spread (recolour e L) v) = tensorColour L (I y v))
    (hp : ∀ (L : Y →L[ℝ] Y) a, P (tensorColour L a) = spread (recolour e L) (P a))
    (ht : ∀ (L : Y →L[ℝ] Y) a, T (tensorColour L a) = tensorColour L (T a)) :
    P (takeSlot (orderedDerivativeTensor (fun y => I y (spread K v)) z -
        T (I z (spread K v))) j) =
      spread K (P (takeSlot (orderedDerivativeTensor (fun y => I y v) z - T (I z v)) j)) := by
  let L : Y →L[ℝ] Y :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (K.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hL : recolour e L = K := by
    letI : FiniteDimensional ℝ Y := FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
    apply ContinuousLinearMap.ext
    intro a
    rw [recolour_apply]
    change e (e.symm (K (e (e.symm a)))) = K a
    simp only [e.apply_symm_apply]
  have hInv (y : Plane) (hy : y ∈ U) : I y (spread K v) = tensorColour L (I y v) := by
    simpa only [hL] using hi y hy L
  have hP (a : NativeOrdered 4 1 Y) : P (tensorColour L a) = spread K (P a) := by
    simpa only [hL] using hp L a
  have hC : ContDiffOn ℝ ∞ (fun y => I y v) U := hs.clm_apply contDiffOn_const
  have hD := derivative_colour L (fun y => I y v) (fun y => I y (spread K v)) z
    ((hC.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hU.eventually_mem hz).mono hInv)
  rw [hD,hInv z hz,ht,← map_sub (tensorColour (d := 4) (q := 2) L),takeSlot_colour,hP]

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
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q

private def tanPart (i : w.Q.D7.native.Chart) (z : Plane)
    (T : NativeOrdered 4 1 ((F) i)) : NativeOrdered 4 2 ((F) i) :=
  tangentConnectionTensor (Conn) i z T

local notation "tanV" => tanPart x d n S hS hAb anchor hn w

def spinResidual (i : w.Q.D7.native.Chart) (z : Plane) (v : Fibre) (j : Fin 4) : Fibre :=
  (PS) i z (takeSlot (orderedDerivativeTensor (fun y => (SI) i y v) z -
    (tanV) i z ((SI) i z v)) j)

def spinResidual_commute (i : w.Q.D7.native.Chart) (z : Plane)
    (hz : z ∈ w.Q.D7.native.domain i) (K : ColOp) (v : Fibre) (j : Fin 4) :=
  commute_in_fibre ((A).domain i) z hz ((A).domain_open i) ((clr) i) K v j
    (fun a => (PS) i z a) ((SI) i) ((tanV) i z)
    (P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i)
    (fun y hy L => original_inverse_colour x d n S hS hAb pos anchor hn w hR i y hy L v)
    (fun L a => original_source_colour x d n S hS hAb pos anchor hn w hR i z hz L a)
    (fun L a => tangent_colour (Conn) i z L a)

#print axioms spinResidual
#print axioms spinResidual_commute

end Knot036.Chart

end
