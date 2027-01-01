import P053KernelApplication
import P037DeferredProofConversion
import FastBound
import TensorColour
import P037SameOriginalWitness
import FixedColour
import SpinAlgebra
import SpinCommutant

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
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
open NativeFiniteJets

private theorem sourceFrame_colour {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Set Plane) (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ y ∈ U, ∀ v w : Plane, g y v w = g y w v)
    (hpos : ∀ y ∈ U, ∀ v : Plane, v ≠ 0 → 0 < g y v v)
    (b : Module.Basis (Fin 4) ℝ Plane) (colour : V ≃ₗᵢ[ℝ] RGB)
    (z : Plane) (hz : z ∈ U) (L : V →L[ℝ] V) (T : NativeOrdered 4 1 V) :
    P038Geometry.sourceFrameField U g hsym hpos b colour z (tensorColour L T) =
      spread (recolour colour L) (P038Geometry.sourceFrameField U g hsym hpos b colour z T) := by
  have hRead (S : NativeOrdered 4 1 V) (j : Fin 4) :
      readCol j (P038Geometry.sourceFrameField U g hsym hpos b colour z S) =
        colour (S (fun _ => P038Geometry.unitFrameField U g hsym hpos b j z)) := by
    apply (WithLp.ext_iff 2).mpr
    funext a
    change readCol j (P038Geometry.sourceFrameField U g hsym hpos b colour z S) a =
      colour (S (fun _ => P038Geometry.unitFrameField U g hsym hpos b j z)) a
    rw [readCol_read]
    exact P038Geometry.sourceFrameField_apply U g hsym hpos b colour z hz S j a
  apply readCol_ext
  intro j
  have ec (v : V) : recolour colour L (colour v) = colour (L v) := by
    change colour (L (colour.symm (colour v))) = _
    rw [colour.symm_apply_apply]
  simp only [readCol_spread, hRead, tensorColour_apply, ec]

private theorem scalar_spread {y z : Fibre} (a : ℝ) (L : FlatOp)
    (h : y = L z) : a • y = L (a • z) :=
  (congrArg (fun v : Fibre => a • v) h).trans (map_smul L a z).symm

private theorem scaled_sourceFrame_colour {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Set Plane) (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ y ∈ U, ∀ v w : Plane, g y v w = g y w v)
    (hpos : ∀ y ∈ U, ∀ v : Plane, v ≠ 0 → 0 < g y v v)
    (b : Module.Basis (Fin 4) ℝ Plane) (colour : V ≃ₗᵢ[ℝ] RGB)
    (z : Plane) (hz : z ∈ U) (L : V →L[ℝ] V) (T : NativeOrdered 4 1 V) (a : ℝ) :
    let fr : NativeOrdered 4 1 V →L[ℝ] Fibre :=
      (P038Geometry.sourceFrameField U g hsym hpos b colour z).toContinuousLinearMap
    (a • fr) (tensorColour L T) = spread (recolour colour L) ((a • fr) T) :=
  scalar_spread a (spread (recolour colour L))
    (sourceFrame_colour U g hsym hpos b colour z hz L T)

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance rColourTopo : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance rColourMeas : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance rColourBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance rColourT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native

def original_source_colour (i : w.Q.D7.native.Chart) (z : Plane)
    (hz : z ∈ w.Q.D7.native.domain i) (L : (F) i →L[ℝ] (F) i) (T : NativeOrdered 4 1 ((F) i)) :=
  scaled_sourceFrame_colour ((A).domain i) ((g).tensor i) ((g).symmetric i) ((g).positive i)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((clr) i) z hz L T
    (P038Geometry.originalHalfDensity x d n S anchor hn w.Q i z)

#print axioms Knot036.Chart.original_source_colour
end Knot036.Chart
