import P053KernelApplication
import LineField036
import TraceSlots036
import OrientationTest036
import AnchorCharts036
import Helmholtz036
import ZeroEnergy
import AddedStar

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart
open Knot036.Trivial

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "g" => w.Q.D8.metric


open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh
open Knot036.Gaussian
open Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "μ₀" i:arg => volume.restrict ((A).domain i)


open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry
open private frame_value from OrientationTest036

private theorem star_slots_of_frame {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : Frame4) (a t : NativeAlternating 4 2 Y)
    (h : actualTwoFormFrameCoefficient a
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map R.toLinearEquiv) =
        actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient t
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map R.toLinearEquiv))) :
    let e := fun j => R (unit j)
    ∀ k : Fin 6, a ![e (pairFirst k),e (pairSecond k)] =
      t ![e (pairFirst (complementaryPair k)),e (pairSecond (complementaryPair k))] := by
  have he : ⇑((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map R.toLinearEquiv) =
      fun j => R (unit j) := by
    funext j
    change R (EuclideanSpace.basisFun (Fin 4) ℝ j) = R (unit j)
    exact congrArg (fun v => R v) (EuclideanSpace.basisFun_apply _ _ _)
  rw [he] at h
  intro _ k
  exact congrFun h k

theorem stars_at (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) (t : (F2) i) :
    let e := fun j => (RFr) i z (unit j)
    ∀ k : Fin 6, (H).star i z t ![e (pairFirst k),e (pairSecond k)] =
      t ![e (pairFirst (complementaryPair k)),e (pairSecond (complementaryPair k))] := by
  p053_kernel_application (star_slots_of_frame ((RFr) i z) ((H).star i z t) t)
    [P038Geometry.originalHodge_smoothFrame x d n S hS hAb anchor hn w.Q i z hz t]

theorem top_frame (a : Plane [⋀^Fin 4]→L[ℝ] ℂ) (R : Frame4) :
    (a (fun i => R (unit i))).re =
      (a unit).re * LinearMap.det R.toLinearEquiv.toLinearMap := by
  have h : (EuclideanSpace.basisFun (Fin 4) ℝ : Fin 4 → Plane) = unit := by
    funext j
    exact EuclideanSpace.basisFun_apply _ _ _
  have he := frame_value (Complex.reCLM.compContinuousAlternatingMap a) R.toContinuousLinearMap
  rw [h] at he
  exact he

#print axioms stars_at
#print axioms top_frame
end Knot036.Coh
end
