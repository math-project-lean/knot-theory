import P012GG28GlobalCall
import P012OutgoingNativeAccessors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]

section NativeSelected
variable {x d S}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ}
  {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S (NeZero.pos n) g β p a)

local instance p012GG28CapCharts : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance p012GG28CapManifold : IsManifold (𝓡∂4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

def OriginalOutgoing933Window.nativePair (q₀ : axisBox a N.radius) :=
  outgoing884Pair x d n (NeZero.pos n) a N.radius N.L N.embedding q₀
    original891SourceFrame original891TargetFrame

def OriginalOutgoing933Window.nativeChart (q₀ : axisBox a N.radius) :=
  outgoing877CoordinateChart x d n (NeZero.pos n)
    (outgoing865SameInteriorLift x d n (NeZero.pos n) N.L q₀) original891TargetFrame

def OriginalOutgoing933Window.retainedToCap (q₀ : axisBox a N.radius) :
    Model 4 → CapFilledCarrier x d n :=
  native895Forward original891SourceFrame (N.nativePair q₀) (N.nativeChart q₀)

def OriginalOutgoing933Window.capToRetained (q₀ : axisBox a N.radius) :
    CapFilledCarrier x d n → Model 4 :=
  native895Inverse original891SourceFrame (N.nativePair q₀) (N.nativeChart q₀)

def OriginalOutgoing933Window.retainedDomain (q₀ : axisBox a N.radius) : Set (Model 4) :=
  original891SourceFrame '' N.nativeDomain q₀

def OriginalOutgoing933Window.capDomain (q₀ : axisBox a N.radius) :
    Set (CapFilledCarrier x d n) :=
  N.nativeChart q₀ '' (N.nativePair q₀ '' N.nativeDomain q₀)

/-- Literal original native cap inverse, obtained from this selected GG05
witness, is the inverse of its actual cap posting. -/
theorem OriginalOutgoing933Window.actual_cap_arrow_read
    (q₀ : axisBox a N.radius) (y : OriginalCapRange x d N.L)
    (hy : y.val∈(N.nativeChart q₀).target) :
    N.retainedToCap q₀ (originalBoxPos (originalCapToRetained x d N.L N.embedding y))=y.val ∧
    N.capToRetained q₀ y.val=originalBoxPos (originalCapToRetained x d N.L N.embedding y) :=
  original_cap_arrow_native_read x d N.L N.embedding q₀
    original891SourceFrame original891TargetFrame y hy

theorem OriginalOutgoing933Window.actual_native_inverse_slots
    (q₀ : axisBox a N.radius) :
    ContMDiffOn (𝓡∂4) 𝓘(ℝ,Model 4) ∞ (N.capToRetained q₀) (N.capDomain q₀) ∧
    LeftInvOn (N.capToRetained q₀) (N.retainedToCap q₀) (N.retainedDomain q₀) ∧
    RightInvOn (N.capToRetained q₀) (N.retainedToCap q₀) (N.capDomain q₀) ∧
    Native900Slots (𝓡∂4) (N.retainedToCap q₀) (N.capToRetained q₀)
      (N.retainedDomain q₀) (N.capDomain q₀) :=
  ⟨N.nativeSmoothInverse q₀,N.nativeLeftInv q₀,N.nativeRightInv q₀,N.nativeSlots q₀⟩

/-- Actual cap tangent slots, using the literal mfderiv of the same native
cap-to-retained inverse. The complete GG05 packet supplies the certificate. -/
theorem OriginalOutgoing933Window.actual_native_tensor_slots
    (q₀ : axisBox a N.radius) (y : CapFilledCarrier x d n)
    (hy : y∈N.capDomain q₀) (m : ℕ) {W : Type*}
    (tensor : (Fin m → TangentSpace (𝓡∂4) y) → W)
    (v : Fin m → TangentSpace (𝓡∂4) y) :
    tensor (fun i => mfderiv 𝓘(ℝ,Model 4) (𝓡∂4) (N.retainedToCap q₀)
      (N.capToRetained q₀ y) (mfderiv (𝓡∂4) 𝓘(ℝ,Model 4) (N.capToRetained q₀) y (v i))) =
    tensor v :=
  native_inverse_all_tensor_slots (𝓡∂4) (N.nativeSlots q₀) y hy m tensor v
end NativeSelected

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OriginalOutgoing933Window.actual_cap_arrow_read
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OriginalOutgoing933Window.actual_native_inverse_slots
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OriginalOutgoing933Window.actual_native_tensor_slots
