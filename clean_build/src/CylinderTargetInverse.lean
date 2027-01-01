import K036ExplicitApplication
import K036CapSquareReads
import CylinderReturnSD
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

open P037Hodge P037BandFields ASDAdjoint

open ASDGeometry ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
open Knot036.Return
variable (pos : PositiveNormalConvention S)

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData

variable (w : Paired x d n S hn anchor)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

-- Transport self-duality before instantiating the two cylinder charts.
private theorem cylinder_sd_of_physical (v : OriginalCore S 2 R2)
    {T : ASDAdjoint.CovariantTensor S.bundle 2}
    (e : physicalTensor S R2 v = T)
    (h : ∀ p : Complement S.completion,
      ∃ A : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] Fiber S.bundle p,
        T p = A.toContinuousMultilinearMap ∧
        hodgeAt S.completion S.metricData.metric p A = A) :
    physicalSD S R2 v := by
  subst T
  exact h

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "Z₀" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "q2" => P043NativeEnergyIntegration.targetTwo (Z₀)
local notation "rho" => toRetained x d n hn S hS hAb anchor D26 pos w hR tau 
local notation "ctx" => Analytic.A07.targetCore S hS R0 Ra

theorem cylinder_sd (s : (Z₀).TargetCore) :
    physicalSD S R2 (k036_call ((rho) R2) [(q2) s.2]) := by
  p053_kernel_application
    (cylinder_sd_of_physical x d n S R2 (k036_call ((rho) R2) [(q2) s.2])
      (k036_call (toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R2)
        [(q2) s.2]))
    [return_sd x d n hn S hS hAb anchor w.B D26 pos δ hR tau s]

def fromCylinder (s : (Z₀).TargetCore) : ctx :=
  ⟨k036_call ((rho) R0) [s.1],k036_call (originalTarget S hS Ra R2)
    [(k036_call ((rho) R2) [(q2) s.2]), cylinder_sd x d n hn S hS hAb anchor D26 pos w R2 δ hR tau s]⟩

theorem scalar_fromCylinder (s : (Z₀).TargetCore) :
    (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau s).1 =
    k036_call ((rho) R0) [s.1] := by
  p053_kernel_application (Eq.refl (k036_call ((rho) R0) [s.1])) []

theorem two_fromCylinder (s : (Z₀).TargetCore) :
    NativeTargetJets.alternatingCoreToOrdered Ra R2
      (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau s).2.val =
    k036_call ((rho) R2) [(q2) s.2] := by
  p053_kernel_application (ordered_project S Ra R2)
    [(k036_call ((rho) R2) [(q2) s.2]), cylinder_sd x d n hn S hS hAb anchor D26 pos w R2 δ hR tau s]

#print axioms cylinder_sd
#print axioms fromCylinder
#print axioms scalar_fromCylinder
#print axioms two_fromCylinder

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "Z₀" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "q2" => P043NativeEnergyIntegration.targetTwo (Z₀)
local notation "rho" => toRetained x d n hn S hS hAb anchor D26 pos w 
local notation "ctx" => Analytic.A07.targetCore S hS R0 Ra

theorem cylinder_sd (s : (Z₀).TargetCore) :
    physicalSD S R2 (k036_call ((rho) R2) [(q2) s.2]) := by
  p053_kernel_application
    (cylinder_sd_of_physical x d n S R2 (k036_call ((rho) R2) [(q2) s.2])
      (k036_call (toRetained_physical x d n hn S hS hAb anchor D26 pos w R2)
        [(q2) s.2]))
    [return_sd x d n hn S hS hAb anchor w.B D26 pos δ s]

def fromCylinder (s : (Z₀).TargetCore) : ctx :=
  ⟨k036_call ((rho) R0) [s.1],k036_call (originalTarget S hS Ra R2)
    [(k036_call ((rho) R2) [(q2) s.2]), cylinder_sd x d n hn S hS hAb anchor D26 pos w R2 δ s]⟩

theorem scalar_fromCylinder (s : (Z₀).TargetCore) :
    (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ s).1 =
    k036_call ((rho) R0) [s.1] := by
  p053_kernel_application (Eq.refl (k036_call ((rho) R0) [s.1])) []

theorem two_fromCylinder (s : (Z₀).TargetCore) :
    NativeTargetJets.alternatingCoreToOrdered Ra R2
      (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ s).2.val =
    k036_call ((rho) R2) [(q2) s.2] := by
  p053_kernel_application (ordered_project S Ra R2)
    [(k036_call ((rho) R2) [(q2) s.2]), cylinder_sd x d n hn S hS hAb anchor D26 pos w R2 δ s]

#print axioms cylinder_sd
#print axioms fromCylinder
#print axioms scalar_fromCylinder
#print axioms two_fromCylinder

end Outgoing
end Knot036.Atlas
end
