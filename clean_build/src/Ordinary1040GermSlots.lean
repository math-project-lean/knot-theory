import Ordinary1040TensorApply
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1040
open GG08Reentry1030 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Repair809 SourceSmoothMetricQuadratic

open GG08Reentry1031 Geometry.GG02.Reentry983

open Geometry.GG02.NormalizedFamily809

open GG08Reentry1032 GG08Reentry1033 Geometry.GG02.Reentry984

open Filter

theorem ordinary1040_germ_slots {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
 (Gm : ∀ p : M, TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ)
 (A Q : E4 → M) (r : E4 ≃L[ℝ] E4) (z : E4)
 (hq : MDifferentiableAt (𝓡 4) (𝓡 4) Q (r z))
 (germ : A =ᶠ[𝓝 z] Q ∘ r) (u w : E4) :
 Gm (A z) (mfderiv (𝓡 4) (𝓡 4) A z u) (mfderiv (𝓡 4) (𝓡 4) A z w) =
 Gm (Q (r z)) (mfderiv (𝓡 4) (𝓡 4) Q (r z) (r u)) (mfderiv (𝓡 4) (𝓡 4) Q (r z) (r w)) := by
 have hr : MDifferentiableAt (𝓡 4) (𝓡 4) r z := r.differentiableAt.mdifferentiableAt
 have derivative := germ.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
 rw [mfderiv_comp z hq hr] at derivative
 have dr : mfderiv (𝓡 4) (𝓡 4) r z = r.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact r.hasFDerivAt.fderiv
 rw [dr] at derivative
 have du := congrArg (fun L => L u) derivative
 have dw := congrArg (fun L => L w) derivative
 rw [germ.self_of_nhds]
 exact congrArg₂ (fun (a b : E4) => Gm (Q (r z)) a b) du dw
#print axioms ordinary1040_germ_slots
end GG08Reentry1040
end KnotHolonomy.ContractRevision20261117.SourceForward0306
