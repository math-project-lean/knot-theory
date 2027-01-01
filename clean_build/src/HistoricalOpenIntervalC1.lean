import HistoricalPhysicalC1Iff
import Physical701HistoricalGG02AmbientCompactEscape
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
theorem originalOpen739_C1At {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (U : TopologicalSpace.Opens M) (f : ℝ → U) (t : ℝ)
    (h : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f) t) :
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 f t := by
  have eqv : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f) Set.univ t ↔
      ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 f Set.univ t :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ t
  exact contMDiffWithinAt_univ.mp (eqv.mp h.contMDiffWithinAt)
#print axioms originalOpen739_C1At
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
