import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualSigmaEmbeddedRank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4

section
variable {N H X Y : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  [TopologicalSpace X] [ChartedSpace V4 X] [TopologicalSpace Y] [ChartedSpace V2 Y] (K : ModelWithCorners ℝ V2 H)
theorem branchRankFromAmbient {f : N → Y} {j : Y → X} {p : N}
    (hs : ContMDiffAt K I2 ∞ f p) (hj : ContMDiffAt I2 I4 ∞ j (f p))
    (hi : Injective (mfderiv K I4 (j ∘ f) p)) : Bijective (mfderiv K I2 f p) := by
  rw [mfderiv_comp p (hj.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hi
  let A : V2 →L[ℝ] V2 := mfderiv K I2 f p
  let B : V2 →L[ℝ] V4 := mfderiv I2 I4 j (f p)
  have ha : Injective A := fun u v e => hi (congrArg B e)
  exact ⟨ha,(LinearMap.linearEquivOfInjective A.toLinearMap ha (by rfl)).surjective⟩
end
theorem actualBranch_bijective (P : GP01Data x d G) :
    letI := G.surfaceCharts; letI := originalSigmaChartedSpace x d G
    (∀ z, Bijective (mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z)) ∧
    (∀ z, Bijective (mfderiv I2 I2 (incomingDiskInDivisor x d G) z)) ∧
    (∀ z, Bijective (mfderiv I2 I2 (retainedInDivisor x d G) z)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := originalSigmaChartedSpace x d G; letI := originalSigmaIsManifold x d G P
  letI := actualPieceChartedSpace x d G; letI := actualOrdinaryIsManifold x d G P
  let j := (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G)
  have hj := originalSigma_inclusion_smooth x d G P
  refine ⟨fun z => branchRankFromAmbient boundaryModel (j:=j) (outgoingInSigma_smooth x d G P z) (hj _) (outgoingFull_ambient_injective_derivative x d G P z),?_,?_⟩
  · exact fun z => branchRankFromAmbient I2 (j:=j) (incomingInSigma_smooth x d G P z) (hj _) (incomingDiskPointInX_derivative_injective x d G P z)
  · exact fun z => branchRankFromAmbient I2 (j:=j) (retainedInSigma_smooth x d G P z) (hj _) (originalSurfacePointInX_tangent_injective x d G P z)
#print axioms actualBranch_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
