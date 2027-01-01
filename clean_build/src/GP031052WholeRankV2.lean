import GP031052RankTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
theorem incomingInSigma_smooth (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ContMDiff I2 I2 ∞ (incomingDiskInDivisor x d G) := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  apply smoothOfLiftedCharts (incomingDiskInDivisor_isOpenEmbedding x d G)
  intro p; exact ⟨Sum.inl (Sum.inr p),rfl⟩
theorem retainedInSigma_smooth (P : GP01Data x d G) :
    letI := G.surfaceCharts; letI := originalSigmaChartedSpace x d G
    ContMDiff I2 I2 ∞ (retainedInDivisor x d G) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  apply smoothOfLiftedCharts (retainedInDivisor_open x d G)
  intro p; exact ⟨Sum.inr p,rfl⟩
theorem outgoingInSigma_smooth (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ContMDiff boundaryModel I2 ∞ (pushedOutgoingToFull x d G) := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  intro p
  let c := surfaceOutgoingParamChart x d G p
  let e := surfaceOutgoingChart x d G p
  have spec := (fullDivisorOutgoingPlaneChart x d G p).choose_spec.choose_spec
  have hm : e ∈ IsManifold.maximalAtlas I2 ∞ (OriginalSigma x d G) :=
    IsManifold.subset_maximalAtlas (show e ∈ atlas V2 _ from ⟨Sum.inl (Sum.inl p),rfl⟩)
  have hp : p.val ∈ c.source := spec.1
  have ht : c p.val ∈ e.target := spec.2.2.2.1.symm ▸ c.map_source hp
  have h₁ := (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hp)).comp p (contMDiff_subtype_val p)
  have h₂ := (contMDiffAt_symm_of_mem_maximalAtlas hm ht).comp p (f:=fun q : outgoingParameterOpen x d => c q.val) h₁
  apply h₂.congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with q hq
  have H := spec.2.2.1 q hq
  change pushedOutgoingToFull x d G q = e.symm (c q.val)
  exact (e.left_inv H.1).symm.trans (congrArg e.symm H.2)
theorem originalSigma_injective_derivative (P : GP01Data x d G) (y : OriginalSigma x d G) :
    letI := originalSigmaChartedSpace x d G; letI := actualPieceChartedSpace x d G
    Injective (mfderiv I2 I4 (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) y) := by
  let := originalSigmaChartedSpace x d G; let := actualPieceChartedSpace x d G
  let j := (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G)
  have hj := originalSigma_inclusion_smooth x d G P
  obtain ⟨w,rfl⟩ := surfacePiecePoint_surjective x d G y
  rcases w with (p|p)|p
  · exact actualPieceRank boundaryModel (f:=pushedOutgoingToFull x d G) (j:=j) (p:=p) ((outgoingInSigma_smooth x d G P) p) (hj _)
      (outgoingFull_ambient_injective_derivative x d G P p)
  · exact actualPieceRank I2 (f:=incomingDiskInDivisor x d G) (j:=j) (p:=p) ((incomingInSigma_smooth x d G P) p) (hj _)
      (incomingDiskPointInX_derivative_injective x d G P p)
  · let := G.surfaceCharts; let := G.surfaceManifold
    exact actualPieceRank I2 (f:=retainedInDivisor x d G) (j:=j) (p:=p) ((retainedInSigma_smooth x d G P) p) (hj _)
      (originalSurfacePointInX_tangent_injective x d G P p)
#print axioms outgoingInSigma_smooth
#print axioms originalSigma_injective_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
