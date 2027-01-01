import GP031051RetainedInverse
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
variable {E Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) [TopologicalSpace Z] [ChartedSpace H Z]
theorem retainedSmoothRecognitionAt (P : GP01Data x d G) (h : Z → originalSurfacePortion x d G) (z : Z)
    (hc : ContinuousAt h z)
    (hs : letI := actualPieceChartedSpace x d G
          ContMDiffAt J (𝓡 4) ∞ (originalSurfacePointInX x d G ∘ h) z) :
    letI := G.surfaceCharts
    ContMDiffAt J (𝓡 2) ∞ h z := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.ambientCharts; let := G.ambientManifold
  let := actualPieceChartedSpace x d G
  let D := originalPieceDiffeomorph x d G P
  let f : Z → capAttachmentOriginalPiece x d G := originalSurfacePointInPiece x d G ∘ h
  have ha : ContMDiffAt J (𝓡 4) ∞ (D ∘ f) z :=
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp hs
  have hf : ContMDiffAt J (𝓡 4) ∞ f z := by
    apply ((D.symm.contMDiff _).comp z ha).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => (D.symm_apply_apply (f y)).symm)
  have hg : ContMDiffAt J (𝓡 4) ∞ (fun y => Completion.surfaceMap d.disk (h y).val) z :=
    (contMDiff_subtype_val (n:=∞) (f z)).comp z hf
  obtain ⟨R,hR,e⟩ := originalSurfaceEmbedding_leftInverseGerm x d G (h z).val
  apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
  apply (hR.comp z hg).congr_of_eventuallyEq
  have ch : ContinuousAt (fun y => (h y).val) z := continuous_subtype_val.continuousAt.comp hc
  exact (ch.tendsto.eventually e).mono fun _ he => he.symm
#print axioms retainedSmoothRecognitionAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
