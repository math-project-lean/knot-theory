import GP031052PieceLaws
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
theorem actualSurfaceChartLaw (P : GP01Data x d G) (p : SurfacePiece x d G) :
    letI := actualPieceChartedSpace x d G
    EmbeddedChartLaw (W:=V4) (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G)
      (surfacePieceChart x d G p) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := actualPieceChartedSpace x d G
  rcases p with (p|p)|p
  · exact surfaceOutgoingChartLaw x d G P p
  · apply liftedEmbeddedChartLaw (incomingDiskInDivisor_isOpenEmbedding x d G) p (incomingSigmaAmbient_smooth x d G P)
    intro O h _ hs
    exact incomingSigmaAmbient_recognition x d G I2 P h hs
  · apply liftedEmbeddedChartLaw (retainedInDivisor_open x d G) p (retainedSigmaAmbient_smooth x d G P)
    intro O h hc hs z
    exact retainedSmoothRecognitionAt x d G I2 P h z hc.continuousAt (hs z)
theorem originalSigma_allTransitions (P : GP01Data x d G) (a b : SurfacePiece x d G) :
    let e := (surfacePieceChart x d G a).symm.trans (surfacePieceChart x d G b)
    ContDiffOn ℝ ∞ e e.source := by
  let := actualPieceChartedSpace x d G
  exact embeddedChartLaw_transition (actualSurfaceChartLaw x d G P a) (actualSurfaceChartLaw x d G P b)
theorem originalSigmaIsManifold (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    IsManifold I2 ∞ (OriginalSigma x d G) := by
  let := originalSigmaChartedSpace x d G
  let : HasGroupoid (OriginalSigma x d G) (contDiffGroupoid ∞ I2) := by
    constructor
    intro A B ha hb
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    let e := (surfacePieceChart x d G a).symm.trans (surfacePieceChart x d G b)
    have H : ContDiffOn ℝ ∞ e e.source := originalSigma_allTransitions x d G P a b
    have H' : ContDiffOn ℝ ∞ e.symm e.target := by
      change ContDiffOn ℝ ∞ ((surfacePieceChart x d G a).symm.trans (surfacePieceChart x d G b)).symm _
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
      exact originalSigma_allTransitions x d G P b a
    change (ContDiffOn ℝ ∞ ((I2 : V2 → V2) ∘ e ∘ (I2).symm)
      ((I2).symm ⁻¹' e.source ∩ range (I2 : V2 → V2))) ∧
      (ContDiffOn ℝ ∞ ((I2 : V2 → V2) ∘ e.symm ∘ (I2).symm)
      ((I2).symm ⁻¹' e.target ∩ range (I2 : V2 → V2)))
    simpa using And.intro H H'
  exact IsManifold.mk' _ _ _
theorem originalSigma_inclusion_smooth (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G; letI := actualPieceChartedSpace x d G
    ContMDiff I2 I4 ∞ (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := actualPieceChartedSpace x d G
  intro y
  let p := (surfacePiecePoint_surjective x d G y).choose
  let c := surfacePieceChart x d G p
  have hc : c = chartAt V2 y := rfl
  have hy : y ∈ c.source := hc ▸ mem_chart_source V2 y
  have h := (actualSurfaceChartLaw x d G P p).param.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have hs : ContMDiffAt I2 I2 ∞ c y := hc ▸ contMDiffOn_chart.contMDiffAt ((chartAt V2 y).open_source.mem_nhds (mem_chart_source V2 y))
  apply (h.comp y hs).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hy] with q hq
  exact congrArg Subtype.val (c.left_inv hq).symm
#print axioms originalSigmaIsManifold
#print axioms originalSigma_inclusion_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
