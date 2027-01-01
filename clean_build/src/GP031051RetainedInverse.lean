import GP031050Audit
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
open Filter
open scoped Topology
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
local notation "V2" => EuclideanSpace ℝ (Fin 2)
theorem originalSurfaceEmbedding_leftInverseGerm (p : Completion.Surface d.disk) :
    letI := G.surfaceCharts; letI := G.ambientCharts
    ∃ R : Completion.Ambient d.disk → Completion.Surface d.disk,
      ContMDiffAt I4 I2 ∞ R (Completion.surfaceMap d.disk p) ∧
      ∀ᶠ y in 𝓝 p, R (Completion.surfaceMap d.disk y) = y := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.ambientCharts; let := G.ambientManifold
  let f := Completion.surfaceMap d.disk
  obtain ⟨F,hn,hs,⟨C⟩⟩ := G.surfaceEmbedding.isImmersion.isImmersionAt p
  let := hn; let := hs
  obtain ⟨L,hL⟩ := C.property
  let a := C.domChart
  let b := C.codChart
  let project : V4 →L[ℝ] V2 := (ContinuousLinearMap.fst ℝ V2 F).comp L.symm.toContinuousLinearMap
  have hp (y : Completion.Surface d.disk) (hy : y ∈ a.source) : project (b (f y)) = a y := by
    have hy' : y ∈ (a.extend I2).source := by simpa only [OpenPartialHomeomorph.extend_source] using hy
    have hh := hL ((a.extend I2).map_source hy')
    change (b.extend I4) (f ((a.extend I2).symm ((a.extend I2) y))) = L ((a.extend I2) y,0) at hh
    rw [(a.extend I2).left_inv hy'] at hh
    change b (f y) = L (a y,0) at hh
    change (L.symm (b (f y))).1 = a y
    rw [hh,L.symm_apply_apply]
  have h₁ : ContMDiffAt I4 I4 ∞ b (f p) :=
    contMDiffAt_of_mem_maximalAtlas C.codChart_mem_maximalAtlas C.mem_codChart_source
  have h₂ : ContMDiffAt I4 I2 ∞ (project ∘ b) (f p) := (project.contMDiff _).comp _ h₁
  have h₃ : ContMDiffAt I2 I2 ∞ a.symm (project (b (f p))) := by
    rw [hp p C.mem_domChart_source]
    exact contMDiffAt_symm_of_mem_maximalAtlas C.domChart_mem_maximalAtlas (a.map_source C.mem_domChart_source)
  refine ⟨a.symm ∘ project ∘ b,h₃.comp (f p) (f := project ∘ b) h₂,?_⟩
  filter_upwards [a.open_source.mem_nhds C.mem_domChart_source] with y hy
  change a.symm (project (b (f y))) = y
  rw [hp y hy,a.left_inv hy]
#print axioms originalSurfaceEmbedding_leftInverseGerm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
