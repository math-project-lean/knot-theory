import GP031050PhysicalPlaneV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
abbrev OriginalSigma := ↥(quotientPhysicalDivisor x d G)
abbrev SurfacePiece := (outgoingParameterOpen x d ⊕ physicalIncomingDisk) ⊕ originalSurfacePortion x d G
def surfacePiecePoint : SurfacePiece x d G → OriginalSigma x d G
  | .inl (.inl p) => pushedOutgoingToFull x d G p
  | .inl (.inr p) => incomingDiskInDivisor x d G p
  | .inr p => retainedInDivisor x d G p
theorem surfacePiecePoint_surjective : Surjective (surfacePiecePoint x d G) := by
  let := actualAmbientTopology x d G
  intro y
  obtain ⟨⟨w,hw⟩,eq⟩ := (fullSurfaceProjection_open_quotient x d G).surjective y
  have h := (physicalSource_exact x d G w).mp hw
  rcases w with (q|q)|q
  · let z : outgoingSurfaceSet x d := ⟨q,h⟩
    refine ⟨.inl (.inl ((outgoingSurfaceHomeomorph x d).symm z)),?_⟩
    change outgoingSurfaceToDivisor x d G ((outgoingSurfaceHomeomorph x d) ((outgoingSurfaceHomeomorph x d).symm z)) = _
    rw [Homeomorph.apply_symm_apply]; exact eq
  · let z : incomingCapDivisor := ⟨q,h⟩
    refine ⟨.inl (.inr (incomingPlaneDiskHomeomorph.symm z)),Subtype.ext ?_⟩
    change incomingInclusion x d G (incomingPlaneDiskHomeomorph (incomingPlaneDiskHomeomorph.symm z)).val = _
    rw [Homeomorph.apply_symm_apply]; exact congrArg Subtype.val eq
  · have hh : y ∈ range (retainedInDivisor x d G) := by
      rw [retainedInDivisor_range]; exact ⟨q,congrArg Subtype.val eq⟩
    obtain ⟨p,hp⟩ := hh
    exact ⟨.inr p,hp⟩
def surfaceOutgoingParamChart (p : outgoingParameterOpen x d) :=
  (fullDivisorOutgoingPlaneChart x d G p).choose
def surfaceOutgoingChart (p : outgoingParameterOpen x d) :=
  (fullDivisorOutgoingPlaneChart x d G p).choose_spec.choose
def surfacePieceChart : SurfacePiece x d G → OpenPartialHomeomorph (OriginalSigma x d G) V2 := by
  let := G.surfaceCharts
  exact fun
    | .inl (.inl p) => surfaceOutgoingChart x d G p
    | .inl (.inr p) => (chartAt V2 p).lift_openEmbedding (incomingDiskInDivisor_isOpenEmbedding x d G)
    | .inr p => (chartAt V2 p).lift_openEmbedding (retainedInDivisor_open x d G)
theorem surfacePieceChart_contains (w : SurfacePiece x d G) :
    surfacePiecePoint x d G w ∈ (surfacePieceChart x d G w).source := by
  let := G.surfaceCharts
  rcases w with (p|p)|p
  · have h := (fullDivisorOutgoingPlaneChart x d G p).choose_spec.choose_spec
    exact (h.2.2.1 p h.1).1
  · exact ⟨p,mem_chart_source V2 p,rfl⟩
  · exact ⟨p,mem_chart_source V2 p,rfl⟩
@[instance_reducible] def originalSigmaChartedSpace : ChartedSpace V2 (OriginalSigma x d G) where
  atlas := range (surfacePieceChart x d G)
  chartAt y := surfacePieceChart x d G ((surfacePiecePoint_surjective x d G y).choose)
  mem_chart_source y := by
    have hh := surfacePieceChart_contains x d G ((surfacePiecePoint_surjective x d G y).choose)
    rwa [(surfacePiecePoint_surjective x d G y).choose_spec] at hh
  chart_mem_atlas _ := ⟨_,rfl⟩
#print axioms originalSigmaChartedSpace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
