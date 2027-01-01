import Compact809ActualXV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP942.Rescue809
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
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


/-- Finite extraction on the literal original compact glued X. Coverage remains
an explicit premise, to be discharged by the actual three-piece chart family. -/
theorem compact809_finite_cover {ι:Type*}
 (U:ι→Set (ActualTwoCapAttachment x d G)) (op:∀i,IsOpen (U i))
 (cover:∀z,∃i,z∈U i):
 ∃t:Finset ι,∀z,∃i∈t,z∈U i:=by
 let :=actualQuotient_compact x d G
 obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover U op (by intro z _;exact mem_iUnion.mpr (cover z))
 refine ⟨t,?_⟩
 intro z
 obtain ⟨i,hi⟩:=mem_iUnion.mp (ht (mem_univ z))
 obtain ⟨hm,hz⟩:=mem_iUnion.mp hi
 exact ⟨i,hm,hz⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP942.Rescue809
