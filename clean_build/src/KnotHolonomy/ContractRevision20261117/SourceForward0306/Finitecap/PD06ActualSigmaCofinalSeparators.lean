import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSigmaOriginalPositiveSurfaceCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PositiveSystemFromActualSeparation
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
universe u
open GC02 GC03
local notation "I2" => 𝓡 2

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GC11 GC05 GC07
open DifferentialGeometry.Topology
theorem actualSigma_physicalSeparatingNeighborhoods (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    PD06.SeparatingNeighborhoods 2 (Set.univ : Set (OriginalSigma x d S.completion)) := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  letI := originalSigma_compact x d g
  letI := originalSigmaHausdorff x d g
  obtain ⟨O,ray,cover⟩ := actualSigma_original_positive_finite_cover x d n S
  intro K kc _ V vo kv
  obtain ⟨P,s,fit,inside,tc,_,sep,_⟩ := cover K kc (fun _ => V) (fun _ => V) (fun _ => vo) (fun _ => vo) (fun p => ⟨kv p.property,kv p.property⟩)
  refine ⟨_,tc,?_,inside.trans interior_subset,inside.trans (interior_mono subset_union_right),sep⟩
  intro q h
  obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp h
  exact ⟨mem_univ _,((fit p).2 hp).1⟩
#print axioms actualSigma_physicalSeparatingNeighborhoods
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
