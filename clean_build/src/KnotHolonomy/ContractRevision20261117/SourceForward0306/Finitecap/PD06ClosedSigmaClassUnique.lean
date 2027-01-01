import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSigmaOriginalPositiveSurfaceCover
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
theorem actualSigma_signedClassUnique (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    :
    let g := S.completion
    let Y := OriginalSigma x d g
    letI := originalSigmaChartedSpace x d g
    letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
    letI := originalSigma_compact x d g
    letI := originalSigmaHausdorff x d g
    let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
    let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
    ∃ O : SmoothOrientation (n:=2) Y, (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d g (actualGP01 x d n S) q w) ∧
    let o := PD05.trueTwoPointOrientation (PD06.surfacePointChart O) (PD06.surfacePointChart_source O)
    (∃! z : PD05.supportH 2 (univ : Set Y),PD05.positiveReadback 2 o z) ∧
    ∀ (K : Set Y) (z : PD05.supportH 2 (univ : Set Y)),PD05.positiveReadback 2 o z →
      PD05.positiveReadback 2 o (PD05.supportRestriction 2 (subset_univ K) z) := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  letI := originalSigma_compact x d g
  letI := originalSigmaHausdorff x d g
  let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
  let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
  dsimp only
  obtain ⟨O,ray,work⟩ := actualSigma_original_positive_finite_cover x d n S
  classical
  obtain ⟨P,a,_,cover,_,_,_,pos⟩ := work univ isCompact_univ (fun _ => univ) (fun _ => univ) (fun _ => isOpen_univ) (fun _ => isOpen_univ) (fun _ => ⟨trivial,trivial⟩)
  let T := ⋃ p ∈ a,(P p).carrier
  have eq : T = univ := eq_univ_of_univ_subset (cover.trans interior_subset)
  refine ⟨O,ray,?_,fun K z hz => PD05.actual.noSignUnderRestriction 2 _ (subset_univ K) hz⟩
  rw [←eq]; exact pos
#print axioms actualSigma_signedClassUnique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
